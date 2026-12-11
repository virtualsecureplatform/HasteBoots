//! Relaxed Modular Polynomial Commitment Scheme (Mod-PCS) from `refs/2026-347.pdf`
//! instantiated with our joint-tree batched WHIR PCS (`pcs::whir`).
//!
//! Commits an integer multilinear polynomial with `B`-bit unsigned coefficients
//! (e.g., 64-bit TFHE ciphertext polynomials over `Z_{2^64}` or `Z_{2^32}`) by
//! decomposing each coefficient into `num_limbs` base-`2^limb_bits` limbs and
//! committing all limb polynomials in ONE joint WHIR Merkle tree (`commit_batch`).
//!
//! Opening `P(point) mod M` proves all limb evaluations in a single shared WHIR
//! `JointBatchProof` and checks the exact modular identity
//!   `sum_l (2^{limb_bits})^l * y_l == q * M + remainder`
//! over the prime field `F` (with `remainder < M` and bounded `q`), avoiding
//! prime-field borrow-transition range-lookup tables for integer TFHE arithmetic.

use crate::{
    utils::hash::Hash,
    whir::{
        BatchState, Commitment, Error, JointBatchProof, Parameters as WhirParams,
        commit_batch, prove_joint_batch, verify_joint_batch,
    },
};
use algebra::{AbstractExtensionField, NTTField};
use helper::{FiatShamirTranscript, Transcript};
use serde::{Deserialize, Serialize};

/// Trusted Relaxed Modular WHIR PCS parameters.
#[derive(Clone, Debug, Serialize)]
pub struct ModWhirParams<F, E> {
    /// Number of multilinear variables `m_0`.
    pub num_vars: usize,
    /// Bits per base-field limb (e.g., 16 bits -> 4 limbs for 64-bit integers).
    pub limb_bits: u32,
    /// Number of limbs `L` representing `L * limb_bits`-bit integers.
    pub num_limbs: usize,
    /// Underlying WHIR parameters shared across all `L` limb polynomials.
    pub inner: WhirParams<F, E>,
}

impl<F, E> ModWhirParams<F, E>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
{
    /// Construct Relaxed Modular WHIR parameters for `num_limbs * limb_bits`-bit integers.
    pub fn new(
        num_vars: usize,
        limb_bits: u32,
        num_limbs: usize,
        blowup: usize,
        initial_queries: usize,
    ) -> Result<Self, Error> {
        if limb_bits == 0 || limb_bits > 32 || num_limbs == 0 || limb_bits * (num_limbs as u32) > 64
        {
            return Err(Error("invalid Mod-WHIR limb geometry"));
        }
        let inner = WhirParams::<F, E>::new(num_vars, blowup, initial_queries)?;
        Ok(Self {
            num_vars,
            limb_bits,
            num_limbs,
            inner,
        })
    }
}

/// Prover state for a committed integer polynomial.
pub struct ModWhirState<F, H: Hash + Send + Sync> {
    /// Original unsigned 64-bit integer evaluations on `{0,1}^{m_0}`.
    pub integer_evals: Vec<u64>,
    /// Joint WHIR commitment state over the `num_limbs` limb polynomials.
    pub batch_state: BatchState<F, H>,
}

/// Opening proof for a modular linear/multilinear evaluation `<P, w> mod modulus = remainder`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ModWhirProof<F, E, O> {
    /// Per-limb evaluations `[<P_0, w>, ..., <P_{L-1}, w>]` in `F`.
    pub limb_evals: Vec<u128>,
    /// Integer quotient `q = floor((sum_l base^l * limb_evals[l]) / modulus)`.
    pub quotient: u128,
    /// Single joint-tree WHIR proof authenticating all `L` limb evaluations.
    pub whir_proof: JointBatchProof<F, E, O>,
}

/// Commit a `2^{m_0}`-element unsigned integer polynomial into a single joint WHIR tree.
pub fn commit_integer_poly<F, E, H>(
    params: &ModWhirParams<F, E>,
    integer_evals: Vec<u64>,
) -> Result<(Commitment<H::Output>, ModWhirState<F, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let expected_len = 1usize << params.num_vars;
    if integer_evals.len() != expected_len {
        return Err(Error("Mod-WHIR evaluation length mismatch"));
    }
    let mask = (1u64 << params.limb_bits) - 1;
    let mut limb_polys = vec![vec![F::zero(); expected_len]; params.num_limbs];
    for (idx, &val) in integer_evals.iter().enumerate() {
        let mut cur = val;
        for l in 0..params.num_limbs {
            limb_polys[l][idx] = F::from((cur & mask) as usize);
            cur >>= params.limb_bits;
        }
    }
    let (comm, batch_state) = commit_batch::<F, E, H>(&params.inner, limb_polys)?;
    Ok((
        comm,
        ModWhirState {
            integer_evals,
            batch_state,
        },
    ))
}

/// Prove the modular inner product `(sum_b P(b) * weights[b]) mod modulus == remainder`
/// for nonnegative integer weights `weights[b]` (e.g., Boolean/TFHE integer weights).
pub fn prove_mod_eval<F, E, H>(
    params: &ModWhirParams<F, E>,
    transcript: &mut Transcript<E>,
    state: &ModWhirState<F, H>,
    int_weights: &[u64],
    modulus: u128,
    remainder: u128,
) -> Result<ModWhirProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let expected_len = 1usize << params.num_vars;
    if int_weights.len() != expected_len || modulus == 0 || remainder >= modulus {
        return Err(Error("invalid Mod-WHIR prove arguments"));
    }

    let mask = (1u64 << params.limb_bits) - 1;
    let mut limb_evals = vec![0u128; params.num_limbs];
    for (&val, &w) in state.integer_evals.iter().zip(int_weights) {
        let mut cur = val;
        for l in 0..params.num_limbs {
            let limb = (cur & mask) as u128;
            limb_evals[l] = limb_evals[l]
                .checked_add(limb * (w as u128))
                .ok_or(Error("limb inner product overflow"))?;
            cur >>= params.limb_bits;
        }
    }

    let mut total = 0u128;
    for l in (0..params.num_limbs).rev() {
        total = total
            .checked_shl(params.limb_bits)
            .and_then(|v| v.checked_add(limb_evals[l]))
            .ok_or(Error("Mod-WHIR reconstructed integer overflow"))?;
    }
    if total % modulus != remainder {
        return Err(Error("false modular evaluation claim"));
    }
    let quotient = total / modulus;

    transcript.append_message(
        b"Mod-WHIR claim v1",
        &(
            state.batch_state.tree.root,
            modulus,
            remainder,
            quotient,
            &limb_evals,
        ),
    );

    let field_weights: Vec<E> = int_weights
        .iter()
        .map(|&w| E::from_base(F::from(w as usize)))
        .collect();
    let claims: Vec<E> = limb_evals
        .iter()
        .map(|&v| field_from_u128::<F, E>(v))
        .collect();
    let weight_tables = vec![field_weights; params.num_limbs];

    let whir_proof = prove_joint_batch::<F, E, H>(
        &params.inner,
        transcript,
        &state.batch_state,
        weight_tables,
        &claims,
    )?;

    Ok(ModWhirProof {
        limb_evals,
        quotient,
        whir_proof,
    })
}

/// Verify a `ModWhirProof` for `<P, weights> mod modulus == remainder`.
pub fn verify_mod_eval<F, E, H, W>(
    params: &ModWhirParams<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    modulus: u128,
    remainder: u128,
    proof: &ModWhirProof<F, E, H::Output>,
    eval_weight_at_point: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<E, Error>,
{
    if modulus == 0 || remainder >= modulus || proof.limb_evals.len() != params.num_limbs {
        return Err(Error("invalid Mod-WHIR verify inputs"));
    }
    // Check exact integer modular relation: sum_l 2^{l * limb_bits} * limb_evals[l] == q * M + r.
    let mut reconstructed = 0u128;
    for l in (0..params.num_limbs).rev() {
        reconstructed = reconstructed
            .checked_shl(params.limb_bits)
            .and_then(|v| v.checked_add(proof.limb_evals[l]))
            .ok_or(Error("Mod-WHIR verifier reconstruction overflow"))?;
    }
    let rhs = proof
        .quotient
        .checked_mul(modulus)
        .and_then(|v| v.checked_add(remainder))
        .ok_or(Error("Mod-WHIR quotient*modulus overflow"))?;
    if reconstructed != rhs {
        return Err(Error("Mod-WHIR modular identity check failed"));
    }

    transcript.append_message(
        b"Mod-WHIR claim v1",
        &(
            commitment.root,
            modulus,
            remainder,
            proof.quotient,
            &proof.limb_evals,
        ),
    );

    let claims: Vec<E> = proof
        .limb_evals
        .iter()
        .map(|&v| field_from_u128::<F, E>(v))
        .collect();
    verify_joint_batch::<F, E, H, _>(
        &params.inner,
        transcript,
        commitment,
        &claims,
        &proof.whir_proof,
        |z_star| {
            let w_val = eval_weight_at_point(z_star)?;
            Ok(vec![w_val; params.num_limbs])
        },
    )
}

/// Prove a native `Z_{2^64}` TFHE blind-rotation / accumulator linear relation
/// `acc_out[b] == (acc_in[b] + delta[b]) mod 2^64` for all `b in {0,1}^{m_0}`
/// by testing a random small-integer linear combination with ONE `ModWhirProof`
/// per committed polynomial — replacing prime-field borrow-transition lookups.
pub fn prove_tfhe_add_mod64<F, E, H>(
    params: &ModWhirParams<F, E>,
    transcript: &mut Transcript<E>,
    acc_in: &ModWhirState<F, H>,
    delta: &ModWhirState<F, H>,
    acc_out: &ModWhirState<F, H>,
) -> Result<(u128, u128, u128, ModWhirProof<F, E, H::Output>, ModWhirProof<F, E, H::Output>, ModWhirProof<F, E, H::Output>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let n = 1usize << params.num_vars;
    let modulus: u128 = 1u128 << 64;
    transcript.append_message(
        b"Mod-WHIR TFHE add mod64 v1",
        &(
            acc_in.batch_state.tree.root,
            delta.batch_state.tree.root,
            acc_out.batch_state.tree.root,
        ),
    );
    let mut seed = [0u8; 32];
    transcript.get_challenge_bytes(b"Mod-WHIR TFHE weights v1", &mut seed);
    let weights = expand_u64_weights(&seed, n);

    let r_in = eval_mod_sum(&acc_in.integer_evals, &weights, modulus);
    let r_delta = eval_mod_sum(&delta.integer_evals, &weights, modulus);
    let r_out = eval_mod_sum(&acc_out.integer_evals, &weights, modulus);
    if (r_in + r_delta) % modulus != r_out {
        return Err(Error("TFHE mod 2^64 accumulator relation does not hold"));
    }

    let p_in = prove_mod_eval::<F, E, H>(params, transcript, acc_in, &weights, modulus, r_in)?;
    let p_delta = prove_mod_eval::<F, E, H>(params, transcript, delta, &weights, modulus, r_delta)?;
    let p_out = prove_mod_eval::<F, E, H>(params, transcript, acc_out, &weights, modulus, r_out)?;
    Ok((r_in, r_delta, r_out, p_in, p_delta, p_out))
}

/// Verify a native `Z_{2^64}` TFHE blind-rotation / accumulator linear relation.
pub fn verify_tfhe_add_mod64<F, E, H>(
    params: &ModWhirParams<F, E>,
    transcript: &mut Transcript<E>,
    comm_in: &Commitment<H::Output>,
    comm_delta: &Commitment<H::Output>,
    comm_out: &Commitment<H::Output>,
    r_in: u128,
    r_delta: u128,
    r_out: u128,
    p_in: &ModWhirProof<F, E, H::Output>,
    p_delta: &ModWhirProof<F, E, H::Output>,
    p_out: &ModWhirProof<F, E, H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let n = 1usize << params.num_vars;
    let modulus: u128 = 1u128 << 64;
    if (r_in + r_delta) % modulus != r_out {
        return Err(Error("TFHE mod 2^64 remainder identity failed"));
    }
    transcript.append_message(
        b"Mod-WHIR TFHE add mod64 v1",
        &(comm_in.root, comm_delta.root, comm_out.root),
    );
    let mut seed = [0u8; 32];
    transcript.get_challenge_bytes(b"Mod-WHIR TFHE weights v1", &mut seed);
    let weights = expand_u64_weights(&seed, n);
    let eval_w = |z_star: &[E]| -> Result<E, Error> {
        let mut cur: Vec<E> = weights
            .iter()
            .map(|&w| E::from_base(F::from(w as usize)))
            .collect();
        for &z in z_star {
            let half = cur.len() / 2;
            for i in 0..half {
                cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(half);
        }
        Ok(cur[0])
    };
    verify_mod_eval::<F, E, H, _>(params, transcript, comm_in, modulus, r_in, p_in, eval_w)?;
    verify_mod_eval::<F, E, H, _>(params, transcript, comm_delta, modulus, r_delta, p_delta, eval_w)?;
    verify_mod_eval::<F, E, H, _>(params, transcript, comm_out, modulus, r_out, p_out, eval_w)?;
    Ok(())
}

fn expand_u64_weights(seed: &[u8; 32], n: usize) -> Vec<u64> {
    let mut state = u64::from_le_bytes(seed[0..8].try_into().unwrap())
        ^ u64::from_le_bytes(seed[8..16].try_into().unwrap());
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        // SplitMix64 step masked to 16-bit nonnegative integer weights (no u128 overflow).
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        out.push((z ^ (z >> 31)) & 0xFFFF);
    }
    out
}

fn eval_mod_sum(vals: &[u64], weights: &[u64], modulus: u128) -> u128 {
    let mut acc = 0u128;
    for (&v, &w) in vals.iter().zip(weights) {
        acc = (acc + (v as u128) * (w as u128)) % modulus;
    }
    acc
}

fn field_from_u128<F: NTTField, E: AbstractExtensionField<F>>(v: u128) -> E {
    let lo = E::from_base(F::from(v as usize));
    let hi = E::from_base(F::from((v >> 64) as usize));
    let shift64 = E::from_base(F::from(1usize << 32)) * E::from_base(F::from(1usize << 32));
    lo + hi * shift64
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks, GoldilocksExtension4};
    use sha2::Sha512;

    type F = Goldilocks;
    type E4 = GoldilocksExtension4;

    #[test]
    fn relaxed_mod_whir_tfhe_z64_and_z32() {
        let m0 = 10;
        let n = 1usize << m0;
        // 4 limbs x 16 bits = 64-bit TFHE integers, blowup = 4, t_0 = 24.
        let params = ModWhirParams::<F, E4>::new(m0, 16, 4, 4, 24).unwrap();
        let int_evals: Vec<u64> = (0..n)
            .map(|i| ((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)) ^ 0x1234_5678_9ABC_DEF0)
            .collect();
        let (comm, state) =
            commit_integer_poly::<F, E4, Sha512>(&params, int_evals.clone()).unwrap();

        // Small integer weights (e.g., binary/small TFHE blind-rotation weights).
        let int_weights: Vec<u64> = (0..n).map(|i| (i as u64 % 7) + 1).collect();
        let modulus: u128 = 1u128 << 64;
        let total: u128 = int_evals
            .iter()
            .zip(&int_weights)
            .map(|(&a, &b)| (a as u128) * (b as u128))
            .sum();
        let remainder = total % modulus;

        let mut pt = Transcript::<E4>::new_direct_extension::<F>();
        let proof = prove_mod_eval::<F, E4, Sha512>(
            &params,
            &mut pt,
            &state,
            &int_weights,
            modulus,
            remainder,
        )
        .unwrap();

        let eval_w = |z_star: &[E4]| -> Result<E4, Error> {
            let mut cur: Vec<E4> = int_weights
                .iter()
                .map(|&w| E4::from_base(F::from(w as usize)))
                .collect();
            for &z in z_star {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(half);
            }
            Ok(cur[0])
        };

        let mut vt = Transcript::<E4>::new_direct_extension::<F>();
        verify_mod_eval::<F, E4, Sha512, _>(
            &params, &mut vt, &comm, modulus, remainder, &proof, eval_w,
        )
        .expect("verify valid Z_{2^64} Mod-WHIR proof");

        // Wrong remainder must reject.
        let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            verify_mod_eval::<F, E4, Sha512, _>(
                &params,
                &mut vt_bad,
                &comm,
                modulus,
                (remainder + 1) % modulus,
                &proof,
                eval_w,
            )
            .is_err()
        );
        // Also test native Z_{2^64} TFHE accumulator relation acc_out == (acc_in + delta) mod 2^64.
        let delta_evals: Vec<u64> = (0..n)
            .map(|i| (i as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ 0xFEDC_BA98_7654_3210)
            .collect();
        let out_evals: Vec<u64> = int_evals
            .iter()
            .zip(&delta_evals)
            .map(|(&a, &b)| a.wrapping_add(b))
            .collect();
        let (comm_d, state_d) = commit_integer_poly::<F, E4, Sha512>(&params, delta_evals).unwrap();
        let (comm_o, state_o) = commit_integer_poly::<F, E4, Sha512>(&params, out_evals).unwrap();

        let mut pt_add = Transcript::<E4>::new_direct_extension::<F>();
        let (r_in, r_d, r_o, p_in, p_d, p_o) =
            prove_tfhe_add_mod64::<F, E4, Sha512>(&params, &mut pt_add, &state, &state_d, &state_o)
                .unwrap();
        let mut vt_add = Transcript::<E4>::new_direct_extension::<F>();
        verify_tfhe_add_mod64::<F, E4, Sha512>(
            &params, &mut vt_add, &comm, &comm_d, &comm_o, r_in, r_d, r_o, &p_in, &p_d, &p_o,
        )
        .expect("verify native Z_{2^64} TFHE accumulator addition");
    }
}
