//! WHIR (Reed–Solomon Proximity Testing with Super-Fast Verification),
//! Construction 5.1 + Construction 5.5 batching from `refs/2024-1586.pdf`.
//!
//! Operates over a smooth radix-2 subgroup of base field `F` with interactive
//! challenges and folding in an extension field `E: AbstractExtensionField<F>`.
//! The initial committed oracle is stored and hashed in the base field `F`.

use crate::utils::{
    hash::Hash,
    merkle_tree::{MerkleMultiProof, MerkleTree},
};
use algebra::{AbstractExtensionField, Field, NTTField};
use helper::{FiatShamirTranscript, Transcript};
use rand::{CryptoRng, Rng, SeedableRng};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::marker::PhantomData;
use std::sync::Arc;

/// Invalid WHIR parameters, prover witness, or rejected proof.
#[derive(Debug, thiserror::Error)]
#[error("WHIR PCS: {0}")]
pub struct Error(pub &'static str);

/// Default per-round folding factor `k` (2^5 = 32-element coset blocks).
pub const DEFAULT_FOLDING_FACTOR: usize = 5;
/// Maximum number of remaining variables sent in the clear as `f_M`.
pub const DEFAULT_FINAL_VARS: usize = 4;

/// Trusted WHIR domain, folding, and query schedule parameters.
#[derive(Clone, Debug, Serialize)]
pub struct Parameters<F, E> {
    /// Total number of multilinear variables `m_0`.
    pub num_vars: usize,
    /// Power-of-two initial inverse rate `B = 1 / rho_0 >= 2`.
    pub blowup: usize,
    /// Per-round folding factors `[k_0, ..., k_{M-1}]`.
    pub folding_factors: Vec<usize>,
    /// Per-round log2 domain shrink `[s_0, ..., s_{M-1}]` (`|L_{i+1}| = |L_i| / 2^{s_i}`).
    pub domain_shifts: Vec<usize>,
    /// Per-round coset query counts `[t_0, ..., t_{M-1}]`.
    pub queries: Vec<usize>,
    /// Remaining variables `m_M = m_0 - sum(k_i)` sent in the clear.
    pub final_vars: usize,
    /// Primitive `N_0`-th root of unity in `F`, where `N_0 = 2^{m_0} * blowup`.
    pub domain_root: F,
    /// Optional Fiat-Shamir Proof-of-Work grinding bits (0 = disabled; e.g. 16 bits).
    pub pow_bits: usize,
    #[serde(skip)]
    _ext: PhantomData<E>,
}

impl<F, E> Parameters<F, E>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
{
    /// Build a WHIR parameter set with default folding factor `k = 4` and
    /// Johnson-bound rate-scaled query schedule `t_i = ceil(t_0 * beta_0 / beta_i)`.
    pub fn new(num_vars: usize, blowup: usize, initial_queries: usize) -> Result<Self, Error> {
        Self::with_schedule(
            num_vars,
            blowup,
            initial_queries,
            DEFAULT_FOLDING_FACTOR,
            DEFAULT_FINAL_VARS,
        )
    }

    /// Build a WHIR parameter set with explicit folding factor and final-poly threshold.
    pub fn with_schedule(
        num_vars: usize,
        blowup: usize,
        initial_queries: usize,
        folding_factor: usize,
        max_final_vars: usize,
    ) -> Result<Self, Error> {
        Self::with_first_folding(
            num_vars,
            blowup,
            initial_queries,
            folding_factor,
            folding_factor,
            max_final_vars,
        )
    }

    /// Build a WHIR parameter set with distinct round-0 folding factor `first_folding`
    /// and subsequent folding factor `next_folding` (used by LiftWHIR to keep column
    /// leaves compact while folding aggressively in extension rounds).
    pub fn with_first_folding(
        num_vars: usize,
        blowup: usize,
        initial_queries: usize,
        first_folding: usize,
        next_folding: usize,
        max_final_vars: usize,
    ) -> Result<Self, Error> {
        if num_vars == 0
            || blowup < 2
            || !blowup.is_power_of_two()
            || initial_queries == 0
            || first_folding == 0
            || next_folding == 0
            || E::D == 0
        {
            return Err(Error("invalid WHIR geometry or blowup"));
        }
        let message_len = 1usize
            .checked_shl(u32::try_from(num_vars).map_err(|_| Error("num_vars overflow"))?)
            .ok_or(Error("message length overflow"))?;
        let domain_len = message_len
            .checked_mul(blowup)
            .ok_or(Error("domain length overflow"))?;
        let domain_bits = domain_len.ilog2();
        // `F::get_ntt_root(bits)` returns a primitive 2^(bits+1)-th root of unity.
        // Squaring it once gives an exact primitive 2^bits-th root of unity.
        let root_bits = domain_bits.max(5);
        let mut root =
            F::get_ntt_root(root_bits).map_err(|_| Error("unsupported base-field NTT domain"))?;
        // root currently has order 2^(root_bits + 1); square (root_bits + 1 - domain_bits) times.
        for _ in domain_bits..=root_bits {
            root *= root;
        }
        if pow_u64(root, (domain_len / 2) as u64) != -F::one()
            || pow_u64(root, domain_len as u64) != F::one()
        {
            return Err(Error("domain root does not have exact order N_0"));
        }

        let beta0 = blowup.ilog2() as usize;
        let mut folding_factors = Vec::new();
        let mut domain_shifts = Vec::new();
        let mut queries = Vec::new();
        let mut remaining = num_vars;
        let mut beta = beta0;
        let mut cur_domain_bits = domain_bits as usize;

        while remaining > max_final_vars || folding_factors.is_empty() {
            let round_fold = if folding_factors.is_empty() {
                first_folding
            } else {
                next_folding
            };
            let k = if remaining > max_final_vars {
                round_fold.min(remaining - max_final_vars).max(1)
            } else {
                round_fold.min(remaining)
            };
            if k == 0 || cur_domain_bits < k {
                break;
            }
            // Scale query count proportionally to inverse log-rate:
            // (1 - delta_i)^t_i <= 2^(-beta_i * t_i / 2) matches round 0.
            let t_i = (initial_queries * beta0).div_ceil(beta).max(1);
            // Fast WHIR domain shrink: keep inverse rate growing by 2 bits per round
            // (s_i = k - 2 when k >= 3, e.g. k = 5 -> s = 3 shrinks domain by 8x/round
            // while maintaining even exact-square rates rho_i = 2^{-beta_i}).
            let s_i = k.saturating_sub(2).max(1).min(k);
            folding_factors.push(k);
            domain_shifts.push(s_i);
            queries.push(t_i);
            remaining -= k;
            beta += k.saturating_sub(s_i);
            cur_domain_bits = cur_domain_bits.saturating_sub(s_i);
            if remaining == 0 {
                break;
            }
        }

        Ok(Self {
            num_vars,
            blowup,
            folding_factors,
            domain_shifts,
            queries,
            final_vars: remaining,
            domain_root: root,
            pow_bits: 0,
            _ext: PhantomData,
        })
    }

    /// Enable Fiat-Shamir Proof-of-Work grinding with `pow_bits` leading zero bits
    /// (`refs/2024-1586.pdf` §7), reducing query counts for a small hashing cost.
    pub fn with_pow_bits(mut self, pow_bits: usize) -> Result<Self, Error> {
        if pow_bits > 64 {
            return Err(Error("pow_bits exceeds 64"));
        }
        self.pow_bits = pow_bits;
        Ok(self)
    }

    /// Number of WHIR folding rounds `M`.
    pub fn num_rounds(&self) -> usize {
        self.folding_factors.len()
    }

    /// Total log2 domain shrink before `round`: `sum_{j < round} s_j`.
    pub fn total_domain_shift(&self, round: usize) -> usize {
        self.domain_shifts[..round].iter().sum()
    }

    /// Domain size `|L_i| = N_0 / 2^{sum_{j < i} s_j}` at round `i`.
    pub fn domain_len(&self, round: usize) -> usize {
        ((1usize << self.num_vars) * self.blowup) >> self.total_domain_shift(round)
    }

    /// Log2 of domain size at round `i`.
    pub fn domain_bits(&self, round: usize) -> usize {
        self.domain_len(round).ilog2() as usize
    }

    /// Generator `omega_i = omega_0^(2^{sum_{j < i} s_j})` of domain `L_i`.
    pub fn domain_generator(&self, round: usize) -> F {
        let mut w = self.domain_root;
        for _ in 0..self.total_domain_shift(round) {
            w *= w;
        }
        w
    }

    /// Number of remaining multilinear variables `m_i` at the start of round `i`.
    pub fn round_vars(&self, round: usize) -> usize {
        let folded: usize = self.folding_factors[..round].iter().sum();
        self.num_vars - folded
    }

    /// Cryptographic digest binding all trusted WHIR parameters and fields.
    pub fn context<H: Hash>(&self) -> H::Output {
        hash_value::<H, _>(&(
            b"HasteBoots WHIR parameters v1".as_slice(),
            F::MODULUS_VALUE.to_string(),
            E::D,
            self,
        ))
    }
}

/// Public Merkle root commitment to the base-field RS codeword over `L_0`.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Commitment<O> {
    /// Merkle root over `2^{k_0}`-sized coset blocks of `f_0`.
    pub root: O,
}

/// Prover-side retained state for a committed multilinear polynomial.
pub struct State<F, H: Hash + Send + Sync> {
    /// Boolean hypercube evaluations of `f_0`, length `2^{m_0}`.
    pub evals: Vec<F>,
    /// Bit-reversed RS codeword over `L_0`, length `N_0 = 2^{m_0} * blowup`.
    pub codeword: Vec<F>,
    /// Merkle tree over `2^{k_0}`-element coset blocks of `codeword`.
    pub tree: MerkleTree<H>,
    /// Parameter digest bound at commit time.
    pub context: H::Output,
}

impl<F, H: Hash + Send + Sync> State<F, H> {
    /// Public Merkle commitment.
    pub fn commitment(&self) -> Commitment<H::Output> {
        Commitment {
            root: self.tree.root,
        }
    }
}

/// Projective `{0, ∞}` multilinear binding step (`refs/2026-762.pdf`, Sec. 2):
/// eliminates the subtraction `v_1 - v_0` when the table is maintained in `(v_0, v_∞)` form.
#[inline]
pub fn projective_bind_step<E: Field>(v0: E, v_inf: E, r: E) -> E {
    v0 + r * v_inf
}

/// Recover the degree-2 WHIR sumcheck polynomial `c0 + c1*X + c2*X^2` directly from
/// `(sigma, h0 = h(0), c2 = h(∞))` (`refs/2026-762.pdf`), saving 33% of multiplications
/// and eliminating `h(1)` accumulation and `inv_two` scaling.
#[inline]
pub fn projective_sumcheck_poly<E: Field>(sigma: E, h0: E, c2: E) -> SumcheckPoly<E> {
    SumcheckPoly {
        c0: h0,
        c1: sigma - h0 - h0 - c2,
        c2,
    }
}

/// Degree-2 univariate sumcheck polynomial `c0 + c1*X + c2*X^2`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SumcheckPoly<E> {
    /// Constant term `c0`.
    pub c0: E,
    /// Linear term `c1`.
    pub c1: E,
    /// Quadratic term `c2`.
    pub c2: E,
}

impl<E: Field> SumcheckPoly<E> {
    /// Evaluate `c0 + x * (c1 + x * c2)`.
    #[inline]
    pub fn eval(&self, x: E) -> E {
        self.c0 + x * (self.c1 + x * self.c2)
    }

    /// Sum over the Boolean points `h(0) + h(1) = 2*c0 + c1 + c2`.
    #[inline]
    pub fn boolean_sum(&self) -> E {
        self.c0 + self.c0 + self.c1 + self.c2
    }
}

/// Authenticated coset block opening in the base field `F` (round 0).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BaseBlockOpening<F, O> {
    /// Coset block values (length `2^{k_0}`).
    pub values: Vec<F>,
    /// Merkle authentication path (leaf hash followed by sibling hashes).
    pub path: Vec<O>,
}

/// Authenticated coset block opening in the extension field `E` (rounds >= 1).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ExtBlockOpening<E, O> {
    /// Coset block values (length `2^{k_i}`).
    pub values: Vec<E>,
    /// Merkle authentication path (leaf hash followed by sibling hashes).
    pub path: Vec<O>,
}

/// One WHIR intermediate round (`i = 1..M-1`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RoundProof<E, O> {
    /// Merkle root of `f_i` over `L_i`.
    pub root: O,
    /// Out-of-domain evaluation `y_{i,0} = f_i(pow(z_{i,0}, m_i))`.
    pub ood_eval: E,
    /// Opened coset blocks from `f_{i-1}` (empty for round 1; round 1 opens base blocks).
    pub ext_openings: Vec<ExtBlockOpening<E, O>>,
    /// `k_i`-round sumcheck polynomials for round `i`.
    pub sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-round PoW grinding nonce bound immediately before round `i - 1` coset queries
    /// (`0` when `pow_bits == 0`).
    pub pow_nonce: u64,
}

/// Complete WHIR proof (Construction 5.1).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F, E, O> {
    /// Initial `k_0`-round sumcheck polynomials.
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Opened base-field coset blocks from `f_0` (checked in round 1 or final check if M=1).
    pub base_openings: Vec<BaseBlockOpening<F, O>>,
    /// Intermediate rounds `i = 1..M-1`.
    pub rounds: Vec<RoundProof<E, O>>,
    /// Final multilinear polynomial `f_M` in Boolean evaluation basis (length `2^{m_M}`).
    pub final_poly: Vec<E>,
    /// Final coset block openings from `f_{M-1}` (empty when `M == 1`, using `base_openings`).
    pub final_ext_openings: Vec<ExtBlockOpening<E, O>>,
    /// Proof-of-Work grinding nonce bound before coset queries (0 when `pow_bits == 0`).
    pub pow_nonce: u64,
}

/// Commit a multilinear polynomial given by its `2^{m_0}` Boolean evaluations.
pub fn commit<F, E, H>(
    params: &Parameters<F, E>,
    evals: Vec<F>,
) -> Result<(Commitment<H::Output>, State<F, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let expected_len = 1usize << params.num_vars;
    if evals.len() != expected_len {
        return Err(Error("evaluation length mismatch"));
    }
    let context = params.context::<H>();
    let mut coeffs = evals.clone();
    evals_to_monomial_coeffs(&mut coeffs);
    let domain_len = params.domain_len(0);
    let codeword = fft_bit_reversed_ntt(&coeffs, domain_len, params.domain_root);
    let k0 = params.folding_factors[0];
    let block_size = 1usize << k0;
    let leaves: Vec<H::Output> = codeword
        .par_chunks_exact(block_size)
        .enumerate()
        .map(|(block_idx, block)| hash_base_block::<F, H>(&context, 0, block_idx, block))
        .collect();
    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    let root = tree.root;
    Ok((
        Commitment { root },
        State {
            evals,
            codeword,
            tree,
            context,
        },
    ))
}

/// Prove the weighted linear constraint `<f_0, weight_table> = claim` via WHIR.
///
/// `weight_table` must have length `2^{m_0}` in Boolean hypercube order.
pub fn prove<F, E, H>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    state: &State<F, H>,
    mut weight_table: Vec<E>,
    claim: E,
) -> Result<Proof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let expected_len = 1usize << params.num_vars;
    if state.evals.len() != expected_len || weight_table.len() != expected_len {
        return Err(Error("prover table length mismatch"));
    }
    let context = params.context::<H>();
    if state.context != context {
        return Err(Error("state parameter context mismatch"));
    }

    transcript.append_message(b"WHIR instance v1", &(context, state.tree.root, claim));

    let mut sigma = claim;

    // Initial k_0-round sumcheck: step 0 operates directly on base-field `state.evals`,
    // halving `f_evals` memory and cutting step-0 multiplications by E::D (4x for E4).
    let k0 = params.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas, mut f_evals) = prove_sumcheck_rounds_from_base::<F, E>(
        transcript,
        &state.evals,
        &mut weight_table,
        &mut sigma,
        k0,
        0,
    );

    let num_rounds = params.num_rounds();
    let mut base_openings = Vec::new();
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;

    for round in 1..num_rounds {
        let m_i = params.round_vars(round);
        let domain_len_i = params.domain_len(round);
        let omega_i = params.domain_generator(round);
        let k_i = params.folding_factors[round];
        let block_size_i = 1usize << k_i;

        // Encode f_i over L_i in bit-reversed order.
        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i: Vec<H::Output> = codeword_i
            .par_chunks_exact(block_size_i)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(&context, round, block_idx, block))
            .collect();
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));

        // Out-of-domain sample z_{i,0} and evaluation y_{i,0}.
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let y_ood = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, y_ood));

        // Per-round Fiat-Shamir PoW grinding immediately before coset query sampling (`2024-1586.pdf` Sec. 5.1.3).
        let round_pow_nonce = grind_pow::<H, E>(transcript, params.pow_bits);

        // Sample t_{i-1} coset block indices in previous domain and shift gamma_i.
        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        // Open coset blocks from previous oracle and compute folded evaluations.
        let prev_omega = params.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let mut folded_vals = Vec::with_capacity(t_prev);
        let mut ext_openings = Vec::new();

        if round == 1 {
            base_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = state.codeword[start..start + prev_block_size].to_vec();
                let folded = fold_block_base(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                base_openings.push(BaseBlockOpening {
                    values: block,
                    path: state.tree.query(block_idx),
                });
            }
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            ext_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = prev_cw[start..start + prev_block_size].to_vec();
                let folded = fold_block_ext(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                ext_openings.push(ExtBlockOpening {
                    values: block,
                    path: prev_t.query(block_idx),
                });
            }
        }

        // Update sigma and weight_table with OOD + STIR query constraints in parallel.
        // The single OOD point lives in `E`, while all `t_prev` STIR points live in `F`
        // so their `eq` tables use 4x faster `E * F` scalar multiplications.
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut weight_table, z_ood, m_i, gamma_pow);

        let mut base_pts_and_scales = Vec::with_capacity(t_prev);
        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            );
            base_pts_and_scales.push((z_j, gamma_pow));
        }
        add_many_pow_eq_tables_base::<F, E>(&mut weight_table, &base_pts_and_scales, m_i);

        // k_i-round sumcheck for round i.
        let (sumcheck_i, alphas_i) = prove_sumcheck_rounds(
            transcript,
            &mut f_evals,
            &mut weight_table,
            &mut sigma,
            k_i,
            round,
        );

        rounds.push(RoundProof {
            root: root_i,
            ood_eval: y_ood,
            ext_openings,
            sumcheck: sumcheck_i,
            pow_nonce: round_pow_nonce,
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    // Final polynomial f_M sent in the clear.
    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);

    // Final-round PoW grinding immediately before final coset queries.
    let pow_nonce = grind_pow::<H, E>(transcript, params.pow_bits);

    // Final coset queries against the last committed oracle (round M - 1).
    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    let mut final_ext_openings = Vec::new();
    if num_rounds == 1 {
        base_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = state.codeword[start..start + last_block_size].to_vec();
            base_openings.push(BaseBlockOpening {
                values: block,
                path: state.tree.query(block_idx),
            });
        }
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        final_ext_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = prev_cw[start..start + last_block_size].to_vec();
            final_ext_openings.push(ExtBlockOpening {
                values: block,
                path: prev_t.query(block_idx),
            });
        }
    }

    Ok(Proof {
        initial_sumcheck,
        base_openings,
        rounds,
        final_poly,
        final_ext_openings,
        pow_nonce,
    })
}

/// Recorded shift constraint from round `i >= 1` for the verifier's final weight check.
struct ShiftConstraint<E> {
    /// Offset into `all_alphas` where round `i`'s variables begin (`m_0 - m_i`).
    var_offset: usize,
    /// Number of variables `m_i` at the start of round `i`.
    m_i: usize,
    /// Points `[z_{i,0}, z_{i,1}, ..., z_{i,t_{i-1}}]`.
    points: Vec<E>,
    /// Shift challenge `gamma_i`.
    gamma: E,
}

/// Verify a WHIR proof given a callback `eval_w0_on_final_cube(all_alphas)` that
/// returns the `2^{m_M}` evaluations `[w_0(all_alphas, b) for b in {0,1}^{m_M}]`.
pub fn verify<F, E, H, W>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    claim: E,
    proof: &Proof<F, E, H::Output>,
    eval_w0_on_final_cube: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let context = params.context::<H>();
    let num_rounds = params.num_rounds();
    if proof.rounds.len() + 1 != num_rounds {
        return Err(Error("unexpected WHIR round count"));
    }
    if proof.final_poly.len() != (1usize << params.final_vars) {
        return Err(Error("unexpected final polynomial length"));
    }

    transcript.append_message(b"WHIR instance v1", &(context, commitment.root, claim));

    let mut sigma = claim;
    let k0 = params.folding_factors[0];
    let mut prev_alphas =
        verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
    let mut all_alphas = prev_alphas.clone();

    let mut prev_root = commitment.root;
    let mut constraints: Vec<ShiftConstraint<E>> = Vec::with_capacity(num_rounds.saturating_sub(1));

    for round in 1..num_rounds {
        let rp = &proof.rounds[round - 1];
        let m_i = params.round_vars(round);
        let k_i = params.folding_factors[round];

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));
        verify_pow::<H, E>(transcript, params.pow_bits, rp.pow_nonce)?;

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let prev_block_size = 1usize << prev_k;
        let prev_omega = params.domain_generator(round - 1);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let mut folded_vals = Vec::with_capacity(t_prev);
        if round == 1 {
            if !rp.ext_openings.is_empty() || proof.base_openings.len() != t_prev {
                return Err(Error("unexpected round-1 opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&proof.base_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected base block size"));
                }
                let leaf = hash_base_block::<F, H>(&context, 0, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid round-0 Merkle opening"));
                }
                folded_vals.push(fold_block_base(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        } else {
            if rp.ext_openings.len() != t_prev {
                return Err(Error("unexpected extension opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&rp.ext_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected extension block size"));
                }
                let leaf = hash_ext_block::<E, H>(&context, round - 1, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid intermediate Merkle opening"));
                }
                folded_vals.push(fold_block_ext(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        }

        let mut points = Vec::with_capacity(1 + t_prev);
        points.push(z_ood);
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * rp.ood_eval;

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            points.push(z_j);
        }

        constraints.push(ShiftConstraint {
            var_offset: params.num_vars - m_i,
            m_i,
            points,
            gamma: gamma_i,
        });

        let alphas_i = verify_sumcheck_rounds(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    // Final polynomial f_M.
    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);
    verify_pow::<H, E>(transcript, params.pow_bits, proof.pow_nonce)?;

    // Final coset queries against the last committed oracle (round M - 1).
    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let last_omega = params.domain_generator(last_round);
    let last_folded_omega = pow_u64(last_omega, 1u64 << last_k);
    let last_folded_bits = last_domain_bits - last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    if num_rounds == 1 {
        if !proof.final_ext_openings.is_empty() || proof.base_openings.len() != t_last {
            return Err(Error("unexpected final base opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.base_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final base block size"));
            }
            let leaf = hash_base_block::<F, H>(&context, 0, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final base Merkle opening"));
            }
            let folded = fold_block_base(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if folded != expected {
                return Err(Error("final polynomial coset consistency check failed"));
            }
        }
    } else {
        if proof.final_ext_openings.len() != t_last {
            return Err(Error("unexpected final extension opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.final_ext_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final extension block size"));
            }
            let leaf = hash_ext_block::<E, H>(&context, last_round, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final extension Merkle opening"));
            }
            let folded = fold_block_ext(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if folded != expected {
                return Err(Error("final polynomial coset consistency check failed"));
            }
        }
    }

    // Final sumcheck constraint: sum_{b in {0,1}^{m_M}} f_M(b) * w_final(b) == sigma.
    let mut w_final = eval_w0_on_final_cube(&all_alphas)?;
    if w_final.len() != proof.final_poly.len() {
        return Err(Error("final weight cube length mismatch"));
    }
    let m_final = params.final_vars;
    for c in &constraints {
        let prefix_alphas = &all_alphas[c.var_offset..];
        let mut gamma_pow = c.gamma;
        for &z in &c.points {
            // eq(pow(z, m_i), (prefix_alphas, b)) splits into:
            //   prefix_factor = eq(pow(z, m_i - m_M), prefix_alphas)
            //   suffix_table(b) = eq(pow(z^{2^{m_i - m_M}}, m_M), b)
            let prefix_len = c.m_i - m_final;
            debug_assert_eq!(prefix_alphas.len(), prefix_len);
            let mut z_pow = z;
            let mut prefix_factor = gamma_pow;
            for &a in prefix_alphas {
                prefix_factor *= eq_term(z_pow, a);
                z_pow *= z_pow;
            }
            add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
            gamma_pow *= c.gamma;
        }
    }

    let mut lhs = E::zero();
    for (&f_val, &w_val) in proof.final_poly.iter().zip(&w_final) {
        lhs += f_val * w_val;
    }
    if lhs != sigma {
        return Err(Error("final WHIR sumcheck evaluation failed"));
    }

    Ok(())
}

fn prove_sumcheck_rounds_from_base<F: Field, E: AbstractExtensionField<F> + Serialize>(
    transcript: &mut Transcript<E>,
    base_evals: &[F],
    w_evals: &mut Vec<E>,
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
) -> (Vec<SumcheckPoly<E>>, Vec<E>, Vec<E>) {
    if rounds == 0 {
        let f_evals = base_evals.par_iter().copied().map(E::from_base).collect();
        return (Vec::new(), Vec::new(), f_evals);
    }
    let half = base_evals.len() / 2;
    let (h0, c2) = if half >= 4096 {
        let chunk = 4096usize;
        let num_chunks = half.div_ceil(chunk);
        (0..num_chunks)
            .into_par_iter()
            .map(|ch| {
                let start = ch * chunk;
                let end = (start + chunk).min(half);
                let mut s0 = E::zero();
                let mut s2 = E::zero();
                for i in start..end {
                    let f0 = base_evals[2 * i];
                    let df = base_evals[2 * i + 1] - f0;
                    let w0 = w_evals[2 * i];
                    let dw = w_evals[2 * i + 1] - w0;
                    s0 += w0 * f0;
                    s2 += dw * df;
                }
                (s0, s2)
            })
            .reduce(|| (E::zero(), E::zero()), |a, b| (a.0 + b.0, a.1 + b.1))
    } else {
        let mut s0 = E::zero();
        let mut s2 = E::zero();
        for i in 0..half {
            let f0 = base_evals[2 * i];
            let df = base_evals[2 * i + 1] - f0;
            let w0 = w_evals[2 * i];
            let dw = w_evals[2 * i + 1] - w0;
            s0 += w0 * f0;
            s2 += dw * df;
        }
        (s0, s2)
    };

    let poly0 = projective_sumcheck_poly(*sigma, h0, c2);
    debug_assert_eq!(poly0.boolean_sum(), *sigma);

    transcript.append_message(b"WHIR sumcheck poly v1", &(whir_round as u64, 0u64, &poly0));
    let alpha0: E = transcript.get_challenge(b"WHIR sumcheck alpha v1");
    *sigma = poly0.eval(alpha0);

    let mut f_evals: Vec<E> = if half >= 4096 {
        let next_f = (0..half)
            .into_par_iter()
            .map(|i| {
                let f0 = base_evals[2 * i];
                let diff = base_evals[2 * i + 1] - f0;
                alpha0 * diff + f0
            })
            .collect();
        let next_w = (0..half)
            .into_par_iter()
            .map(|i| w_evals[2 * i] + alpha0 * (w_evals[2 * i + 1] - w_evals[2 * i]))
            .collect();
        *w_evals = next_w;
        next_f
    } else {
        let mut next_f = Vec::with_capacity(half);
        for i in 0..half {
            let f0 = base_evals[2 * i];
            next_f.push(alpha0 * (base_evals[2 * i + 1] - f0) + f0);
            w_evals[i] = w_evals[2 * i] + alpha0 * (w_evals[2 * i + 1] - w_evals[2 * i]);
        }
        w_evals.truncate(half);
        next_f
    };

    let mut polys = Vec::with_capacity(rounds);
    let mut alphas = Vec::with_capacity(rounds);
    polys.push(poly0);
    alphas.push(alpha0);

    if rounds > 1 {
        let (rest_polys, rest_alphas) = prove_sumcheck_rounds_with_offset(
            transcript,
            &mut f_evals,
            w_evals,
            sigma,
            rounds - 1,
            whir_round,
            1,
        );
        polys.extend(rest_polys);
        alphas.extend(rest_alphas);
    }

    (polys, alphas, f_evals)
}

fn prove_sumcheck_rounds<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    f_evals: &mut Vec<E>,
    w_evals: &mut Vec<E>,
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
) -> (Vec<SumcheckPoly<E>>, Vec<E>) {
    prove_sumcheck_rounds_with_offset(transcript, f_evals, w_evals, sigma, rounds, whir_round, 0)
}

fn prove_sumcheck_rounds_with_offset<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    f_evals: &mut Vec<E>,
    w_evals: &mut Vec<E>,
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
    step_offset: usize,
) -> (Vec<SumcheckPoly<E>>, Vec<E>) {
    let mut polys = Vec::with_capacity(rounds);
    let mut alphas = Vec::with_capacity(rounds);

    for local_step in 0..rounds {
        let step = step_offset + local_step;
        let half = f_evals.len() / 2;
        let (h0, c2) = if half >= 4096 {
            let chunk = 4096usize;
            let num_chunks = half.div_ceil(chunk);
            (0..num_chunks)
                .into_par_iter()
                .map(|ch| {
                    let start = ch * chunk;
                    let end = (start + chunk).min(half);
                    let mut s0 = E::zero();
                    let mut s2 = E::zero();
                    for i in start..end {
                        let f0 = f_evals[2 * i];
                        let df = f_evals[2 * i + 1] - f0;
                        let w0 = w_evals[2 * i];
                        let dw = w_evals[2 * i + 1] - w0;
                        s0 += f0 * w0;
                        s2 += df * dw;
                    }
                    (s0, s2)
                })
                .reduce(|| (E::zero(), E::zero()), |a, b| (a.0 + b.0, a.1 + b.1))
        } else {
            let mut s0 = E::zero();
            let mut s2 = E::zero();
            for i in 0..half {
                let f0 = f_evals[2 * i];
                let df = f_evals[2 * i + 1] - f0;
                let w0 = w_evals[2 * i];
                let dw = w_evals[2 * i + 1] - w0;
                s0 += f0 * w0;
                s2 += df * dw;
            }
            (s0, s2)
        };

        let poly = projective_sumcheck_poly(*sigma, h0, c2);
        debug_assert_eq!(poly.boolean_sum(), *sigma);

        transcript.append_message(
            b"WHIR sumcheck poly v1",
            &(whir_round as u64, step as u64, &poly),
        );
        let alpha = transcript.get_challenge(b"WHIR sumcheck alpha v1");
        *sigma = poly.eval(alpha);

        // Fold f_evals and w_evals in place.
        if half >= 4096 {
            let next_f: Vec<E> = (0..half)
                .into_par_iter()
                .map(|i| f_evals[2 * i] + alpha * (f_evals[2 * i + 1] - f_evals[2 * i]))
                .collect();
            let next_w: Vec<E> = (0..half)
                .into_par_iter()
                .map(|i| w_evals[2 * i] + alpha * (w_evals[2 * i + 1] - w_evals[2 * i]))
                .collect();
            *f_evals = next_f;
            *w_evals = next_w;
        } else {
            for i in 0..half {
                f_evals[i] = f_evals[2 * i] + alpha * (f_evals[2 * i + 1] - f_evals[2 * i]);
                w_evals[i] = w_evals[2 * i] + alpha * (w_evals[2 * i + 1] - w_evals[2 * i]);
            }
            f_evals.truncate(half);
            w_evals.truncate(half);
        }

        polys.push(poly);
        alphas.push(alpha);
    }

    (polys, alphas)
}

fn verify_sumcheck_rounds<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    polys: &[SumcheckPoly<E>],
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
) -> Result<Vec<E>, Error> {
    if polys.len() != rounds {
        return Err(Error("unexpected sumcheck round count"));
    }
    let mut alphas = Vec::with_capacity(rounds);
    for (step, poly) in polys.iter().enumerate() {
        if poly.boolean_sum() != *sigma {
            return Err(Error("sumcheck round check failed"));
        }
        transcript.append_message(
            b"WHIR sumcheck poly v1",
            &(whir_round as u64, step as u64, poly),
        );
        let alpha = transcript.get_challenge(b"WHIR sumcheck alpha v1");
        *sigma = poly.eval(alpha);
        alphas.push(alpha);
    }
    Ok(alphas)
}

#[inline]
fn eq_term<E: Field>(p: E, x: E) -> E {
    (E::one() - p) * (E::one() - x) + p * x
}

/// Evaluate a multilinear polynomial (given by its `2^m` Boolean hypercube values)
/// at `pow(z, m) = (z, z^2, ..., z^{2^{m-1}})`.
pub fn eval_multilinear_at_pow<E: Field>(evals: &[E], z: E, m: usize) -> E {
    debug_assert_eq!(evals.len(), 1usize << m);
    if m == 0 {
        return evals[0];
    }
    let mut cur = evals.to_vec();
    let mut z_pow = z;
    for _ in 0..m {
        let half = cur.len() / 2;
        for i in 0..half {
            cur[i] = cur[2 * i] + z_pow * (cur[2 * i + 1] - cur[2 * i]);
        }
        cur.truncate(half);
        z_pow *= z_pow;
    }
    cur[0]
}

/// Add `sum_{(z, scale)} scale * eq(pow(z, m), b)` for all `b in {0,1}^m` into `dst`,
/// parallelized over high-bit chunks so every worker stays L2-cache-resident with
/// zero giant temporary allocations.
pub fn add_many_pow_eq_tables<E: Field>(dst: &mut [E], pts_and_scales: &[(E, E)], m: usize) {
    debug_assert_eq!(dst.len(), 1usize << m);
    if m == 0 {
        for &(_, scale) in pts_and_scales {
            dst[0] += scale;
        }
        return;
    }
    if m <= 10 || pts_and_scales.len() <= 2 {
        for &(z, scale) in pts_and_scales {
            add_pow_eq_table(dst, z, m, scale);
        }
        return;
    }
    // Split m = m_hi + m_lo with 2^{m_hi} = 256 parallel chunks of size 2^{m_lo}.
    let m_hi = 8usize.min(m);
    let m_lo = m - m_hi;
    let chunk_len = 1usize << m_lo;
    // Precompute pow(z, m) for every point once.
    let all_pows: Vec<(Vec<E>, E)> = pts_and_scales
        .iter()
        .map(|&(z, scale)| {
            let mut pows = Vec::with_capacity(m);
            let mut cur = z;
            for _ in 0..m {
                pows.push(cur);
                cur *= cur;
            }
            (pows, scale)
        })
        .collect();

    dst.par_chunks_exact_mut(chunk_len)
        .enumerate()
        .for_each(|(hi_idx, chunk)| {
            let mut local = vec![E::zero(); chunk_len];
            for (pows, scale) in &all_pows {
                // High bits are pows[m_lo .. m].
                let mut hi_scale = *scale;
                for bit in 0..m_hi {
                    let p = pows[m_lo + bit];
                    if (hi_idx >> bit) & 1 == 1 {
                        hi_scale *= p;
                    } else {
                        hi_scale *= E::one() - p;
                    }
                }
                local[0] = hi_scale;
                let mut size = 1usize;
                for &p in pows[..m_lo].iter().rev() {
                    let one_minus_p = E::one() - p;
                    for i in (0..size).rev() {
                        let v = local[i];
                        local[2 * i] = v * one_minus_p;
                        local[2 * i + 1] = v * p;
                    }
                    size *= 2;
                }
                for (d, &v) in chunk.iter_mut().zip(&local) {
                    *d += v;
                }
            }
        });
}

/// Add `sum_{(z, scale)} scale * eq(pow(z, m), b)` for base-field points `z in F`
/// and extension scales `scale in E`, using `E * F` scalar multiplications (4x faster
/// than extension-by-extension multiplication for `GoldilocksExtension4`).
pub fn add_many_pow_eq_tables_base<F, E>(dst: &mut [E], pts_and_scales: &[(F, E)], m: usize)
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    debug_assert_eq!(dst.len(), 1usize << m);
    if pts_and_scales.is_empty() {
        return;
    }
    if m == 0 {
        for &(_, scale) in pts_and_scales {
            dst[0] += scale;
        }
        return;
    }
    if m <= 10 || pts_and_scales.len() <= 2 {
        for &(z, scale) in pts_and_scales {
            add_pow_eq_table(dst, E::from_base(z), m, scale);
        }
        return;
    }
    let m_hi = 8usize.min(m);
    let m_lo = m - m_hi;
    let chunk_len = 1usize << m_lo;
    let all_pows: Vec<(Vec<F>, E)> = pts_and_scales
        .iter()
        .map(|&(z, scale)| {
            let mut pows = Vec::with_capacity(m);
            let mut cur = z;
            for _ in 0..m {
                pows.push(cur);
                cur *= cur;
            }
            (pows, scale)
        })
        .collect();

    dst.par_chunks_exact_mut(chunk_len)
        .enumerate()
        .for_each(|(hi_idx, chunk)| {
            let mut local = vec![E::zero(); chunk_len];
            for (pows, scale) in &all_pows {
                let mut hi_factor = F::one();
                for bit in 0..m_hi {
                    let p = pows[m_lo + bit];
                    if (hi_idx >> bit) & 1 == 1 {
                        hi_factor *= p;
                    } else {
                        hi_factor *= F::one() - p;
                    }
                }
                local[0] = *scale * hi_factor;
                let mut size = 1usize;
                for &p in pows[..m_lo].iter().rev() {
                    let one_minus_p = F::one() - p;
                    for i in (0..size).rev() {
                        let v = local[i];
                        local[2 * i] = v * one_minus_p;
                        local[2 * i + 1] = v * p;
                    }
                    size *= 2;
                }
                for (d, &v) in chunk.iter_mut().zip(&local) {
                    *d += v;
                }
            }
        });
}

/// Add `scale * eq(pow(z, m), b)` for all `b in {0,1}^m` into `dst`.
pub fn add_pow_eq_table<E: Field>(dst: &mut [E], z: E, m: usize, scale: E) {
    debug_assert_eq!(dst.len(), 1usize << m);
    if m == 0 {
        dst[0] += scale;
        return;
    }
    let mut pows = Vec::with_capacity(m);
    let mut cur = z;
    for _ in 0..m {
        pows.push(cur);
        cur *= cur;
    }
    let mut buf = vec![E::zero(); 1usize << m];
    buf[0] = scale;
    let mut size = 1usize;
    for &p in pows.iter().rev() {
        let one_minus_p = E::one() - p;
        for i in (0..size).rev() {
            let v = buf[i];
            buf[2 * i] = v * one_minus_p;
            buf[2 * i + 1] = v * p;
        }
        size *= 2;
    }
    for (d, v) in dst.iter_mut().zip(&buf) {
        *d += *v;
    }
}

/// Fold a base-field coset block of size `2^k` at `block_idx` in domain `L`
/// (`|L| = 2^domain_bits`, generator `omega`) with challenges `alphas[0..k]`.
pub fn fold_block_base<F, E>(
    block: &[F],
    block_idx: usize,
    domain_bits: usize,
    omega: F,
    alphas: &[E],
) -> E
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    let ext_block: Vec<E> = block.iter().copied().map(E::from_base).collect();
    fold_block_ext(&ext_block, block_idx, domain_bits, omega, alphas)
}

/// Fold an extension-field coset block of size `2^k` at `block_idx` in domain `L`
/// (`|L| = 2^domain_bits`, generator `omega`) with challenges `alphas[0..k]`.
pub fn fold_block_ext<F, E>(
    block: &[E],
    block_idx: usize,
    domain_bits: usize,
    omega: F,
    alphas: &[E],
) -> E
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    let k = alphas.len();
    debug_assert_eq!(block.len(), 1usize << k);
    let inv_two = E::from_base(F::one() / (F::one() + F::one()));
    let mut cur = block.to_vec();
    let mut cur_omega = omega;
    let mut cur_bits = domain_bits;

    for (step, &alpha) in alphas.iter().enumerate() {
        let rem = k - step;
        let half = 1usize << (rem - 1);
        let cur_len = 1usize << cur_bits;
        for j in 0..half {
            let global_left_idx = (block_idx << rem) | (2 * j);
            let exp = bit_reverse_index(global_left_idx, cur_bits);
            // x = cur_omega^exp, so x^{-1} = cur_omega^{(cur_len - exp) mod cur_len}.
            let inv_exp = (cur_len - exp) & (cur_len - 1);
            let x_inv = E::from_base(pow_u64(cur_omega, inv_exp as u64));
            let a = cur[2 * j];
            let b = cur[2 * j + 1];
            cur[j] = ((a + b) + alpha * (a - b) * x_inv) * inv_two;
        }
        cur.truncate(half);
        cur_omega *= cur_omega;
        cur_bits -= 1;
    }
    cur[0]
}

/// In-place fast Möbius transform: converts Boolean hypercube evaluations
/// `f(b_1, ..., b_m)` (bit 0 = `b_1`) to multilinear monomial coefficients.
pub fn evals_to_monomial_coeffs<F: Field>(values: &mut [F]) {
    let n = values.len();
    debug_assert!(n.is_power_of_two());
    let mut stride = 1usize;
    while stride < n {
        let step = stride << 1;
        if n >= 8192 && n / step >= 4 {
            values.par_chunks_exact_mut(step).for_each(|chunk| {
                let (lo, hi) = chunk.split_at_mut(stride);
                for j in 0..stride {
                    hi[j] -= lo[j];
                }
            });
        } else if stride >= 4096 {
            for chunk in values.chunks_exact_mut(step) {
                let (lo, hi) = chunk.split_at_mut(stride);
                lo.par_chunks_mut(2048)
                    .zip(hi.par_chunks_mut(2048))
                    .for_each(|(l, h)| {
                        for j in 0..l.len() {
                            h[j] -= l[j];
                        }
                    });
            }
        } else {
            for chunk in values.chunks_exact_mut(step) {
                let (lo, hi) = chunk.split_at_mut(stride);
                for j in 0..stride {
                    hi[j] -= lo[j];
                }
            }
        }
        stride = step;
    }
}

/// Radix-2 decimation-in-frequency FFT over `F`, outputting evaluations in
/// bit-reversed order: `out[bit_rev(j, log N)] = P(omega^j)`.
///
/// Uses a single precomputed twiddle table and parallelizes both top-level
/// (wide-butterfly) and lower-level (multi-block) stages.
pub fn fft_bit_reversed_base<F: Field>(coeffs: &[F], domain_len: usize, omega: F) -> Vec<F> {
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    let mut a = vec![F::zero(); domain_len];
    a[..coeffs.len()].copy_from_slice(coeffs);
    if domain_len <= 1 {
        return a;
    }

    // Single precomputed twiddle table of size domain_len / 2: twiddles[j] = omega^j.
    let half_max = domain_len >> 1;
    let mut twiddles = Vec::with_capacity(half_max);
    let mut w = F::one();
    for _ in 0..half_max {
        twiddles.push(w);
        w *= omega;
    }

    let mut len = domain_len;
    let mut stride = 1usize;
    while len >= 2 {
        let half = len >> 1;
        if domain_len >= 4096 && domain_len / len >= 4 {
            a.par_chunks_exact_mut(len).for_each(|chunk| {
                let (left, right) = chunk.split_at_mut(half);
                for j in 0..half {
                    let u = left[j];
                    let v = right[j];
                    left[j] = u + v;
                    right[j] = (u - v) * twiddles[j * stride];
                }
            });
        } else if half >= 4096 {
            for chunk in a.chunks_exact_mut(len) {
                let (left, right) = chunk.split_at_mut(half);
                left.par_chunks_mut(2048)
                    .zip(right.par_chunks_mut(2048))
                    .enumerate()
                    .for_each(|(blk, (l_blk, r_blk))| {
                        let base = blk * 2048;
                        for j in 0..l_blk.len() {
                            let u = l_blk[j];
                            let v = r_blk[j];
                            l_blk[j] = u + v;
                            r_blk[j] = (u - v) * twiddles[(base + j) * stride];
                        }
                    });
            }
        } else {
            for chunk in a.chunks_exact_mut(len) {
                let (left, right) = chunk.split_at_mut(half);
                for j in 0..half {
                    let u = left[j];
                    let v = right[j];
                    left[j] = u + v;
                    right[j] = (u - v) * twiddles[j * stride];
                }
            }
        }
        len = half;
        stride <<= 1;
    }
    a
}

/// Hardware-accelerated (`concrete-ntt`) cyclic DIF FFT over `NTTField` `F`.
///
/// Runs `top_stages` parallel radix-2 DIF stages (skipping zero-padded upper
/// coefficients and computing twiddles in registers without allocating a giant
/// twiddle table), then dispatches all `2^{top_stages}` independent sub-FFTs
/// in parallel using in-place globally cached `F::get_ntt_table` (`concrete-ntt`).
pub fn fft_bit_reversed_ntt<F: NTTField>(coeffs: &[F], domain_len: usize, omega: F) -> Vec<F> {
    let top_stages = if domain_len >= 1 << 16 {
        4
    } else if domain_len >= 1 << 12 {
        3
    } else if domain_len >= 1 << 8 {
        2
    } else {
        0
    };
    fft_bit_reversed_ntt_staged(coeffs, domain_len, omega, top_stages)
}

fn fft_bit_reversed_ntt_staged<F: NTTField>(
    coeffs: &[F],
    domain_len: usize,
    omega: F,
    top_stages: usize,
) -> Vec<F> {
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    if domain_len < 64 {
        return fft_bit_reversed_base(coeffs, domain_len, omega);
    }
    let mut a = vec![F::zero(); domain_len];
    a[..coeffs.len()].copy_from_slice(coeffs);

    // Execute `top_stages` parallel DIF stages so all CPU cores run cache-sized
    // `concrete-ntt` sub-transforms simultaneously.
    let mut len = domain_len;
    let mut cur_omega = omega;
    let mut nonzero_prefix = coeffs.len();
    for _ in 0..top_stages {
        if len < 128 {
            break;
        }
        let half = len >> 1;
        if nonzero_prefix <= half {
            // Right half of every chunk is identically zero before this stage.
            let active = nonzero_prefix;
            let num_chunks = domain_len / len;
            if num_chunks >= 4 {
                a.par_chunks_exact_mut(len).for_each(|chunk| {
                    let (left, right) = chunk.split_at_mut(half);
                    let mut w = F::one();
                    for j in 0..active {
                        right[j] = left[j] * w;
                        w *= cur_omega;
                    }
                });
            } else {
                for chunk in a.chunks_exact_mut(len) {
                    let (left, right) = chunk.split_at_mut(half);
                    left[..active]
                        .par_chunks(2048)
                        .zip(right[..active].par_chunks_mut(2048))
                        .enumerate()
                        .for_each(|(blk, (l_blk, r_blk))| {
                            let mut w = pow_u64(cur_omega, (blk * 2048) as u64);
                            for j in 0..l_blk.len() {
                                r_blk[j] = l_blk[j] * w;
                                w *= cur_omega;
                            }
                        });
                }
            }
        } else {
            let num_chunks = domain_len / len;
            if num_chunks >= 4 {
                a.par_chunks_exact_mut(len).for_each(|chunk| {
                    let (left, right) = chunk.split_at_mut(half);
                    let mut w = F::one();
                    for j in 0..half {
                        let u = left[j];
                        let v = right[j];
                        left[j] = u + v;
                        right[j] = (u - v) * w;
                        w *= cur_omega;
                    }
                });
            } else {
                for chunk in a.chunks_exact_mut(len) {
                    let (left, right) = chunk.split_at_mut(half);
                    left.par_chunks_mut(2048)
                        .zip(right.par_chunks_mut(2048))
                        .enumerate()
                        .for_each(|(blk, (l_blk, r_blk))| {
                            let mut w = pow_u64(cur_omega, (blk * 2048) as u64);
                            for j in 0..l_blk.len() {
                                let u = l_blk[j];
                                let v = r_blk[j];
                                l_blk[j] = u + v;
                                r_blk[j] = (u - v) * w;
                                w *= cur_omega;
                            }
                        });
                }
            }
            nonzero_prefix = half;
        }
        len = half;
        cur_omega *= cur_omega;
    }

    if len < domain_len {
        a.par_chunks_exact_mut(len).for_each(|chunk| {
            fft_bit_reversed_ntt_serial_inplace(chunk, cur_omega);
        });
    } else {
        fft_bit_reversed_ntt_serial_inplace(&mut a, cur_omega);
    }
    a
}

/// Serial in-place fast Möbius transform (avoids nested rayon overhead inside parallel row loops).
#[inline]
fn evals_to_monomial_coeffs_serial<F: Field>(values: &mut [F]) {
    let n = values.len();
    debug_assert!(n.is_power_of_two());
    let mut stride = 1usize;
    while stride < n {
        let step = stride << 1;
        for chunk in values.chunks_exact_mut(step) {
            let (lo, hi) = chunk.split_at_mut(stride);
            for j in 0..stride {
                hi[j] -= lo[j];
            }
        }
        stride = step;
    }
}

/// Zero-skipping serial cyclic DIF FFT from a possibly shorter coefficient slice (`coeffs.len() <= domain_len`),
/// skipping butterfly additions/subtractions on zero-padded upper halves.
fn fft_bit_reversed_ntt_serial_from_coeffs<F: NTTField>(
    coeffs: &[F],
    domain_len: usize,
    mut omega: F,
) -> Vec<F> {
    use algebra::transformation::AbstractNTT;
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    if domain_len < 64 {
        return fft_bit_reversed_base(coeffs, domain_len, omega);
    }
    let mut buf = vec![F::zero(); domain_len];
    let mut active = coeffs.len();
    buf[..active].copy_from_slice(coeffs);
    let mut cur: &mut [F] = &mut buf;
    while cur.len() >= 64 {
        let len = cur.len();
        let log_n = len.ilog2();
        if log_n > 28 {
            break;
        }
        let Ok(table) = F::get_ntt_table(log_n - 1) else {
            break;
        };
        if table.root() != omega {
            break;
        }
        let half = len >> 1;
        let (left, right) = cur.split_at_mut(half);
        if active <= half {
            right[..active].copy_from_slice(&left[..active]);
        } else {
            let overlap = active - half;
            for j in 0..overlap {
                let c0 = left[j];
                let c1 = right[j];
                left[j] = c0 + c1;
                right[j] = c0 - c1;
            }
            right[overlap..half].copy_from_slice(&left[overlap..half]);
            active = half;
        }
        table.transform_slice(right);
        cur = left;
        omega *= omega;
    }
    if cur.len() > 1 {
        let done = fft_bit_reversed_base(cur, cur.len(), omega);
        cur.copy_from_slice(&done);
    }
    buf
}

/// Zero-allocation in-place cyclic DIF FFT using cached `concrete-ntt` negacyclic plans.
fn fft_bit_reversed_ntt_serial_inplace<F: NTTField>(buf: &mut [F], mut omega: F) {
    use algebra::transformation::AbstractNTT;
    let mut cur = buf;
    while cur.len() >= 64 {
        let len = cur.len();
        let log_n = len.ilog2();
        if log_n > 28 {
            break;
        }
        let Ok(table) = F::get_ntt_table(log_n - 1) else {
            break;
        };
        if table.root() != omega {
            break;
        }
        let half = len >> 1;
        let (left, right) = cur.split_at_mut(half);
        for j in 0..half {
            let c0 = left[j];
            let c1 = right[j];
            left[j] = c0 + c1;
            right[j] = c0 - c1;
        }
        table.transform_slice(right);
        cur = left;
        omega *= omega;
    }
    if cur.len() > 1 {
        let done = fft_bit_reversed_base(cur, cur.len(), omega);
        cur.copy_from_slice(&done);
    }
}

/// Radix-2 DIF FFT of an extension-field polynomial using base-field twiddles.
pub fn fft_bit_reversed_ext<F, E>(coeffs: &[E], domain_len: usize, omega: F) -> Vec<E>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
{
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    // All E::D coordinates run in parallel, so 2 top stages per coordinate yields
    // 4 * E::D concurrent L3-resident `concrete-ntt` workers.
    let top_stages = if domain_len >= 1 << 14 { 2 } else { 0 };
    let coords: Vec<Vec<F>> = (0..E::D)
        .into_par_iter()
        .map(|d| {
            let mut c = vec![F::zero(); coeffs.len()];
            for (i, v) in coeffs.iter().enumerate() {
                c[i] = v.as_base_slice().get(d).copied().unwrap_or_else(F::zero);
            }
            fft_bit_reversed_ntt_staged(&c, domain_len, omega, top_stages)
        })
        .collect();
    (0..domain_len)
        .into_par_iter()
        .map(|i| E::from_base_fn(|d| coords[d][i]))
        .collect()
}

/// Bit-reverse the lowest `bits` bits of `idx`.
#[inline]
pub fn bit_reverse_index(idx: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        idx.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// Square-and-multiply exponentiation.
#[inline]
pub fn pow_u64<F: Field>(mut base: F, mut exp: u64) -> F {
    let mut acc = F::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc *= base;
        }
        base *= base;
        exp >>= 1;
    }
    acc
}

fn sample_ext_challenge<F, E>(transcript: &mut Transcript<E>, label: &'static [u8]) -> E
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    transcript.get_challenge(label)
}

fn sample_indices<E: Field>(
    transcript: &mut Transcript<E>,
    domain_blocks: usize,
    count: usize,
) -> Vec<usize> {
    debug_assert!(domain_blocks.is_power_of_two());
    let mask = domain_blocks - 1;
    let mut bytes = vec![0u8; count * 8];
    transcript.get_challenge_bytes(b"WHIR coset queries v1", &mut bytes);
    bytes
        .chunks_exact(8)
        .map(|c| {
            let mut arr = [0u8; 8];
            arr.copy_from_slice(c);
            (u64::from_le_bytes(arr) as usize) & mask
        })
        .collect()
}

fn hash_value<H: Hash, T: Serialize>(value: &T) -> H::Output {
    let mut stack_buf = [0u8; 2048];
    let mut hasher = H::new();
    if let Ok(used) =
        bincode::serde::encode_into_slice(value, &mut stack_buf, bincode::config::standard())
    {
        hasher.update_hash_value(&stack_buf[..used]);
    } else {
        let bytes = bincode::serde::encode_to_vec(value, bincode::config::standard())
            .expect("WHIR hash serialization");
        hasher.update_hash_value(&bytes);
    }
    hasher.output_reset()
}

fn hash_value_fixed<H: Hash, T: Serialize>(value: &T) -> H::Output {
    let mut stack_buf = [0u8; 2048];
    let mut hasher = H::new();
    let cfg = bincode::config::standard().with_fixed_int_encoding();
    if let Ok(used) = bincode::serde::encode_into_slice(value, &mut stack_buf, cfg) {
        hasher.update_hash_value(&stack_buf[..used]);
    } else {
        let bytes = bincode::serde::encode_to_vec(value, cfg).expect("WHIR hash serialization");
        hasher.update_hash_value(&bytes);
    }
    hasher.output_reset()
}

fn hash_base_block<F: Serialize, H: Hash>(
    context: &H::Output,
    round: usize,
    block_idx: usize,
    values: &[F],
) -> H::Output {
    hash_value_fixed::<H, _>(&(b"WHB1", context, round as u32, block_idx as u64, values))
}

fn hash_ext_block<E: Serialize, H: Hash>(
    context: &H::Output,
    round: usize,
    block_idx: usize,
    values: &[E],
) -> H::Output {
    hash_value_fixed::<H, _>(&(b"WHE1", context, round as u32, block_idx as u64, values))
}

/// Multi-root batched WHIR proof (Construction 5.5 + joint sumcheck reduction).
///
/// Reduces `R` committed base-field oracles with distinct weight polynomials to a
/// single shared WHIR folding chain, eliminating `(R - 1)` copies of all
/// intermediate rounds, OOD samples, sumchecks, and final polynomial openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MultiRootProof<F, E, O> {
    /// Joint `m_0`-round sumcheck polynomials reducing distinct weights to one point `z*`.
    pub joint_sumcheck: Vec<SumcheckPoly<E>>,
    /// Claimed evaluations `[f^{(0)}(z*), ..., f^{(R-1)}(z*)]` at the shared point `z*`.
    pub evals_at_point: Vec<E>,
    /// Initial `k_0`-round sumcheck for the combined polynomial `sum_r eta^r f^{(r)}`.
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-root base-field coset openings for round 0: `multi_base_openings[r][j]`
    /// opens coset `query_indices[j]` in root `r`.
    pub multi_base_openings: Vec<Vec<BaseBlockOpening<F, O>>>,
    /// Shared intermediate WHIR rounds `i = 1..M-1` (executed once across all `R` roots).
    pub rounds: Vec<RoundProof<E, O>>,
    /// Shared final multilinear polynomial `f_M` (length `2^{m_M}`).
    pub final_poly: Vec<E>,
    /// Shared final extension coset openings from `f_{M-1}` (empty when `M == 1`).
    pub final_ext_openings: Vec<ExtBlockOpening<E, O>>,
}

/// Prove `R` weighted linear constraints `<f^{(r)}, weight_tables[r]> = claims[r]`
/// across `R` base-field WHIR commitments in a single shared WHIR proof.
pub fn prove_multi_root<F, E, H>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&State<F, H>],
    mut weight_tables: Vec<Vec<E>>,
    claims: &[E],
) -> Result<MultiRootProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let num_roots = states.len();
    if num_roots == 0 || weight_tables.len() != num_roots || claims.len() != num_roots {
        return Err(Error("multi-root count mismatch"));
    }
    let expected_len = 1usize << params.num_vars;
    let context = params.context::<H>();
    let mut roots = Vec::with_capacity(num_roots);
    for (st, wt) in states.iter().zip(&weight_tables) {
        if st.evals.len() != expected_len || wt.len() != expected_len {
            return Err(Error("multi-root table length mismatch"));
        }
        if st.context != context {
            return Err(Error("multi-root state context mismatch"));
        }
        roots.push(st.tree.root);
    }

    transcript.append_message(b"WHIR multi-root instance v1", &(context, &roots, claims));

    // Stage A: Joint m_0-round sumcheck reducing distinct weights to a single point z*.
    let gamma: E = transcript.get_challenge(b"WHIR multi-root gamma v1");
    let mut sigma_joint = E::zero();
    let mut gamma_pow = E::one();
    for (r, &c) in claims.iter().enumerate() {
        sigma_joint += gamma_pow * c;
        if gamma_pow != E::one() {
            for w in &mut weight_tables[r] {
                *w *= gamma_pow;
            }
        }
        gamma_pow *= gamma;
    }

    let mut f_tables: Vec<Vec<E>> = states
        .iter()
        .map(|st| st.evals.iter().copied().map(E::from_base).collect())
        .collect();
    let inv_two = E::one() / (E::one() + E::one());
    let mut joint_sumcheck = Vec::with_capacity(params.num_vars);
    let mut z_star = Vec::with_capacity(params.num_vars);

    for step in 0..params.num_vars {
        let half = f_tables[0].len() / 2;
        let mut h0 = E::zero();
        let mut h1 = E::zero();
        let mut h2 = E::zero();
        for (ft, wt) in f_tables.iter().zip(&weight_tables) {
            for i in 0..half {
                let f0 = ft[2 * i];
                let f1 = ft[2 * i + 1];
                let w0 = wt[2 * i];
                let w1 = wt[2 * i + 1];
                h0 += f0 * w0;
                h1 += f1 * w1;
                h2 += (f1 + f1 - f0) * (w1 + w1 - w0);
            }
        }
        let c0 = h0;
        let c2 = (h2 - h1 - h1 + h0) * inv_two;
        let c1 = h1 - c0 - c2;
        let poly = SumcheckPoly { c0, c1, c2 };
        debug_assert_eq!(poly.boolean_sum(), sigma_joint);

        transcript.append_message(b"WHIR joint sumcheck poly v1", &(step as u64, &poly));
        let alpha: E = transcript.get_challenge(b"WHIR joint sumcheck alpha v1");
        sigma_joint = poly.eval(alpha);

        for (ft, wt) in f_tables.iter_mut().zip(weight_tables.iter_mut()) {
            for i in 0..half {
                ft[i] = ft[2 * i] + alpha * (ft[2 * i + 1] - ft[2 * i]);
                wt[i] = wt[2 * i] + alpha * (wt[2 * i + 1] - wt[2 * i]);
            }
            ft.truncate(half);
            wt.truncate(half);
        }
        joint_sumcheck.push(poly);
        z_star.push(alpha);
    }

    let evals_at_point: Vec<E> = f_tables.iter().map(|ft| ft[0]).collect();
    transcript.append_message(b"WHIR multi-root evals v1", &evals_at_point);

    // Stage B: Combine all R polynomials with fresh challenge eta and run ONE WHIR proof.
    let eta: E = transcript.get_challenge(b"WHIR multi-root eta v1");
    let mut eta_pows = Vec::with_capacity(num_roots);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &v in &evals_at_point {
        eta_pows.push(cur_eta);
        sigma += cur_eta * v;
        cur_eta *= eta;
    }

    let mut f_evals = vec![E::zero(); expected_len];
    for (st, &ep) in states.iter().zip(&eta_pows) {
        for (dst, &src) in f_evals.iter_mut().zip(&st.evals) {
            *dst += ep * E::from_base(src);
        }
    }
    let mut weight_table = build_eq_table(&z_star);

    let k0 = params.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas) =
        prove_sumcheck_rounds(transcript, &mut f_evals, &mut weight_table, &mut sigma, k0, 0);

    let num_rounds = params.num_rounds();
    let mut multi_base_openings = Vec::new();
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;

    for round in 1..num_rounds {
        let m_i = params.round_vars(round);
        let domain_len_i = params.domain_len(round);
        let omega_i = params.domain_generator(round);
        let k_i = params.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i: Vec<H::Output> = codeword_i
            .par_chunks_exact(block_size_i)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(&context, round, block_idx, block))
            .collect();
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let y_ood = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, y_ood));

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = params.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let mut folded_vals = Vec::with_capacity(t_prev);
        let mut ext_openings = Vec::new();

        if round == 1 {
            multi_base_openings = vec![Vec::with_capacity(t_prev); num_roots];
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let mut combined_folded = E::zero();
                for (r, st) in states.iter().enumerate() {
                    let block = st.codeword[start..start + prev_block_size].to_vec();
                    let folded = fold_block_base(
                        &block,
                        block_idx,
                        prev_domain_bits,
                        prev_omega,
                        &prev_alphas,
                    );
                    combined_folded += eta_pows[r] * folded;
                    multi_base_openings[r].push(BaseBlockOpening {
                        values: block,
                        path: st.tree.query(block_idx),
                    });
                }
                folded_vals.push(combined_folded);
            }
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            ext_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = prev_cw[start..start + prev_block_size].to_vec();
                let folded = fold_block_ext(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                ext_openings.push(ExtBlockOpening {
                    values: block,
                    path: prev_t.query(block_idx),
                });
            }
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut weight_table, z_ood, m_i, gamma_pow);

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            add_pow_eq_table(&mut weight_table, z_j, m_i, gamma_pow);
        }

        let (sumcheck_i, alphas_i) = prove_sumcheck_rounds(
            transcript,
            &mut f_evals,
            &mut weight_table,
            &mut sigma,
            k_i,
            round,
        );

        rounds.push(RoundProof {
            root: root_i,
            ood_eval: y_ood,
            ext_openings,
            sumcheck: sumcheck_i,
            pow_nonce: 0,
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);

    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    let mut final_ext_openings = Vec::new();
    if num_rounds == 1 {
        multi_base_openings = vec![Vec::with_capacity(t_last); num_roots];
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            for (r, st) in states.iter().enumerate() {
                let block = st.codeword[start..start + last_block_size].to_vec();
                multi_base_openings[r].push(BaseBlockOpening {
                    values: block,
                    path: st.tree.query(block_idx),
                });
            }
        }
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        final_ext_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = prev_cw[start..start + last_block_size].to_vec();
            final_ext_openings.push(ExtBlockOpening {
                values: block,
                path: prev_t.query(block_idx),
            });
        }
    }

    Ok(MultiRootProof {
        joint_sumcheck,
        evals_at_point,
        initial_sumcheck,
        multi_base_openings,
        rounds,
        final_poly,
        final_ext_openings,
    })
}

/// Compact shared-weight multi-root WHIR proof across `R` base-field commitments,
/// combining all `R` polynomials with one challenge `eta`, running ONE WHIR folding/PoW
/// chain, and deduplicating Round-0 Merkle paths via `query_multi`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SharedMultiRootProof<F, E, O> {
    /// Initial `k_0`-round sumcheck polynomials for `f_comb = sum_r eta^r f^{(r)}`.
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-root opened base-field coset blocks at the unique sorted Round-0 query indices.
    pub base_blocks: Vec<Vec<Vec<F>>>,
    /// Per-root deduplicated Merkle multi-proofs at the unique sorted Round-0 query indices.
    pub base_multiproofs: Vec<MerkleMultiProof<O>>,
    /// Shared intermediate WHIR rounds `i = 1..M-1`.
    pub rounds: Vec<RoundProof<E, O>>,
    /// Shared final multilinear polynomial `f_M`.
    pub final_poly: Vec<E>,
    /// Shared final extension coset openings from `f_{M-1}` (empty when `M == 1`).
    pub final_ext_openings: Vec<ExtBlockOpening<E, O>>,
    /// Final-round PoW grinding nonce.
    pub pow_nonce: u64,
}

/// Prove `R` commitments sharing the SAME `weight_table` (`<f^{(r)}, weight_table> = claims[r]`)
/// in ONE batched WHIR proof with per-round PoW grinding and deduplicated Merkle multiproofs.
pub fn prove_shared_multi_root<F, E, H>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&State<F, H>],
    mut weight_table: Vec<E>,
    claims: &[E],
) -> Result<SharedMultiRootProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let num_roots = states.len();
    if num_roots == 0 || claims.len() != num_roots {
        return Err(Error("shared multi-root count mismatch"));
    }
    let expected_len = 1usize << params.num_vars;
    if weight_table.len() != expected_len {
        return Err(Error("shared multi-root weight table length mismatch"));
    }
    let context = params.context::<H>();
    let mut roots = Vec::with_capacity(num_roots);
    for st in states {
        if st.evals.len() != expected_len {
            return Err(Error("shared multi-root table length mismatch"));
        }
        if st.context != context {
            return Err(Error("shared multi-root state context mismatch"));
        }
        roots.push(st.tree.root);
    }

    transcript.append_message(
        b"WHIR shared multi-root instance v1",
        &(context, &roots, claims),
    );
    let eta: E = transcript.get_challenge(b"WHIR shared multi-root eta v1");
    let mut eta_pows = Vec::with_capacity(num_roots);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &c in claims {
        eta_pows.push(cur_eta);
        sigma += cur_eta * c;
        cur_eta *= eta;
    }

    let mut f_evals = vec![E::zero(); expected_len];
    for (r, st) in states.iter().enumerate() {
        let ep = eta_pows[r];
        for (dst, &v) in f_evals.iter_mut().zip(&st.evals) {
            *dst += ep * v;
        }
    }

    let k0 = params.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas) = prove_sumcheck_rounds(
        transcript,
        &mut f_evals,
        &mut weight_table,
        &mut sigma,
        k0,
        0,
    );

    let num_rounds = params.num_rounds();
    let mut base_blocks: Vec<Vec<Vec<F>>> = Vec::new();
    let mut base_multiproofs: Vec<MerkleMultiProof<H::Output>> = Vec::new();
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;

    for round in 1..num_rounds {
        let m_i = params.round_vars(round);
        let domain_len_i = params.domain_len(round);
        let omega_i = params.domain_generator(round);
        let k_i = params.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i: Vec<H::Output> = codeword_i
            .par_chunks_exact(block_size_i)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(&context, round, block_idx, block))
            .collect();
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let y_ood = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, y_ood));

        let round_pow_nonce = grind_pow::<H, E>(transcript, params.pow_bits);

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = params.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let mut folded_vals = Vec::with_capacity(t_prev);
        let mut ext_openings = Vec::new();

        if round == 1 {
            let mut unique_indices = query_indices.clone();
            unique_indices.sort_unstable();
            unique_indices.dedup();

            base_blocks = states
                .iter()
                .map(|st| {
                    unique_indices
                        .iter()
                        .map(|&block_idx| {
                            let start = block_idx * prev_block_size;
                            st.codeword[start..start + prev_block_size].to_vec()
                        })
                        .collect()
                })
                .collect();
            base_multiproofs = states
                .iter()
                .map(|st| st.tree.query_multi(&unique_indices))
                .collect();

            let unique_folded: Vec<E> = unique_indices
                .iter()
                .enumerate()
                .map(|(u_pos, &block_idx)| {
                    let mut combined = E::zero();
                    for r in 0..num_roots {
                        let folded = fold_block_base(
                            &base_blocks[r][u_pos],
                            block_idx,
                            prev_domain_bits,
                            prev_omega,
                            &prev_alphas,
                        );
                        combined += eta_pows[r] * folded;
                    }
                    combined
                })
                .collect();
            for &block_idx in &query_indices {
                let u_pos = unique_indices.binary_search(&block_idx).unwrap();
                folded_vals.push(unique_folded[u_pos]);
            }
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            ext_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = prev_cw[start..start + prev_block_size].to_vec();
                let folded = fold_block_ext(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                ext_openings.push(ExtBlockOpening {
                    values: block,
                    path: prev_t.query(block_idx),
                });
            }
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut weight_table, z_ood, m_i, gamma_pow);

        let mut base_pts_and_scales = Vec::with_capacity(t_prev);
        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            );
            base_pts_and_scales.push((z_j, gamma_pow));
        }
        add_many_pow_eq_tables_base::<F, E>(&mut weight_table, &base_pts_and_scales, m_i);

        let (sumcheck_i, alphas_i) = prove_sumcheck_rounds(
            transcript,
            &mut f_evals,
            &mut weight_table,
            &mut sigma,
            k_i,
            round,
        );

        rounds.push(RoundProof {
            root: root_i,
            ood_eval: y_ood,
            ext_openings,
            sumcheck: sumcheck_i,
            pow_nonce: round_pow_nonce,
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);
    let pow_nonce = grind_pow::<H, E>(transcript, params.pow_bits);

    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    let mut final_ext_openings = Vec::new();
    if num_rounds == 1 {
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        base_blocks = states
            .iter()
            .map(|st| {
                unique_indices
                    .iter()
                    .map(|&block_idx| {
                        let start = block_idx * last_block_size;
                        st.codeword[start..start + last_block_size].to_vec()
                    })
                    .collect()
            })
            .collect();
        base_multiproofs = states
            .iter()
            .map(|st| st.tree.query_multi(&unique_indices))
            .collect();
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        final_ext_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = prev_cw[start..start + last_block_size].to_vec();
            final_ext_openings.push(ExtBlockOpening {
                values: block,
                path: prev_t.query(block_idx),
            });
        }
    }

    Ok(SharedMultiRootProof {
        initial_sumcheck,
        base_blocks,
        base_multiproofs,
        rounds,
        final_poly,
        final_ext_openings,
        pow_nonce,
    })
}

/// Verify a shared-weight multi-root WHIR proof across `R` commitments.
pub fn verify_shared_multi_root<F, E, H, W>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    claims: &[E],
    proof: &SharedMultiRootProof<F, E, H::Output>,
    eval_w0_on_final_cube: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let num_roots = commitments.len();
    if num_roots == 0 || claims.len() != num_roots {
        return Err(Error("shared multi-root count mismatch"));
    }
    let context = params.context::<H>();
    let num_rounds = params.num_rounds();
    if proof.rounds.len() + 1 != num_rounds {
        return Err(Error("unexpected shared multi-root WHIR round count"));
    }
    let final_len = 1usize << params.final_vars;
    if proof.final_poly.len() != final_len {
        return Err(Error("unexpected shared multi-root final polynomial length"));
    }
    if proof.base_blocks.len() != num_roots || proof.base_multiproofs.len() != num_roots {
        return Err(Error("unexpected shared multi-root base opening table count"));
    }

    let roots: Vec<H::Output> = commitments.iter().map(|c| c.root).collect();
    transcript.append_message(
        b"WHIR shared multi-root instance v1",
        &(context, &roots, claims),
    );
    let eta: E = transcript.get_challenge(b"WHIR shared multi-root eta v1");
    let mut eta_pows = Vec::with_capacity(num_roots);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &c in claims {
        eta_pows.push(cur_eta);
        sigma += cur_eta * c;
        cur_eta *= eta;
    }

    let k0 = params.folding_factors[0];
    let mut all_alphas = Vec::with_capacity(params.num_vars - params.final_vars);
    let mut prev_alphas = verify_sumcheck_rounds(
        transcript,
        &proof.initial_sumcheck,
        &mut sigma,
        k0,
        0,
    )?;
    all_alphas.extend_from_slice(&prev_alphas);

    let mut prev_root = roots[0];
    let mut constraints: Vec<ShiftConstraint<E>> = Vec::with_capacity(num_rounds.saturating_sub(1));

    for (idx, rp) in proof.rounds.iter().enumerate() {
        let round = idx + 1;
        let m_i = params.round_vars(round);
        let k_i = params.folding_factors[round];

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));

        verify_pow::<H, E>(transcript, params.pow_bits, rp.pow_nonce)?;

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_folded_bits = prev_domain_bits - prev_k;
        let prev_num_blocks = 1usize << prev_folded_bits;
        let prev_block_size = 1usize << prev_k;
        let prev_omega = params.domain_generator(round - 1);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let mut folded_vals = Vec::with_capacity(t_prev);
        if round == 1 {
            if !rp.ext_openings.is_empty() {
                return Err(Error("unexpected extension openings in round 1"));
            }
            let mut unique_indices = query_indices.clone();
            unique_indices.sort_unstable();
            unique_indices.dedup();
            for r in 0..num_roots {
                if proof.base_blocks[r].len() != unique_indices.len() {
                    return Err(Error("unexpected shared multi-root base block count"));
                }
                let mut leaf_hashes = Vec::with_capacity(unique_indices.len());
                for (&block_idx, block) in unique_indices.iter().zip(&proof.base_blocks[r]) {
                    if block.len() != prev_block_size {
                        return Err(Error("unexpected shared multi-root base block size"));
                    }
                    leaf_hashes.push(hash_base_block::<F, H>(&context, 0, block_idx, block));
                }
                if !MerkleTree::<H>::check_multi(
                    &roots[r],
                    prev_folded_bits,
                    &unique_indices,
                    &leaf_hashes,
                    &proof.base_multiproofs[r],
                ) {
                    return Err(Error("invalid shared multi-root round-0 Merkle multiproof"));
                }
            }
            let unique_folded: Vec<E> = unique_indices
                .iter()
                .enumerate()
                .map(|(u_pos, &block_idx)| {
                    let mut combined = E::zero();
                    for r in 0..num_roots {
                        let folded = fold_block_base(
                            &proof.base_blocks[r][u_pos],
                            block_idx,
                            prev_domain_bits,
                            prev_omega,
                            &prev_alphas,
                        );
                        combined += eta_pows[r] * folded;
                    }
                    combined
                })
                .collect();
            for &block_idx in &query_indices {
                let u_pos = unique_indices.binary_search(&block_idx).unwrap();
                folded_vals.push(unique_folded[u_pos]);
            }
        } else {
            if rp.ext_openings.len() != t_prev {
                return Err(Error("unexpected extension opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&rp.ext_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected extension block size"));
                }
                let leaf = hash_ext_block::<E, H>(&context, round - 1, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != prev_folded_bits + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid intermediate Merkle opening"));
                }
                folded_vals.push(fold_block_ext(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        }

        let mut points = Vec::with_capacity(1 + t_prev);
        points.push(z_ood);
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * rp.ood_eval;

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            points.push(z_j);
        }

        constraints.push(ShiftConstraint {
            var_offset: params.num_vars - m_i,
            m_i,
            points,
            gamma: gamma_i,
        });

        let alphas_i = verify_sumcheck_rounds(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);
    verify_pow::<H, E>(transcript, params.pow_bits, proof.pow_nonce)?;

    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_folded_bits = last_domain_bits - last_k;
    let last_num_blocks = 1usize << last_folded_bits;
    let last_block_size = 1usize << last_k;
    let last_omega = params.domain_generator(last_round);
    let last_folded_omega = pow_u64(last_omega, 1u64 << last_k);
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    if num_rounds == 1 {
        if !proof.final_ext_openings.is_empty() {
            return Err(Error("unexpected final extension openings"));
        }
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        for r in 0..num_roots {
            if proof.base_blocks[r].len() != unique_indices.len() {
                return Err(Error("unexpected shared multi-root final base block count"));
            }
            let mut leaf_hashes = Vec::with_capacity(unique_indices.len());
            for (&block_idx, block) in unique_indices.iter().zip(&proof.base_blocks[r]) {
                if block.len() != last_block_size {
                    return Err(Error("unexpected shared multi-root final base block size"));
                }
                leaf_hashes.push(hash_base_block::<F, H>(&context, 0, block_idx, block));
            }
            if !MerkleTree::<H>::check_multi(
                &roots[r],
                last_folded_bits,
                &unique_indices,
                &leaf_hashes,
                &proof.base_multiproofs[r],
            ) {
                return Err(Error("invalid shared multi-root final Merkle multiproof"));
            }
        }
        for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
            let mut combined = E::zero();
            for r in 0..num_roots {
                let folded = fold_block_base(
                    &proof.base_blocks[r][u_pos],
                    block_idx,
                    last_domain_bits,
                    last_omega,
                    &prev_alphas,
                );
                combined += eta_pows[r] * folded;
            }
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if combined != expected {
                return Err(Error("shared multi-root final coset consistency check failed"));
            }
        }
    } else {
        if proof.final_ext_openings.len() != t_last {
            return Err(Error("unexpected final extension opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.final_ext_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final extension block size"));
            }
            let leaf = hash_ext_block::<E, H>(&context, last_round, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final extension Merkle opening"));
            }
            let folded = fold_block_ext(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if folded != expected {
                return Err(Error("shared multi-root final coset consistency check failed"));
            }
        }
    }

    let mut w_final = eval_w0_on_final_cube(&all_alphas)?;
    if w_final.len() != proof.final_poly.len() {
        return Err(Error("final weight cube length mismatch"));
    }
    let m_final = params.final_vars;
    for c in &constraints {
        let prefix_alphas = &all_alphas[c.var_offset..];
        let mut gamma_pow = c.gamma;
        for &z in &c.points {
            let prefix_len = c.m_i - m_final;
            debug_assert_eq!(prefix_alphas.len(), prefix_len);
            let mut z_pow = z;
            let mut prefix_factor = gamma_pow;
            for &a in prefix_alphas {
                prefix_factor *= eq_term(z_pow, a);
                z_pow *= z_pow;
            }
            add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
            gamma_pow *= c.gamma;
        }
    }

    let mut lhs = E::zero();
    for (&fv, &wv) in proof.final_poly.iter().zip(&w_final) {
        lhs += fv * wv;
    }
    if lhs != sigma {
        return Err(Error("shared multi-root final WHIR sumcheck check failed"));
    }
    Ok(())
}

/// Verify a multi-root batched WHIR proof given a callback `eval_weights_at_point(z_star)`
/// returning `[w^{(0)}(z*), ..., w^{(R-1)}(z*)]`.
pub fn verify_multi_root<F, E, H, W>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    claims: &[E],
    proof: &MultiRootProof<F, E, H::Output>,
    eval_weights_at_point: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let num_roots = commitments.len();
    if num_roots == 0 || claims.len() != num_roots || proof.evals_at_point.len() != num_roots {
        return Err(Error("multi-root count mismatch"));
    }
    let num_rounds = params.num_rounds();
    if proof.rounds.len() + 1 != num_rounds {
        return Err(Error("unexpected WHIR round count"));
    }
    if proof.final_poly.len() != (1usize << params.final_vars) {
        return Err(Error("unexpected final polynomial length"));
    }
    if proof.joint_sumcheck.len() != params.num_vars {
        return Err(Error("unexpected joint sumcheck round count"));
    }

    let context = params.context::<H>();
    let roots: Vec<H::Output> = commitments.iter().map(|c| c.root).collect();
    transcript.append_message(b"WHIR multi-root instance v1", &(context, &roots, claims));

    // Stage A: Verify joint m_0-round sumcheck.
    let gamma: E = transcript.get_challenge(b"WHIR multi-root gamma v1");
    let mut sigma_joint = E::zero();
    let mut gamma_pows = Vec::with_capacity(num_roots);
    let mut cur_gamma = E::one();
    for &c in claims {
        gamma_pows.push(cur_gamma);
        sigma_joint += cur_gamma * c;
        cur_gamma *= gamma;
    }

    let mut z_star = Vec::with_capacity(params.num_vars);
    for (step, poly) in proof.joint_sumcheck.iter().enumerate() {
        if poly.boolean_sum() != sigma_joint {
            return Err(Error("joint sumcheck round check failed"));
        }
        transcript.append_message(b"WHIR joint sumcheck poly v1", &(step as u64, poly));
        let alpha: E = transcript.get_challenge(b"WHIR joint sumcheck alpha v1");
        sigma_joint = poly.eval(alpha);
        z_star.push(alpha);
    }

    transcript.append_message(b"WHIR multi-root evals v1", &proof.evals_at_point);
    let weight_vals = eval_weights_at_point(&z_star)?;
    if weight_vals.len() != num_roots {
        return Err(Error("weight evaluation count mismatch"));
    }
    let mut expected_joint = E::zero();
    for r in 0..num_roots {
        expected_joint += gamma_pows[r] * proof.evals_at_point[r] * weight_vals[r];
    }
    if expected_joint != sigma_joint {
        return Err(Error("joint sumcheck terminal evaluation failed"));
    }

    // Stage B: Verify the single shared WHIR proof at z*.
    let eta: E = transcript.get_challenge(b"WHIR multi-root eta v1");
    let mut eta_pows = Vec::with_capacity(num_roots);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &v in &proof.evals_at_point {
        eta_pows.push(cur_eta);
        sigma += cur_eta * v;
        cur_eta *= eta;
    }

    let k0 = params.folding_factors[0];
    let mut prev_alphas =
        verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
    let mut all_alphas = prev_alphas.clone();

    let mut prev_root = roots[0];
    let mut constraints: Vec<ShiftConstraint<E>> = Vec::with_capacity(num_rounds.saturating_sub(1));

    for round in 1..num_rounds {
        let rp = &proof.rounds[round - 1];
        let m_i = params.round_vars(round);
        let k_i = params.folding_factors[round];

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let prev_block_size = 1usize << prev_k;
        let prev_omega = params.domain_generator(round - 1);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let mut folded_vals = Vec::with_capacity(t_prev);
        if round == 1 {
            if !rp.ext_openings.is_empty() || proof.multi_base_openings.len() != num_roots {
                return Err(Error("unexpected multi-root base opening count"));
            }
            for openings in &proof.multi_base_openings {
                if openings.len() != t_prev {
                    return Err(Error("unexpected per-root base opening count"));
                }
            }
            for (j, &block_idx) in query_indices.iter().enumerate() {
                let mut combined_folded = E::zero();
                for r in 0..num_roots {
                    let opening = &proof.multi_base_openings[r][j];
                    if opening.values.len() != prev_block_size {
                        return Err(Error("unexpected base block size"));
                    }
                    let leaf = hash_base_block::<F, H>(&context, 0, block_idx, &opening.values);
                    if opening.path.is_empty()
                        || opening.path[0] != leaf
                        || opening.path.len() != (prev_domain_bits - prev_k) + 1
                        || !MerkleTree::<H>::check(&roots[r], block_idx, &opening.path)
                    {
                        return Err(Error("invalid multi-root round-0 Merkle opening"));
                    }
                    let folded = fold_block_base(
                        &opening.values,
                        block_idx,
                        prev_domain_bits,
                        prev_omega,
                        &prev_alphas,
                    );
                    combined_folded += eta_pows[r] * folded;
                }
                folded_vals.push(combined_folded);
            }
        } else {
            if rp.ext_openings.len() != t_prev {
                return Err(Error("unexpected extension opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&rp.ext_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected extension block size"));
                }
                let leaf = hash_ext_block::<E, H>(&context, round - 1, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid intermediate Merkle opening"));
                }
                folded_vals.push(fold_block_ext(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        }

        let mut points = Vec::with_capacity(1 + t_prev);
        points.push(z_ood);
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * rp.ood_eval;

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            points.push(z_j);
        }

        constraints.push(ShiftConstraint {
            var_offset: params.num_vars - m_i,
            m_i,
            points,
            gamma: gamma_i,
        });

        let alphas_i = verify_sumcheck_rounds(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);

    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let last_omega = params.domain_generator(last_round);
    let last_folded_omega = pow_u64(last_omega, 1u64 << last_k);
    let last_folded_bits = last_domain_bits - last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    if num_rounds == 1 {
        if !proof.final_ext_openings.is_empty() || proof.multi_base_openings.len() != num_roots {
            return Err(Error("unexpected final multi-root base opening count"));
        }
        for openings in &proof.multi_base_openings {
            if openings.len() != t_last {
                return Err(Error("unexpected per-root final base opening count"));
            }
        }
        for (j, &block_idx) in final_indices.iter().enumerate() {
            let mut combined_folded = E::zero();
            for r in 0..num_roots {
                let opening = &proof.multi_base_openings[r][j];
                if opening.values.len() != last_block_size {
                    return Err(Error("unexpected final base block size"));
                }
                let leaf = hash_base_block::<F, H>(&context, 0, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != last_folded_bits + 1
                    || !MerkleTree::<H>::check(&roots[r], block_idx, &opening.path)
                {
                    return Err(Error("invalid final multi-root base Merkle opening"));
                }
                let folded = fold_block_base(
                    &opening.values,
                    block_idx,
                    last_domain_bits,
                    last_omega,
                    &prev_alphas,
                );
                combined_folded += eta_pows[r] * folded;
            }
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if combined_folded != expected {
                return Err(Error("final polynomial coset consistency check failed"));
            }
        }
    } else {
        if proof.final_ext_openings.len() != t_last {
            return Err(Error("unexpected final extension opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.final_ext_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final extension block size"));
            }
            let leaf = hash_ext_block::<E, H>(&context, last_round, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final extension Merkle opening"));
            }
            let folded = fold_block_ext(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if folded != expected {
                return Err(Error("final polynomial coset consistency check failed"));
            }
        }
    }

    // Final sumcheck constraint: eq(z*, (all_alphas, b)) + shift constraints.
    let m_final = params.final_vars;
    let prefix_len = params.num_vars - m_final;
    let mut eq_prefix = E::one();
    for (&z_coord, &a_coord) in z_star[..prefix_len].iter().zip(&all_alphas) {
        eq_prefix *= eq_term(z_coord, a_coord);
    }
    let mut w_final = build_eq_table(&z_star[prefix_len..]);
    for v in &mut w_final {
        *v *= eq_prefix;
    }

    for c in &constraints {
        let prefix_alphas = &all_alphas[c.var_offset..];
        let mut gamma_pow = c.gamma;
        for &z in &c.points {
            let mut z_pow = z;
            let mut prefix_factor = gamma_pow;
            for &a in prefix_alphas {
                prefix_factor *= eq_term(z_pow, a);
                z_pow *= z_pow;
            }
            add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
            gamma_pow *= c.gamma;
        }
    }

    let mut lhs = E::zero();
    for (&f_val, &w_val) in proof.final_poly.iter().zip(&w_final) {
        lhs += f_val * w_val;
    }
    if lhs != sigma {
        return Err(Error("final multi-root WHIR sumcheck evaluation failed"));
    }

    Ok(())
}

/// Build the full `2^m` table `[eq(point, b) for b in {0,1}^m]` (bit 0 = `point[0]`).
pub fn build_eq_table<E: Field>(point: &[E]) -> Vec<E> {
    let mut buf = vec![E::zero(); 1usize << point.len()];
    buf[0] = E::one();
    let mut size = 1usize;
    for &p in point.iter().rev() {
        let one_minus_p = E::one() - p;
        for i in (0..size).rev() {
            let v = buf[i];
            buf[2 * i] = v * one_minus_p;
            buf[2 * i + 1] = v * p;
        }
        size *= 2;
    }
    buf
}

/// Joint Merkle commitment state for `R` base-field polynomials committed together
/// in one shared Merkle tree (each leaf hashes all `R` coset blocks at `block_idx`).
pub struct BatchState<F, H: Hash + Send + Sync> {
    /// Per-polynomial Boolean hypercube evaluations (`R` vectors of length `2^{m_0}`).
    pub evals: Vec<Vec<F>>,
    /// Per-polynomial bit-reversed RS codewords over `L_0` (`R` vectors of length `N_0`).
    pub codewords: Vec<Vec<F>>,
    /// Single shared Merkle tree over `N_0 / 2^{k_0}` joint leaves.
    pub tree: MerkleTree<H>,
    /// Parameter digest bound at commit time.
    pub context: H::Output,
}

impl<F, H: Hash + Send + Sync> BatchState<F, H> {
    /// Public shared Merkle root commitment.
    pub fn commitment(&self) -> Commitment<H::Output> {
        Commitment {
            root: self.tree.root,
        }
    }
}

/// One authenticated joint base-field coset opening across `R` polynomials
/// sharing a single Merkle path.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JointBaseBlockOpening<F, O> {
    /// Coset block values for each of the `R` polynomials (`R` chunks of length `2^{k_0}`).
    pub blocks: Vec<Vec<F>>,
    /// Single shared Merkle authentication path.
    pub path: Vec<O>,
}

/// Jointly committed multi-polynomial WHIR proof: `R` polynomials share ONE
/// base Merkle tree and ONE WHIR folding chain.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JointBatchProof<F, E, O> {
    /// Joint `m_0`-round sumcheck polynomials reducing distinct weights to one point `z*`.
    pub joint_sumcheck: Vec<SumcheckPoly<E>>,
    /// Claimed evaluations `[f^{(0)}(z*), ..., f^{(R-1)}(z*)]` at `z*`.
    pub evals_at_point: Vec<E>,
    /// Initial `k_0`-round sumcheck for `sum_r eta^r f^{(r)}`.
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Shared-path base-field coset openings for round 0 (length `t_0`).
    pub joint_base_openings: Vec<JointBaseBlockOpening<F, O>>,
    /// Shared intermediate WHIR rounds `i = 1..M-1`.
    pub rounds: Vec<RoundProof<E, O>>,
    /// Shared final multilinear polynomial `f_M` (length `2^{m_M}`).
    pub final_poly: Vec<E>,
    /// Shared final extension coset openings from `f_{M-1}` (empty when `M == 1`).
    pub final_ext_openings: Vec<ExtBlockOpening<E, O>>,
}

fn hash_joint_base_block<F: Serialize, H: Hash>(
    context: &H::Output,
    block_idx: usize,
    blocks: &[Vec<F>],
) -> H::Output {
    hash_value::<H, _>(&(
        b"HasteBoots WHIR joint base block v1".as_slice(),
        context,
        block_idx as u64,
        blocks,
    ))
}

/// Commit `R` base-field multilinear polynomials together into a single joint Merkle tree.
pub fn commit_batch<F, E, H>(
    params: &Parameters<F, E>,
    evals_list: Vec<Vec<F>>,
) -> Result<(Commitment<H::Output>, BatchState<F, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    if evals_list.is_empty() {
        return Err(Error("empty batch commit"));
    }
    let expected_len = 1usize << params.num_vars;
    for evals in &evals_list {
        if evals.len() != expected_len {
            return Err(Error("batch evaluation length mismatch"));
        }
    }
    let context = params.context::<H>();
    let domain_len = params.domain_len(0);
    let codewords: Vec<Vec<F>> = evals_list
        .iter()
        .map(|evals| {
            let mut coeffs = evals.clone();
            evals_to_monomial_coeffs(&mut coeffs);
            fft_bit_reversed_ntt(&coeffs, domain_len, params.domain_root)
        })
        .collect();
    let k0 = params.folding_factors[0];
    let block_size = 1usize << k0;
    let num_blocks = domain_len / block_size;
    let leaves: Vec<H::Output> = (0..num_blocks)
        .into_par_iter()
        .map(|block_idx| {
            let start = block_idx * block_size;
            let blocks: Vec<Vec<F>> = codewords
                .iter()
                .map(|cw| cw[start..start + block_size].to_vec())
                .collect();
            hash_joint_base_block::<F, H>(&context, block_idx, &blocks)
        })
        .collect();
    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    let root = tree.root;
    Ok((
        Commitment { root },
        BatchState {
            evals: evals_list,
            codewords,
            tree,
            context,
        },
    ))
}

/// Prove `R` weighted linear constraints across a jointly committed `BatchState`
/// using one shared Merkle tree and one shared WHIR folding chain.
pub fn prove_joint_batch<F, E, H>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    state: &BatchState<F, H>,
    mut weight_tables: Vec<Vec<E>>,
    claims: &[E],
) -> Result<JointBatchProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let num_polys = state.evals.len();
    if num_polys == 0 || weight_tables.len() != num_polys || claims.len() != num_polys {
        return Err(Error("joint batch count mismatch"));
    }
    let expected_len = 1usize << params.num_vars;
    let context = params.context::<H>();
    if state.context != context {
        return Err(Error("joint batch context mismatch"));
    }
    for wt in &weight_tables {
        if wt.len() != expected_len {
            return Err(Error("joint batch weight length mismatch"));
        }
    }

    transcript.append_message(
        b"WHIR joint batch instance v1",
        &(context, state.tree.root, num_polys as u64, claims),
    );

    let gamma: E = transcript.get_challenge(b"WHIR joint batch gamma v1");
    let mut sigma_joint = E::zero();
    let mut gamma_pow = E::one();
    for (r, &c) in claims.iter().enumerate() {
        sigma_joint += gamma_pow * c;
        if gamma_pow != E::one() {
            for w in &mut weight_tables[r] {
                *w *= gamma_pow;
            }
        }
        gamma_pow *= gamma;
    }

    let mut f_tables: Vec<Vec<E>> = state
        .evals
        .iter()
        .map(|ev| ev.iter().copied().map(E::from_base).collect())
        .collect();
    let inv_two = E::one() / (E::one() + E::one());
    let mut joint_sumcheck = Vec::with_capacity(params.num_vars);
    let mut z_star = Vec::with_capacity(params.num_vars);

    for step in 0..params.num_vars {
        let half = f_tables[0].len() / 2;
        let mut h0 = E::zero();
        let mut h1 = E::zero();
        let mut h2 = E::zero();
        for (ft, wt) in f_tables.iter().zip(&weight_tables) {
            for i in 0..half {
                let f0 = ft[2 * i];
                let f1 = ft[2 * i + 1];
                let w0 = wt[2 * i];
                let w1 = wt[2 * i + 1];
                h0 += f0 * w0;
                h1 += f1 * w1;
                h2 += (f1 + f1 - f0) * (w1 + w1 - w0);
            }
        }
        let c0 = h0;
        let c2 = (h2 - h1 - h1 + h0) * inv_two;
        let c1 = h1 - c0 - c2;
        let poly = SumcheckPoly { c0, c1, c2 };
        debug_assert_eq!(poly.boolean_sum(), sigma_joint);
        transcript.append_message(b"WHIR joint sumcheck poly v1", &(step as u64, &poly));
        let alpha: E = transcript.get_challenge(b"WHIR joint sumcheck alpha v1");
        sigma_joint = poly.eval(alpha);
        for (ft, wt) in f_tables.iter_mut().zip(weight_tables.iter_mut()) {
            for i in 0..half {
                ft[i] = ft[2 * i] + alpha * (ft[2 * i + 1] - ft[2 * i]);
                wt[i] = wt[2 * i] + alpha * (wt[2 * i + 1] - wt[2 * i]);
            }
            ft.truncate(half);
            wt.truncate(half);
        }
        joint_sumcheck.push(poly);
        z_star.push(alpha);
    }

    let evals_at_point: Vec<E> = f_tables.iter().map(|ft| ft[0]).collect();
    transcript.append_message(b"WHIR joint batch evals v1", &evals_at_point);

    let eta: E = transcript.get_challenge(b"WHIR joint batch eta v1");
    let mut eta_pows = Vec::with_capacity(num_polys);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &v in &evals_at_point {
        eta_pows.push(cur_eta);
        sigma += cur_eta * v;
        cur_eta *= eta;
    }

    let mut f_evals = vec![E::zero(); expected_len];
    for (ev, &ep) in state.evals.iter().zip(&eta_pows) {
        for (dst, &src) in f_evals.iter_mut().zip(ev) {
            *dst += ep * E::from_base(src);
        }
    }
    let mut weight_table = build_eq_table(&z_star);

    let k0 = params.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas) =
        prove_sumcheck_rounds(transcript, &mut f_evals, &mut weight_table, &mut sigma, k0, 0);

    let num_rounds = params.num_rounds();
    let mut joint_base_openings = Vec::new();
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;

    for round in 1..num_rounds {
        let m_i = params.round_vars(round);
        let domain_len_i = params.domain_len(round);
        let omega_i = params.domain_generator(round);
        let k_i = params.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i: Vec<H::Output> = codeword_i
            .par_chunks_exact(block_size_i)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(&context, round, block_idx, block))
            .collect();
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let y_ood = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, y_ood));

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = params.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let mut folded_vals = Vec::with_capacity(t_prev);
        let mut ext_openings = Vec::new();

        if round == 1 {
            joint_base_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let mut blocks = Vec::with_capacity(num_polys);
                let mut combined_folded = E::zero();
                for (r, cw) in state.codewords.iter().enumerate() {
                    let block = cw[start..start + prev_block_size].to_vec();
                    let folded = fold_block_base(
                        &block,
                        block_idx,
                        prev_domain_bits,
                        prev_omega,
                        &prev_alphas,
                    );
                    combined_folded += eta_pows[r] * folded;
                    blocks.push(block);
                }
                folded_vals.push(combined_folded);
                joint_base_openings.push(JointBaseBlockOpening {
                    blocks,
                    path: state.tree.query(block_idx),
                });
            }
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            ext_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = prev_cw[start..start + prev_block_size].to_vec();
                let folded = fold_block_ext(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                ext_openings.push(ExtBlockOpening {
                    values: block,
                    path: prev_t.query(block_idx),
                });
            }
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut weight_table, z_ood, m_i, gamma_pow);

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            add_pow_eq_table(&mut weight_table, z_j, m_i, gamma_pow);
        }

        let (sumcheck_i, alphas_i) = prove_sumcheck_rounds(
            transcript,
            &mut f_evals,
            &mut weight_table,
            &mut sigma,
            k_i,
            round,
        );

        rounds.push(RoundProof {
            root: root_i,
            ood_eval: y_ood,
            ext_openings,
            sumcheck: sumcheck_i,
            pow_nonce: 0,
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);

    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    let mut final_ext_openings = Vec::new();
    if num_rounds == 1 {
        joint_base_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let blocks: Vec<Vec<F>> = state
                .codewords
                .iter()
                .map(|cw| cw[start..start + last_block_size].to_vec())
                .collect();
            joint_base_openings.push(JointBaseBlockOpening {
                blocks,
                path: state.tree.query(block_idx),
            });
        }
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        final_ext_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = prev_cw[start..start + last_block_size].to_vec();
            final_ext_openings.push(ExtBlockOpening {
                values: block,
                path: prev_t.query(block_idx),
            });
        }
    }

    Ok(JointBatchProof {
        joint_sumcheck,
        evals_at_point,
        initial_sumcheck,
        joint_base_openings,
        rounds,
        final_poly,
        final_ext_openings,
    })
}

/// Verify a `JointBatchProof` against a single joint Merkle commitment root.
pub fn verify_joint_batch<F, E, H, W>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    claims: &[E],
    proof: &JointBatchProof<F, E, H::Output>,
    eval_weights_at_point: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let num_polys = claims.len();
    if num_polys == 0 || proof.evals_at_point.len() != num_polys {
        return Err(Error("joint batch count mismatch"));
    }
    let num_rounds = params.num_rounds();
    if proof.rounds.len() + 1 != num_rounds {
        return Err(Error("unexpected WHIR round count"));
    }
    if proof.final_poly.len() != (1usize << params.final_vars) {
        return Err(Error("unexpected final polynomial length"));
    }
    if proof.joint_sumcheck.len() != params.num_vars {
        return Err(Error("unexpected joint sumcheck round count"));
    }

    let context = params.context::<H>();
    transcript.append_message(
        b"WHIR joint batch instance v1",
        &(context, commitment.root, num_polys as u64, claims),
    );

    let gamma: E = transcript.get_challenge(b"WHIR joint batch gamma v1");
    let mut sigma_joint = E::zero();
    let mut gamma_pows = Vec::with_capacity(num_polys);
    let mut cur_gamma = E::one();
    for &c in claims {
        gamma_pows.push(cur_gamma);
        sigma_joint += cur_gamma * c;
        cur_gamma *= gamma;
    }

    let mut z_star = Vec::with_capacity(params.num_vars);
    for (step, poly) in proof.joint_sumcheck.iter().enumerate() {
        if poly.boolean_sum() != sigma_joint {
            return Err(Error("joint sumcheck round check failed"));
        }
        transcript.append_message(b"WHIR joint sumcheck poly v1", &(step as u64, poly));
        let alpha: E = transcript.get_challenge(b"WHIR joint sumcheck alpha v1");
        sigma_joint = poly.eval(alpha);
        z_star.push(alpha);
    }

    transcript.append_message(b"WHIR joint batch evals v1", &proof.evals_at_point);
    let weight_vals = eval_weights_at_point(&z_star)?;
    if weight_vals.len() != num_polys {
        return Err(Error("weight evaluation count mismatch"));
    }
    let mut expected_joint = E::zero();
    for r in 0..num_polys {
        expected_joint += gamma_pows[r] * proof.evals_at_point[r] * weight_vals[r];
    }
    if expected_joint != sigma_joint {
        return Err(Error("joint sumcheck terminal evaluation failed"));
    }

    let eta: E = transcript.get_challenge(b"WHIR joint batch eta v1");
    let mut eta_pows = Vec::with_capacity(num_polys);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &v in &proof.evals_at_point {
        eta_pows.push(cur_eta);
        sigma += cur_eta * v;
        cur_eta *= eta;
    }

    let k0 = params.folding_factors[0];
    let mut prev_alphas =
        verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
    let mut all_alphas = prev_alphas.clone();

    let mut prev_root = commitment.root;
    let mut constraints: Vec<ShiftConstraint<E>> = Vec::with_capacity(num_rounds.saturating_sub(1));

    for round in 1..num_rounds {
        let rp = &proof.rounds[round - 1];
        let m_i = params.round_vars(round);
        let k_i = params.folding_factors[round];

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let prev_block_size = 1usize << prev_k;
        let prev_omega = params.domain_generator(round - 1);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let mut folded_vals = Vec::with_capacity(t_prev);
        if round == 1 {
            if !rp.ext_openings.is_empty() || proof.joint_base_openings.len() != t_prev {
                return Err(Error("unexpected joint base opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&proof.joint_base_openings) {
                if opening.blocks.len() != num_polys
                    || opening.blocks.iter().any(|b| b.len() != prev_block_size)
                {
                    return Err(Error("unexpected joint base block shape"));
                }
                let leaf = hash_joint_base_block::<F, H>(&context, block_idx, &opening.blocks);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid joint base Merkle opening"));
                }
                let mut combined_folded = E::zero();
                for (r, block) in opening.blocks.iter().enumerate() {
                    combined_folded += eta_pows[r]
                        * fold_block_base(
                            block,
                            block_idx,
                            prev_domain_bits,
                            prev_omega,
                            &prev_alphas,
                        );
                }
                folded_vals.push(combined_folded);
            }
        } else {
            if rp.ext_openings.len() != t_prev {
                return Err(Error("unexpected extension opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&rp.ext_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected extension block size"));
                }
                let leaf = hash_ext_block::<E, H>(&context, round - 1, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid intermediate Merkle opening"));
                }
                folded_vals.push(fold_block_ext(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        }

        let mut points = Vec::with_capacity(1 + t_prev);
        points.push(z_ood);
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * rp.ood_eval;

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            points.push(z_j);
        }

        constraints.push(ShiftConstraint {
            var_offset: params.num_vars - m_i,
            m_i,
            points,
            gamma: gamma_i,
        });

        let alphas_i = verify_sumcheck_rounds(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);

    let last_round = num_rounds - 1;
    let last_k = params.folding_factors[last_round];
    let last_domain_bits = params.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let last_omega = params.domain_generator(last_round);
    let last_folded_omega = pow_u64(last_omega, 1u64 << last_k);
    let last_folded_bits = last_domain_bits - last_k;
    let t_last = params.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    if num_rounds == 1 {
        if !proof.final_ext_openings.is_empty() || proof.joint_base_openings.len() != t_last {
            return Err(Error("unexpected final joint base opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.joint_base_openings) {
            if opening.blocks.len() != num_polys
                || opening.blocks.iter().any(|b| b.len() != last_block_size)
            {
                return Err(Error("unexpected final joint base block shape"));
            }
            let leaf = hash_joint_base_block::<F, H>(&context, block_idx, &opening.blocks);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final joint base Merkle opening"));
            }
            let mut combined_folded = E::zero();
            for (r, block) in opening.blocks.iter().enumerate() {
                combined_folded += eta_pows[r]
                    * fold_block_base(block, block_idx, last_domain_bits, last_omega, &prev_alphas);
            }
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if combined_folded != expected {
                return Err(Error("final polynomial coset consistency check failed"));
            }
        }
    } else {
        if proof.final_ext_openings.len() != t_last {
            return Err(Error("unexpected final extension opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.final_ext_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final extension block size"));
            }
            let leaf = hash_ext_block::<E, H>(&context, last_round, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final extension Merkle opening"));
            }
            let folded = fold_block_ext(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, params.final_vars);
            if folded != expected {
                return Err(Error("final polynomial coset consistency check failed"));
            }
        }
    }

    let m_final = params.final_vars;
    let prefix_len = params.num_vars - m_final;
    let mut eq_prefix = E::one();
    for (&z_coord, &a_coord) in z_star[..prefix_len].iter().zip(&all_alphas) {
        eq_prefix *= eq_term(z_coord, a_coord);
    }
    let mut w_final = build_eq_table(&z_star[prefix_len..]);
    for v in &mut w_final {
        *v *= eq_prefix;
    }

    for c in &constraints {
        let prefix_alphas = &all_alphas[c.var_offset..];
        let mut gamma_pow = c.gamma;
        for &z in &c.points {
            let mut z_pow = z;
            let mut prefix_factor = gamma_pow;
            for &a in prefix_alphas {
                prefix_factor *= eq_term(z_pow, a);
                z_pow *= z_pow;
            }
            add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
            gamma_pow *= c.gamma;
        }
    }

    let mut lhs = E::zero();
    for (&f_val, &w_val) in proof.final_poly.iter().zip(&w_final) {
        lhs += f_val * w_val;
    }
    if lhs != sigma {
        return Err(Error("final joint batch WHIR sumcheck evaluation failed"));
    }

    Ok(())
}

/// Count leading zero bits in a big-endian byte digest (for Fiat-Shamir PoW verification).
pub fn leading_zero_bits(bytes: &[u8]) -> usize {
    let mut zeros = 0usize;
    for &b in bytes {
        if b == 0 {
            zeros += 8;
        } else {
            zeros += b.leading_zeros() as usize;
            break;
        }
    }
    zeros
}

/// Pure predicate checking that `digest` has at least `pow_bits` leading zero bits.
pub fn check_pow_digest(digest: &[u8], pow_bits: usize) -> bool {
    leading_zero_bits(digest) >= pow_bits
}

fn grind_pow_chunk<H: Hash>(seed: &[u8; 32], start_nonce: u64, batches_of_8: usize, pow_bits: usize) -> Option<u64> {
    let mut bufs = [[0u8; 40]; 8];
    for buf in &mut bufs {
        buf[..32].copy_from_slice(seed);
    }
    for b in 0..batches_of_8 {
        let base = start_nonce.wrapping_add((b * 8) as u64);
        for lane in 0..8 {
            bufs[lane][32..40].copy_from_slice(&base.wrapping_add(lane as u64).to_le_bytes());
        }
        let slices: [&[u8]; 8] = [
            &bufs[0], &bufs[1], &bufs[2], &bufs[3], &bufs[4], &bufs[5], &bufs[6], &bufs[7],
        ];
        let digests = H::hash_8x(slices);
        for lane in 0..8 {
            if check_pow_digest(digests[lane].as_ref(), pow_bits) {
                return Some(base.wrapping_add(lane as u64));
            }
        }
    }
    None
}

fn grind_pow<H: Hash + Send + Sync, E: Field>(transcript: &mut Transcript<E>, pow_bits: usize) -> u64 {
    if pow_bits == 0 {
        return 0;
    }
    let mut seed = [0u8; 32];
    transcript.get_challenge_bytes(b"WHIR PoW seed v1", &mut seed);
    let nonce = if pow_bits <= 13 {
        let mut base = 0u64;
        loop {
            if let Some(hit) = grind_pow_chunk::<H>(&seed, base, 64, pow_bits) {
                break hit;
            }
            base = base.wrapping_add(512);
        }
    } else {
        use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
        let found = AtomicBool::new(false);
        let winning = AtomicU64::new(0);
        let chunk_size = 4096u64;
        let num_threads = rayon::current_num_threads().max(1) as u64;
        let mut wave_base = 0u64;
        loop {
            (0..num_threads * 4).into_par_iter().for_each(|t| {
                if found.load(Ordering::Relaxed) {
                    return;
                }
                let start = wave_base.wrapping_add(t * chunk_size);
                if let Some(hit) = grind_pow_chunk::<H>(&seed, start, (chunk_size / 8) as usize, pow_bits) {
                    if !found.swap(true, Ordering::AcqRel) {
                        winning.store(hit, Ordering::Release);
                    }
                }
            });
            if found.load(Ordering::Acquire) {
                break winning.load(Ordering::Acquire);
            }
            wave_base = wave_base.wrapping_add(num_threads * 4 * chunk_size);
        }
    };
    transcript.append_message(b"WHIR PoW nonce v1", &nonce);
    nonce
}

fn verify_pow<H: Hash, E: Field>(
    transcript: &mut Transcript<E>,
    pow_bits: usize,
    nonce: u64,
) -> Result<(), Error> {
    if pow_bits == 0 {
        return Ok(());
    }
    let mut seed = [0u8; 32];
    transcript.get_challenge_bytes(b"WHIR PoW seed v1", &mut seed);
    let mut hasher = H::new();
    hasher.update_hash_value(&seed);
    hasher.update_hash_value(&nonce.to_le_bytes());
    let digest = hasher.output_reset();
    if !check_pow_digest(digest.as_ref(), pow_bits) {
        return Err(Error("invalid WHIR PoW grinding nonce"));
    }
    transcript.append_message(b"WHIR PoW nonce v1", &nonce);
    Ok(())
}

/// Fragmented WHIR parameters (`refs/2025-1354.pdf` Shred-to-Shine + WHIR):
/// splits a `2^{total_vars}` polynomial into `2^{total_vars - fragment_vars}`
/// cache-friendly fragments committed in a single joint Merkle tree.
#[derive(Clone, Debug, Serialize)]
pub struct FragmentedParams<F, E> {
    /// Logical multilinear variables `m_0`.
    pub total_vars: usize,
    /// Per-fragment multilinear variables `m_frag <= total_vars`.
    pub fragment_vars: usize,
    /// Number of fragments `R = 2^{total_vars - fragment_vars}`.
    pub num_fragments: usize,
    /// Underlying WHIR parameters for each `2^{fragment_vars}` fragment.
    pub inner: Parameters<F, E>,
}

impl<F, E> FragmentedParams<F, E>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
{
    /// Construct fragmented WHIR parameters with per-fragment cap `fragment_vars`.
    pub fn new(
        total_vars: usize,
        fragment_vars: usize,
        blowup: usize,
        initial_queries: usize,
    ) -> Result<Self, Error> {
        if fragment_vars == 0 || fragment_vars > total_vars {
            return Err(Error("invalid fragmented WHIR geometry"));
        }
        let num_fragments = 1usize << (total_vars - fragment_vars);
        let inner = Parameters::<F, E>::new(fragment_vars, blowup, initial_queries)?;
        Ok(Self {
            total_vars,
            fragment_vars,
            num_fragments,
            inner,
        })
    }
}

/// Proof for a fragmented WHIR opening: per-fragment partial claims plus one
/// shared `JointBatchProof` across all fragments.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FragmentedProof<F, E, O> {
    /// Partial claims `[<f_frag_r, w_frag_r>]` summing to the total claim.
    pub fragment_claims: Vec<E>,
    /// Single joint-tree batched WHIR proof authenticating all fragments.
    pub batch_proof: JointBatchProof<F, E, O>,
}

/// Commit a `2^{total_vars}` polynomial as `num_fragments` cache-friendly fragments
/// in a single joint Merkle tree.
pub fn commit_fragmented<F, E, H>(
    params: &FragmentedParams<F, E>,
    evals: &[F],
) -> Result<(Commitment<H::Output>, BatchState<F, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let expected_len = 1usize << params.total_vars;
    if evals.len() != expected_len {
        return Err(Error("fragmented evaluation length mismatch"));
    }
    let frag_len = 1usize << params.fragment_vars;
    let fragments: Vec<Vec<F>> = evals.chunks_exact(frag_len).map(|c| c.to_vec()).collect();
    commit_batch::<F, E, H>(&params.inner, fragments)
}

/// Prove `<f, weight_table> = claim` for a fragmented WHIR commitment using
/// one joint-tree batched WHIR proof.
pub fn prove_fragmented<F, E, H>(
    params: &FragmentedParams<F, E>,
    transcript: &mut Transcript<E>,
    state: &BatchState<F, H>,
    weight_table: &[E],
    claim: E,
) -> Result<FragmentedProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let expected_len = 1usize << params.total_vars;
    if weight_table.len() != expected_len || state.evals.len() != params.num_fragments {
        return Err(Error("fragmented prover input mismatch"));
    }
    let frag_len = 1usize << params.fragment_vars;
    let w_frags: Vec<Vec<E>> = weight_table
        .chunks_exact(frag_len)
        .map(|c| c.to_vec())
        .collect();
    let fragment_claims: Vec<E> = state
        .evals
        .iter()
        .zip(&w_frags)
        .map(|(f_frag, w_frag)| {
            f_frag
                .iter()
                .zip(w_frag)
                .fold(E::zero(), |acc, (&f, &w)| acc + E::from_base(f) * w)
        })
        .collect();
    let sum_claims = fragment_claims
        .iter()
        .copied()
        .fold(E::zero(), |a, b| a + b);
    if sum_claims != claim {
        return Err(Error("fragmented claims do not sum to target claim"));
    }
    transcript.append_message(b"WHIR fragmented claims v1", &(&fragment_claims, claim));
    let batch_proof = prove_joint_batch::<F, E, H>(
        &params.inner,
        transcript,
        state,
        w_frags,
        &fragment_claims,
    )?;
    Ok(FragmentedProof {
        fragment_claims,
        batch_proof,
    })
}

/// Verify a `FragmentedProof` given a callback `eval_frag_weights(z_star)` returning
/// `[w_frag_0(z*), ..., w_frag_{R-1}(z*)]`.
pub fn verify_fragmented<F, E, H, W>(
    params: &FragmentedParams<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    claim: E,
    proof: &FragmentedProof<F, E, H::Output>,
    eval_frag_weights: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    if proof.fragment_claims.len() != params.num_fragments {
        return Err(Error("unexpected fragment claim count"));
    }
    let sum_claims = proof
        .fragment_claims
        .iter()
        .copied()
        .fold(E::zero(), |a, b| a + b);
    if sum_claims != claim {
        return Err(Error("fragmented claims sum check failed"));
    }
    transcript.append_message(b"WHIR fragmented claims v1", &(&proof.fragment_claims, claim));
    verify_joint_batch::<F, E, H, W>(
        &params.inner,
        transcript,
        commitment,
        &proof.fragment_claims,
        &proof.batch_proof,
        eval_frag_weights,
    )
}

/// Zero-knowledge masked WHIR prover state: commits a witness polynomial `f`
/// padded with a uniform random half (variable `X_{m_0}` = 1) to hide evaluations
/// under coset queries, paired with a fresh blinding polynomial during opening.
pub struct ZkState<F, H: Hash + Send + Sync> {
    /// Underlying `(m_0 + 1)`-variable WHIR state (`[f_evals || random_mask]`).
    pub inner: State<F, H>,
}

impl<F, H: Hash + Send + Sync> ZkState<F, H> {
    /// Public hiding Merkle commitment root.
    pub fn commitment(&self) -> Commitment<H::Output> {
        self.inner.commitment()
    }
}

/// Zero-knowledge WHIR opening proof: commits a fresh blinding polynomial `g`,
/// reveals `<g, w>` masked, and proves `<f + rho * g, w>` via WHIR.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkProof<F, E, O> {
    /// Merkle root of the fresh blinding polynomial `g`.
    pub mask_root: O,
    /// Blinding evaluation `sigma_g = <g, (w, 0)>`.
    pub mask_claim: E,
    /// Single WHIR proof on the masked linear combination `f_zk + rho * g_zk`.
    pub whir_proof: MultiRootProof<F, E, O>,
}

/// Commit a `2^{m_0}` witness polynomial with uniform random base-field padding
/// into a `(m_0 + 1)`-variable WHIR commitment (`params_zk.num_vars == m_0 + 1`).
pub fn commit_zk<F, E, H, R>(
    params_zk: &Parameters<F, E>,
    evals: &[F],
    rng: &mut R,
) -> Result<(Commitment<H::Output>, ZkState<F, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: rand::Rng + rand::CryptoRng,
{
    if params_zk.num_vars == 0 {
        return Err(Error("ZK WHIR requires at least 1 variable"));
    }
    let half = 1usize << (params_zk.num_vars - 1);
    if evals.len() != half {
        return Err(Error("ZK witness length mismatch"));
    }
    let mut padded = Vec::with_capacity(half * 2);
    padded.extend_from_slice(evals);
    for _ in 0..half {
        let r: u64 = rng.random();
        padded.push(F::from(r as usize));
    }
    let (comm, inner) = commit::<F, E, H>(params_zk, padded)?;
    Ok((comm, ZkState { inner }))
}

/// Prove `<f, weight_table> = claim` with zero-knowledge sumcheck + oracle masking.
pub fn prove_zk<F, E, H, R>(
    params_zk: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    state: &ZkState<F, H>,
    weight_table: &[E],
    claim: E,
    rng: &mut R,
) -> Result<ZkProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: rand::Rng + rand::CryptoRng,
{
    let full_len = 1usize << params_zk.num_vars;
    let half = full_len / 2;
    if weight_table.len() != half {
        return Err(Error("ZK weight length mismatch"));
    }
    let mut mask_evals = Vec::with_capacity(full_len);
    for _ in 0..full_len {
        let r: u64 = rng.random();
        mask_evals.push(F::from(r as usize));
    }
    let (mask_comm, mask_state) = commit::<F, E, H>(params_zk, mask_evals)?;

    let mut padded_w = vec![E::zero(); full_len];
    padded_w[..half].copy_from_slice(weight_table);

    let mask_claim: E = mask_state.evals[..half]
        .iter()
        .zip(weight_table)
        .fold(E::zero(), |acc, (&m, &w)| acc + E::from_base(m) * w);

    transcript.append_message(b"WHIR ZK mask v1", &(mask_comm.root, mask_claim));
    let whir_proof = prove_multi_root::<F, E, H>(
        params_zk,
        transcript,
        &[&state.inner, &mask_state],
        vec![padded_w.clone(), padded_w],
        &[claim, mask_claim],
    )?;
    Ok(ZkProof {
        mask_root: mask_comm.root,
        mask_claim,
        whir_proof,
    })
}

/// Verify a `ZkProof` given a callback `eval_w(z_prefix)` evaluating the original
/// `m_0`-variable weight polynomial at `z_star[0..m_0]`.
pub fn verify_zk<F, E, H, W>(
    params_zk: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    claim: E,
    proof: &ZkProof<F, E, H::Output>,
    eval_w: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<E, Error>,
{
    transcript.append_message(b"WHIR ZK mask v1", &(proof.mask_root, proof.mask_claim));
    let mask_comm = Commitment {
        root: proof.mask_root,
    };
    let m0 = params_zk.num_vars - 1;
    verify_multi_root::<F, E, H, _>(
        params_zk,
        transcript,
        &[commitment.clone(), mask_comm],
        &[claim, proof.mask_claim],
        &proof.whir_proof,
        |z_star| {
            // Padded weight is (1 - z_star[m0]) * w(z_star[0..m0]).
            let w_val = (E::one() - z_star[m0]) * eval_w(&z_star[..m0])?;
            Ok(vec![w_val, w_val])
        },
    )
}

/// Evaluate a base-field multilinear polynomial at `pow(z, m) = (z, z^2, ..., z^{2^{m-1}})`,
/// performing the first fold directly with `E * F` scalar multiplications.
pub fn eval_multilinear_at_pow_base<F, E>(evals: &[F], z: E, m: usize) -> E
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    debug_assert_eq!(evals.len(), 1usize << m);
    if m == 0 {
        return E::from_base(evals[0]);
    }
    let half = evals.len() / 2;
    let mut cur = Vec::with_capacity(half);
    for i in 0..half {
        let a = evals[2 * i];
        let diff = evals[2 * i + 1] - a;
        cur.push(z * diff + a);
    }
    let mut z_pow = z * z;
    for _ in 1..m {
        let h = cur.len() / 2;
        for i in 0..h {
            cur[i] = cur[2 * i] + z_pow * (cur[2 * i + 1] - cur[2 * i]);
        }
        cur.truncate(h);
        z_pow *= z_pow;
    }
    cur[0]
}

/// LiftWHIR parameters (`refs/2026-1561.pdf`, Section 3):
/// reshapes a `2^{total_vars}` base-field polynomial into `m = 2^{lift_vars}` interleaved
/// rows of `2^{row_vars}` elements, commits column-major in one SHA-512 Merkle tree with
/// DEEP out-of-domain bindings, and proves evaluations via an `m`-times smaller WHIR instance.
#[derive(Clone, Debug, Serialize)]
pub struct LiftParameters<F, E> {
    /// Total multilinear variables `mu = lift_vars + row_vars`.
    pub total_vars: usize,
    /// Log2 number of interleaved rows (`m = 2^{lift_vars}`).
    pub lift_vars: usize,
    /// Number of interleaved rows `m = 2^{lift_vars}`.
    pub num_rows: usize,
    /// Inner WHIR parameters for each `2^{row_vars}` row (`k_0 = 3`, `k_{i>=1} = 5`).
    pub inner: Parameters<F, E>,
    /// Number of uniform random high-degree RS blinding coefficients `X^{2^{row_vars}} * R_i(X)`
    /// per row (`refs/2026-391.pdf` Lemma 3.29 + `refs/2026-683.pdf` VEIL Sec. 1.2).
    /// `0` disables ZK blinding; nonzero keeps the exact same RS domain size with 0% doubling.
    pub zk_tail_len: usize,
}

impl<F, E> LiftParameters<F, E>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
{
    /// Construct LiftWHIR parameters with `2^{lift_vars}` interleaved rows and
    /// compact round-0 block size `k_0 = 3` (`8` elements/row -> `128` base elements/leaf at `m = 16`).
    pub fn new(
        total_vars: usize,
        lift_vars: usize,
        blowup: usize,
        initial_queries: usize,
    ) -> Result<Self, Error> {
        if lift_vars == 0 || lift_vars >= total_vars {
            return Err(Error("invalid LiftWHIR geometry"));
        }
        let row_vars = total_vars - lift_vars;
        let num_rows = 1usize << lift_vars;
        let inner = Parameters::<F, E>::with_first_folding(
            row_vars,
            blowup,
            initial_queries,
            3,
            DEFAULT_FOLDING_FACTOR,
            DEFAULT_FINAL_VARS,
        )?;
        Ok(Self {
            total_vars,
            lift_vars,
            num_rows,
            inner,
            zk_tail_len: 0,
        })
    }

    /// Enable VEIL/CFW26 zero-overhead `q`-query ZK-RS blinding (`X^{2^{row_vars}} * R_i(X)`
    /// with `deg(R_i) < zk_tail_len`) inside the existing RS codeword domain.
    pub fn with_zk_tail(mut self, zk_tail_len: usize) -> Result<Self, Error> {
        let row_len = 1usize << self.inner.num_vars;
        let domain_len = self.inner.domain_len(0);
        if row_len + zk_tail_len > domain_len {
            return Err(Error("LiftWHIR zk_tail_len exceeds RS domain"));
        }
        self.zk_tail_len = zk_tail_len;
        Ok(self)
    }

    /// Enable per-round Fiat-Shamir PoW grinding (`pow_bits` leading zero bits on SHA-512).
    pub fn with_pow_bits(mut self, pow_bits: usize) -> Result<Self, Error> {
        self.inner = self.inner.with_pow_bits(pow_bits)?;
        Ok(self)
    }

    /// Cryptographic digest binding all trusted LiftWHIR parameters and fields.
    pub fn context<H: Hash>(&self) -> H::Output {
        hash_value_fixed::<H, _>(&(
            b"HasteBoots LiftWHIR params v1",
            F::MODULUS_VALUE.to_string(),
            E::D,
            self,
        ))
    }
}

/// Prover-side retained state for a LiftWHIR-committed polynomial.
pub struct LiftState<F, E, H: Hash + Send + Sync> {
    /// Original Boolean hypercube evaluations (`m * 2^{row_vars}`).
    pub evals: Vec<F>,
    /// Per-row bit-reversed RS codewords (`m` vectors of length `N_row = 2^{row_vars} * blowup`).
    pub row_codewords: Vec<Vec<F>>,
    /// Single column-major Merkle tree over `N_row / 2^{k_0}` interleaved coset leaves
    /// (shared across all tables in a joint-tree group when `group_size > 1`).
    pub tree: Arc<MerkleTree<H>>,
    /// Index of this table inside its joint-tree group (`0` for standalone tables).
    pub group_index: u32,
    /// Number of tables sharing `tree` (`1` for standalone tables).
    pub group_size: u32,
    /// Out-of-domain DEEP point derived from `(context, tree.root)`.
    pub deep_alpha: E,
    /// Committed row evaluations `c_i = P_i(deep_alpha)` for `i in 0..m`.
    pub deep_evals: Vec<E>,
    /// Public bound commitment root binding `(context, tree.root, group slot, deep_evals)`.
    pub bound_root: H::Output,
    /// Parameter digest bound at commit time.
    pub context: H::Output,
    /// Per-row random blinding tail coefficients `R_i[0..zk_tail_len]` (empty when non-ZK).
    pub zk_tails: Vec<Vec<F>>,
}

impl<F, E, H: Hash + Send + Sync> LiftState<F, E, H> {
    /// Public bound commitment (single digest committing both `tree.root` and `deep_evals`).
    pub fn commitment(&self) -> Commitment<H::Output> {
        Commitment {
            root: self.bound_root,
        }
    }
}

/// One authenticated column-major coset opening across all `m` interleaved rows.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftColumnOpening<F, O> {
    /// Row-major flattened coset values (`m * 2^{k_0}` elements: row `i` at `i*B .. (i+1)*B`).
    pub flat_values: Vec<F>,
    /// Single shared Merkle authentication path against `tree_root`.
    pub path: Vec<O>,
}

/// Complete LiftWHIR proof (`refs/2026-1561.pdf`, Section 3.1).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftProof<F, E, O> {
    /// Outer column-major Merkle tree root (bound inside `Commitment.root`).
    pub tree_root: O,
    /// Committed DEEP evaluations `c_i = P_i(alpha)` for `i in 0..m` (bound inside `Commitment.root`).
    pub deep_evals: Vec<E>,
    /// Initial `k_0`-round sumcheck polynomials on the `m`-times smaller folded row `U_r`.
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Opened outer interleaved columns for round 0 (length `t_0`).
    pub column_openings: Vec<LiftColumnOpening<F, O>>,
    /// Intermediate WHIR rounds `i = 1..M-1` on `row_vars`.
    pub rounds: Vec<RoundProof<E, O>>,
    /// Final multilinear polynomial `f_M` (length `2^{m_M}`).
    pub final_poly: Vec<E>,
    /// Final extension coset openings from `f_{M-1}` (empty when `M == 1`).
    pub final_ext_openings: Vec<ExtBlockOpening<E, O>>,
    /// Optional PoW grinding nonce (0 when `pow_bits == 0`).
    pub pow_nonce: u64,
}

/// Check at runtime whether `bincode` fixed-int encoding of `&[F]` is bit-for-bit
/// identical to `[len_u64_le, raw_bytes_of_slice]`. True for `Goldilocks(u64)`.
fn can_raw_copy_fixed_bincode<F: Field + Serialize>() -> bool {
    let cfg = bincode::config::standard().with_fixed_int_encoding();
    let sample = [F::one(), -F::one()];
    let Ok(encoded) = bincode::serde::encode_to_vec(sample.as_slice(), cfg) else {
        return false;
    };
    let elem_bytes = std::mem::size_of::<F>();
    if encoded.len() != 8 + 2 * elem_bytes || &encoded[..8] != &2u64.to_le_bytes() {
        return false;
    }
    let raw = unsafe { std::slice::from_raw_parts(sample.as_ptr() as *const u8, 2 * elem_bytes) };
    &encoded[8..] == raw
}

/// Hash all `num_blocks` column-major LiftWHIR coset leaves in parallel using 8-way
/// AVX-512 SHA-512 and zero-copy direct byte serialization when `F`'s in-memory layout
/// matches fixed-int bincode (eliminating intermediate `flat` copies and per-element serde).
fn hash_lift_column_leaves_8x<F: NTTField + Serialize, H: Hash + Send + Sync>(
    context: &H::Output,
    codewords: &[Vec<F>],
    block_size: usize,
    num_blocks: usize,
) -> Vec<H::Output> {
    let total_rows = codewords.len();
    let flat_elems = total_rows * block_size;
    if num_blocks >= 8 && num_blocks % 8 == 0 {
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        if can_raw_copy_fixed_bincode::<F>() {
            let elem_bytes = std::mem::size_of::<F>();
            let block_bytes = block_size * elem_bytes;
            let header_template = bincode::serde::encode_to_vec(
                &(b"LWH1", context, 0u64, flat_elems as u64),
                cfg,
            )
            .expect("LiftWHIR leaf header serialization");
            let header_len = header_template.len();
            let block_idx_off = header_len - 16;
            let total_bytes = header_len + flat_elems * elem_bytes;
            let mut out = vec![H::Output::default(); num_blocks];
            out.par_chunks_exact_mut(8)
                .enumerate()
                .for_each_init(
                    || {
                        std::array::from_fn::<Vec<u8>, 8, _>(|_| {
                            let mut v = vec![0u8; total_bytes];
                            v[..header_len].copy_from_slice(&header_template);
                            v
                        })
                    },
                    |bufs, (group_idx, dst)| {
                        for lane in 0..8 {
                            let block_idx = group_idx * 8 + lane;
                            let start = block_idx * block_size;
                            let buf = &mut bufs[lane];
                            buf[block_idx_off..block_idx_off + 8]
                                .copy_from_slice(&(block_idx as u64).to_le_bytes());
                            let mut pos = header_len;
                            for cw in codewords {
                                let src = unsafe {
                                    std::slice::from_raw_parts(
                                        cw.as_ptr().add(start) as *const u8,
                                        block_bytes,
                                    )
                                };
                                buf[pos..pos + block_bytes].copy_from_slice(src);
                                pos += block_bytes;
                            }
                        }
                        let refs: [&[u8]; 8] =
                            std::array::from_fn(|lane| &bufs[lane][..total_bytes]);
                        let digests = H::hash_8x(refs);
                        dst.copy_from_slice(&digests);
                    },
                );
            return out;
        }
        let est_bytes = 128 + flat_elems * 16;
        let mut out = vec![H::Output::default(); num_blocks];
        out.par_chunks_exact_mut(8)
            .enumerate()
            .for_each_init(
                || {
                    (
                        Vec::<F>::with_capacity(flat_elems),
                        std::array::from_fn::<Vec<u8>, 8, _>(|_| vec![0u8; est_bytes]),
                    )
                },
                |(flat, bufs), (group_idx, dst)| {
                    let mut used_lens = [0usize; 8];
                    for lane in 0..8 {
                        let block_idx = group_idx * 8 + lane;
                        let start = block_idx * block_size;
                        flat.clear();
                        for cw in codewords {
                            flat.extend_from_slice(&cw[start..start + block_size]);
                        }
                        let payload = (b"LWH1", context, block_idx as u64, flat.as_slice());
                        match bincode::serde::encode_into_slice(&payload, &mut bufs[lane], cfg) {
                            Ok(n) => used_lens[lane] = n,
                            Err(_) => {
                                bufs[lane] = bincode::serde::encode_to_vec(&payload, cfg)
                                    .expect("LiftWHIR leaf serialization");
                                used_lens[lane] = bufs[lane].len();
                            }
                        }
                    }
                    let common_len = used_lens[0];
                    if used_lens.iter().all(|&l| l == common_len) {
                        let refs: [&[u8]; 8] =
                            std::array::from_fn(|lane| &bufs[lane][..common_len]);
                        let digests = H::hash_8x(refs);
                        dst.copy_from_slice(&digests);
                    } else {
                        for lane in 0..8 {
                            let mut h = H::new();
                            h.update_hash_value(&bufs[lane][..used_lens[lane]]);
                            dst[lane] = h.output_reset();
                        }
                    }
                },
            );
        out
    } else {
        (0..num_blocks)
            .into_par_iter()
            .map_init(
                || Vec::with_capacity(flat_elems),
                |flat, block_idx| {
                    let start = block_idx * block_size;
                    flat.clear();
                    for cw in codewords {
                        flat.extend_from_slice(&cw[start..start + block_size]);
                    }
                    hash_lift_column_leaf::<F, H>(context, block_idx, flat)
                },
            )
            .collect()
    }
}

fn hash_lift_column_leaf<F: Serialize, H: Hash>(
    context: &H::Output,
    block_idx: usize,
    flat_values: &[F],
) -> H::Output {
    hash_value_fixed::<H, _>(&(b"LWH1", context, block_idx as u64, flat_values))
}

#[inline]
fn pow_ext<F: Field, E: AbstractExtensionField<F>>(mut base: E, mut exp: usize) -> E {
    let mut acc = E::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc *= base;
        }
        base *= base;
        exp >>= 1;
    }
    acc
}

#[inline]
fn eval_poly_base_at_ext<F: Field, E: AbstractExtensionField<F>>(coeffs: &[F], x: E) -> E {
    let mut acc = E::zero();
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

#[inline]
fn eval_poly_ext_at_ext<F: Field, E: AbstractExtensionField<F>>(coeffs: &[E], x: E) -> E {
    let mut acc = E::zero();
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

#[inline]
fn eval_poly_ext_at_base<F: Field, E: AbstractExtensionField<F>>(coeffs: &[E], x: F) -> E {
    let mut acc = E::zero();
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

fn derive_lift_deep_alpha<F, E, H>(context: &H::Output, tree_root: &H::Output) -> E
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash,
{
    let mut t = Transcript::<E>::new_direct_extension::<F>();
    t.append_message(b"HasteBoots LiftWHIR DEEP alpha v1", &(context, tree_root));
    t.get_challenge(b"LiftWHIR DEEP alpha")
}

fn compute_lift_bound_root<E: Serialize, H: Hash>(
    context: &H::Output,
    tree_root: &H::Output,
    deep_evals: &[E],
) -> H::Output {
    hash_value_fixed::<H, _>(&(
        b"HasteBoots LiftWHIR bound root v1".as_slice(),
        context,
        tree_root,
        deep_evals,
    ))
}

fn compute_lift_bound_root_for<E: Serialize, H: Hash>(
    context: &H::Output,
    tree_root: &H::Output,
    group_index: u32,
    group_size: u32,
    deep_evals: &[E],
) -> H::Output {
    if group_size == 1 && group_index == 0 {
        compute_lift_bound_root::<E, H>(context, tree_root, deep_evals)
    } else {
        hash_value_fixed::<H, _>(&(
            b"HasteBoots LiftWHIR group bound root v1".as_slice(),
            context,
            tree_root,
            group_index,
            group_size,
            deep_evals,
        ))
    }
}

/// Commit a `2^{total_vars}` base-field polynomial using LiftWHIR (`refs/2026-1561.pdf`).
pub fn lift_commit<F, E, H>(
    params: &LiftParameters<F, E>,
    evals: Vec<F>,
) -> Result<(Commitment<H::Output>, LiftState<F, E, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    lift_commit_with_rng::<F, E, H, rand::rngs::StdRng>(params, evals, None)
}

/// Commit a `2^{total_vars}` base-field polynomial using LiftWHIR with optional VEIL/CFW26
/// `q`-query ZK-RS blinding (`params.zk_tail_len > 0`).
pub fn lift_commit_with_rng<F, E, H, R>(
    params: &LiftParameters<F, E>,
    evals: Vec<F>,
    rng: Option<&mut R>,
) -> Result<(Commitment<H::Output>, LiftState<F, E, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    let expected_len = 1usize << params.total_vars;
    if evals.len() != expected_len {
        return Err(Error("LiftWHIR evaluation length mismatch"));
    }
    let context = params.context::<H>();
    let row_len = 1usize << params.inner.num_vars;
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;
    let q = params.zk_tail_len;
    let base_seed: Option<[u8; 32]> = if q > 0 {
        let rng = rng.ok_or(Error("LiftWHIR zk_tail_len > 0 requires cryptographic RNG"))?;
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        Some(s)
    } else {
        None
    };

    // Encode all `m = num_rows` rows in parallel (serial inner Möbius + zero-skipping concrete-ntt).
    let encoded: Vec<(Vec<F>, Vec<F>)> = evals
        .par_chunks_exact(row_len)
        .enumerate()
        .map(|(row_idx, row)| {
            let mut coeffs = Vec::with_capacity(row_len + q);
            coeffs.extend_from_slice(row);
            evals_to_monomial_coeffs_serial(&mut coeffs);
            let mut tail = Vec::new();
            if let Some(seed) = base_seed {
                let mut row_seed = seed;
                let tag = (row_idx as u64).to_le_bytes();
                for i in 0..8 {
                    row_seed[i] ^= tag[i];
                }
                let mut row_rng = rand::rngs::StdRng::from_seed(row_seed);
                tail = Vec::with_capacity(q);
                for _ in 0..q {
                    let rv: u64 = row_rng.random();
                    let fv = F::from(rv as usize);
                    tail.push(fv);
                    coeffs.push(fv);
                }
            }
            let cw = fft_bit_reversed_ntt_serial_from_coeffs(&coeffs, row_domain_len, row_root);
            (cw, tail)
        })
        .collect();
    let (row_codewords, zk_tails): (Vec<Vec<F>>, Vec<Vec<F>>) = if q > 0 {
        encoded.into_iter().unzip()
    } else {
        (encoded.into_iter().map(|(cw, _)| cw).collect(), Vec::new())
    };

    let k0 = params.inner.folding_factors[0];
    let block_size = 1usize << k0;
    let num_blocks = row_domain_len / block_size;

    let leaves =
        hash_lift_column_leaves_8x::<F, H>(&context, &row_codewords, block_size, num_blocks);

    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);

    let deep_alpha = derive_lift_deep_alpha::<F, E, H>(&context, &tree.root);
    let alpha_row_pow = if q > 0 {
        pow_ext::<F, E>(deep_alpha, row_len)
    } else {
        E::zero()
    };
    let deep_evals: Vec<E> = evals
        .par_chunks_exact(row_len)
        .enumerate()
        .map(|(r, row)| {
            let mut v = eval_multilinear_at_pow_base::<F, E>(row, deep_alpha, params.inner.num_vars);
            if q > 0 {
                v += alpha_row_pow * eval_poly_base_at_ext::<F, E>(&zk_tails[r], deep_alpha);
            }
            v
        })
        .collect();
    let bound_root = compute_lift_bound_root::<E, H>(&context, &tree.root, &deep_evals);

    Ok((
        Commitment { root: bound_root },
        LiftState {
            evals,
            row_codewords,
            tree: Arc::new(tree),
            group_index: 0,
            group_size: 1,
            deep_alpha,
            deep_evals,
            bound_root,
            context,
            zk_tails,
        },
    ))
}

/// Commit `G` polynomials of identical `LiftParameters` into ONE joint SHA-512 Merkle tree
/// (`G * m` interleaved base-field rows per coset column leaf, hashed via 8-way AVX-512 SHA-512).
/// Returns one individually-bound `(Commitment, LiftState)` per table sharing the joint `Arc<MerkleTree>`.
pub fn lift_commit_group<F, E, H>(
    params: &LiftParameters<F, E>,
    evals_list: Vec<Vec<F>>,
) -> Result<(Vec<Commitment<H::Output>>, Vec<LiftState<F, E, H>>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    lift_commit_group_with_rng::<F, E, H, rand::rngs::StdRng>(params, evals_list, None)
}

/// Commit `G` polynomials into ONE joint LiftWHIR SHA-512 Merkle tree with optional VEIL/CFW26
/// `q`-query ZK-RS blinding (`params.zk_tail_len > 0`).
pub fn lift_commit_group_with_rng<F, E, H, R>(
    params: &LiftParameters<F, E>,
    evals_list: Vec<Vec<F>>,
    rng: Option<&mut R>,
) -> Result<(Vec<Commitment<H::Output>>, Vec<LiftState<F, E, H>>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    let group_size = evals_list.len();
    if group_size == 0 {
        return Err(Error("empty LiftWHIR group commit"));
    }
    if group_size == 1 {
        let evals = evals_list.into_iter().next().unwrap();
        let (c, s) = lift_commit_with_rng::<F, E, H, R>(params, evals, rng)?;
        return Ok((vec![c], vec![s]));
    }
    let expected_len = 1usize << params.total_vars;
    for evals in &evals_list {
        if evals.len() != expected_len {
            return Err(Error("LiftWHIR group evaluation length mismatch"));
        }
    }
    let context = params.context::<H>();
    let row_len = 1usize << params.inner.num_vars;
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;
    let num_rows = params.num_rows;
    let total_rows = group_size * num_rows;
    let q = params.zk_tail_len;
    let base_seed: Option<[u8; 32]> = if q > 0 {
        let rng = rng.ok_or(Error("LiftWHIR group zk_tail_len > 0 requires cryptographic RNG"))?;
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        Some(s)
    } else {
        None
    };

    // Encode all `G * m` rows in parallel (serial inner Möbius + zero-skipping concrete-ntt).
    let encoded: Vec<(Vec<F>, Vec<F>)> = (0..total_rows)
        .into_par_iter()
        .map(|idx| {
            let g = idx / num_rows;
            let r = idx % num_rows;
            let mut coeffs = Vec::with_capacity(row_len + q);
            coeffs.extend_from_slice(&evals_list[g][r * row_len..(r + 1) * row_len]);
            evals_to_monomial_coeffs_serial(&mut coeffs);
            let mut tail = Vec::new();
            if let Some(seed) = base_seed {
                let mut row_seed = seed;
                let tag = (idx as u64).to_le_bytes();
                for i in 0..8 {
                    row_seed[i] ^= tag[i];
                }
                let mut row_rng = rand::rngs::StdRng::from_seed(row_seed);
                tail = Vec::with_capacity(q);
                for _ in 0..q {
                    let rv: u64 = row_rng.random();
                    let fv = F::from(rv as usize);
                    tail.push(fv);
                    coeffs.push(fv);
                }
            }
            let cw = fft_bit_reversed_ntt_serial_from_coeffs(&coeffs, row_domain_len, row_root);
            (cw, tail)
        })
        .collect();
    let (flat_codewords, flat_tails): (Vec<Vec<F>>, Vec<Vec<F>>) = if q > 0 {
        encoded.into_iter().unzip()
    } else {
        (encoded.into_iter().map(|(cw, _)| cw).collect(), Vec::new())
    };

    let k0 = params.inner.folding_factors[0];
    let block_size = 1usize << k0;
    let num_blocks = row_domain_len / block_size;

    let leaves =
        hash_lift_column_leaves_8x::<F, H>(&context, &flat_codewords, block_size, num_blocks);

    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    let tree_root = tree.root;
    let shared_tree = Arc::new(tree);

    let deep_alpha = derive_lift_deep_alpha::<F, E, H>(&context, &tree_root);
    let alpha_row_pow = if q > 0 {
        pow_ext::<F, E>(deep_alpha, row_len)
    } else {
        E::zero()
    };
    let flat_deep: Vec<E> = (0..total_rows)
        .into_par_iter()
        .map(|idx| {
            let g = idx / num_rows;
            let r = idx % num_rows;
            let row = &evals_list[g][r * row_len..(r + 1) * row_len];
            let mut v = eval_multilinear_at_pow_base::<F, E>(row, deep_alpha, params.inner.num_vars);
            if q > 0 {
                v += alpha_row_pow * eval_poly_base_at_ext::<F, E>(&flat_tails[idx], deep_alpha);
            }
            v
        })
        .collect();

    let mut cw_iter = flat_codewords.into_iter();
    let mut tail_iter = flat_tails.into_iter();
    let mut comms = Vec::with_capacity(group_size);
    let mut states = Vec::with_capacity(group_size);
    for (g, evals) in evals_list.into_iter().enumerate() {
        let row_codewords: Vec<Vec<F>> = (0..num_rows).map(|_| cw_iter.next().unwrap()).collect();
        let zk_tails: Vec<Vec<F>> = if q > 0 {
            (0..num_rows).map(|_| tail_iter.next().unwrap()).collect()
        } else {
            Vec::new()
        };
        let deep_evals = flat_deep[g * num_rows..(g + 1) * num_rows].to_vec();
        let bound_root = compute_lift_bound_root_for::<E, H>(
            &context,
            &tree_root,
            g as u32,
            group_size as u32,
            &deep_evals,
        );
        comms.push(Commitment { root: bound_root });
        states.push(LiftState {
            evals,
            row_codewords,
            tree: Arc::clone(&shared_tree),
            group_index: g as u32,
            group_size: group_size as u32,
            deep_alpha,
            deep_evals,
            bound_root,
            context,
            zk_tails,
        });
    }
    Ok((comms, states))
}

/// Prove per-row weighted linear constraints `<U_i, row_weights> = row_eval_claims[i]`
/// for all `i in 0..m` via LiftWHIR (`refs/2026-1561.pdf`, Section 3.1).
pub fn lift_prove<F, E, H>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    state: &LiftState<F, E, H>,
    mut row_weights: Vec<E>,
    row_eval_claims: &[E],
) -> Result<LiftProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let row_len = 1usize << params.inner.num_vars;
    if row_weights.len() != row_len || row_eval_claims.len() != params.num_rows {
        return Err(Error("LiftWHIR prover input shape mismatch"));
    }
    let context = params.context::<H>();
    if state.context != context {
        return Err(Error("LiftWHIR state parameter context mismatch"));
    }
    if state.group_size != 1 || state.group_index != 0 {
        return Err(Error("joint-tree LiftWHIR state must be opened via multi-root"));
    }

    transcript.append_message(
        b"HasteBoots LiftWHIR instance v1",
        &(
            context,
            state.bound_root,
            state.tree.root,
            &state.deep_evals,
            row_eval_claims,
        ),
    );
    let row_challenges: Vec<E> = (0..params.num_rows)
        .map(|_| transcript.get_challenge(b"LiftWHIR row fold r"))
        .collect();
    let deep_gamma: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma");

    // Fold the `m` base-field rows into one `m`-times smaller extension polynomial `U_r`.
    let mut f_evals: Vec<E> = (0..row_len)
        .into_par_iter()
        .map(|j| {
            let mut acc = E::zero();
            for (i, &r_i) in row_challenges.iter().enumerate() {
                acc += r_i * state.evals[i * row_len + j];
            }
            acc
        })
        .collect();

    // Combine evaluation weight `row_weights` with DEEP constraint `deep_gamma * eq(pow(alpha), .)`.
    add_pow_eq_table(&mut row_weights, state.deep_alpha, params.inner.num_vars, deep_gamma);
    let mut y_eval = E::zero();
    let mut y_deep = E::zero();
    for i in 0..params.num_rows {
        y_eval += row_challenges[i] * row_eval_claims[i];
        y_deep += row_challenges[i] * state.deep_evals[i];
    }
    let mut sigma = y_eval + deep_gamma * y_deep;

    let inner = &params.inner;
    let inner_context = inner.context::<H>();
    let k0 = inner.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas) =
        prove_sumcheck_rounds(transcript, &mut f_evals, &mut row_weights, &mut sigma, k0, 0);

    let num_rounds = inner.num_rounds();
    let mut column_openings = Vec::new();
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;

    for round in 1..num_rounds {
        let m_i = inner.round_vars(round);
        let domain_len_i = inner.domain_len(round);
        let omega_i = inner.domain_generator(round);
        let k_i = inner.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i: Vec<H::Output> = codeword_i
            .par_chunks_exact(block_size_i)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(&inner_context, round, block_idx, block))
            .collect();
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let y_ood = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, y_ood));
        let round_pow_nonce = grind_pow::<H, E>(transcript, inner.pow_bits);

        let prev_k = inner.folding_factors[round - 1];
        let prev_domain_bits = inner.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = inner.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = inner.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let mut folded_vals = Vec::with_capacity(t_prev);
        let mut ext_openings = Vec::new();

        if round == 1 {
            column_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let mut flat_values = Vec::with_capacity(params.num_rows * prev_block_size);
                let mut combined = vec![E::zero(); prev_block_size];
                for (i, cw) in state.row_codewords.iter().enumerate() {
                    let slice = &cw[start..start + prev_block_size];
                    flat_values.extend_from_slice(slice);
                    let r_i = row_challenges[i];
                    for (dst, &val) in combined.iter_mut().zip(slice) {
                        *dst += r_i * val;
                    }
                }
                let folded = fold_block_ext(
                    &combined,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                column_openings.push(LiftColumnOpening {
                    flat_values,
                    path: state.tree.query(block_idx),
                });
            }
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            ext_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = prev_cw[start..start + prev_block_size].to_vec();
                let folded = fold_block_ext(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                ext_openings.push(ExtBlockOpening {
                    values: block,
                    path: prev_t.query(block_idx),
                });
            }
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut row_weights, z_ood, m_i, gamma_pow);

        let mut base_pts_and_scales = Vec::with_capacity(t_prev);
        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            );
            base_pts_and_scales.push((z_j, gamma_pow));
        }
        add_many_pow_eq_tables_base::<F, E>(&mut row_weights, &base_pts_and_scales, m_i);

        let (sumcheck_i, alphas_i) = prove_sumcheck_rounds(
            transcript,
            &mut f_evals,
            &mut row_weights,
            &mut sigma,
            k_i,
            round,
        );

        rounds.push(RoundProof {
            root: root_i,
            ood_eval: y_ood,
            ext_openings,
            sumcheck: sumcheck_i,
            pow_nonce: round_pow_nonce,
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);
    let pow_nonce = grind_pow::<H, E>(transcript, inner.pow_bits);

    let last_round = num_rounds - 1;
    let last_k = inner.folding_factors[last_round];
    let last_domain_bits = inner.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let t_last = inner.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    let mut final_ext_openings = Vec::new();
    if num_rounds == 1 {
        column_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let mut flat_values = Vec::with_capacity(params.num_rows * last_block_size);
            for cw in &state.row_codewords {
                flat_values.extend_from_slice(&cw[start..start + last_block_size]);
            }
            column_openings.push(LiftColumnOpening {
                flat_values,
                path: state.tree.query(block_idx),
            });
        }
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        final_ext_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = prev_cw[start..start + last_block_size].to_vec();
            final_ext_openings.push(ExtBlockOpening {
                values: block,
                path: prev_t.query(block_idx),
            });
        }
    }

    Ok(LiftProof {
        tree_root: state.tree.root,
        deep_evals: state.deep_evals.clone(),
        initial_sumcheck,
        column_openings,
        rounds,
        final_poly,
        final_ext_openings,
        pow_nonce,
    })
}

/// Verify a LiftWHIR proof given `eval_row_w0_on_final_cube(all_alphas)` returning
/// `[row_w0(all_alphas, b) for b in {0,1}^{m_M}]`.
pub fn lift_verify<F, E, H, W>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    row_eval_claims: &[E],
    proof: &LiftProof<F, E, H::Output>,
    eval_row_w0_on_final_cube: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let inner = &params.inner;
    let num_rounds = inner.num_rounds();
    if row_eval_claims.len() != params.num_rows
        || proof.deep_evals.len() != params.num_rows
        || proof.rounds.len() + 1 != num_rounds
        || proof.final_poly.len() != (1usize << inner.final_vars)
    {
        return Err(Error("unexpected LiftWHIR proof shape"));
    }

    let context = params.context::<H>();
    let expected_bound_root =
        compute_lift_bound_root::<E, H>(&context, &proof.tree_root, &proof.deep_evals);
    if expected_bound_root != commitment.root {
        return Err(Error("LiftWHIR commitment root binding mismatch"));
    }
    let deep_alpha = derive_lift_deep_alpha::<F, E, H>(&context, &proof.tree_root);

    transcript.append_message(
        b"HasteBoots LiftWHIR instance v1",
        &(
            context,
            commitment.root,
            proof.tree_root,
            &proof.deep_evals,
            row_eval_claims,
        ),
    );
    let row_challenges: Vec<E> = (0..params.num_rows)
        .map(|_| transcript.get_challenge(b"LiftWHIR row fold r"))
        .collect();
    let deep_gamma: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma");

    let mut y_eval = E::zero();
    let mut y_deep = E::zero();
    for i in 0..params.num_rows {
        y_eval += row_challenges[i] * row_eval_claims[i];
        y_deep += row_challenges[i] * proof.deep_evals[i];
    }
    let mut sigma = y_eval + deep_gamma * y_deep;

    let inner_context = inner.context::<H>();
    let k0 = inner.folding_factors[0];
    let mut prev_alphas =
        verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
    let mut all_alphas = prev_alphas.clone();

    let mut prev_root = proof.tree_root;
    let mut constraints: Vec<ShiftConstraint<E>> = Vec::with_capacity(num_rounds.saturating_sub(1));

    for round in 1..num_rounds {
        let rp = &proof.rounds[round - 1];
        let m_i = inner.round_vars(round);
        let k_i = inner.folding_factors[round];

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));
        verify_pow::<H, E>(transcript, inner.pow_bits, rp.pow_nonce)?;

        let prev_k = inner.folding_factors[round - 1];
        let prev_domain_bits = inner.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let prev_block_size = 1usize << prev_k;
        let prev_omega = inner.domain_generator(round - 1);
        let t_prev = inner.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let mut folded_vals = Vec::with_capacity(t_prev);
        if round == 1 {
            if !rp.ext_openings.is_empty() || proof.column_openings.len() != t_prev {
                return Err(Error("unexpected LiftWHIR column opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&proof.column_openings) {
                if opening.flat_values.len() != params.num_rows * prev_block_size {
                    return Err(Error("unexpected LiftWHIR column block size"));
                }
                let leaf =
                    hash_lift_column_leaf::<F, H>(&context, block_idx, &opening.flat_values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid LiftWHIR round-0 column Merkle opening"));
                }
                let mut combined = vec![E::zero(); prev_block_size];
                for (i, &r_i) in row_challenges.iter().enumerate() {
                    let row_slice =
                        &opening.flat_values[i * prev_block_size..(i + 1) * prev_block_size];
                    for (dst, &val) in combined.iter_mut().zip(row_slice) {
                        *dst += r_i * val;
                    }
                }
                folded_vals.push(fold_block_ext(
                    &combined,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        } else {
            if rp.ext_openings.len() != t_prev {
                return Err(Error("unexpected extension opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&rp.ext_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected extension block size"));
                }
                let leaf =
                    hash_ext_block::<E, H>(&inner_context, round - 1, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != (prev_domain_bits - prev_k) + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid intermediate Merkle opening"));
                }
                folded_vals.push(fold_block_ext(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        }

        let mut points = Vec::with_capacity(1 + t_prev);
        points.push(z_ood);
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * rp.ood_eval;

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            points.push(z_j);
        }

        constraints.push(ShiftConstraint {
            var_offset: inner.num_vars - m_i,
            m_i,
            points,
            gamma: gamma_i,
        });

        let alphas_i = verify_sumcheck_rounds(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);
    verify_pow::<H, E>(transcript, inner.pow_bits, proof.pow_nonce)?;

    let last_round = num_rounds - 1;
    let last_k = inner.folding_factors[last_round];
    let last_domain_bits = inner.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let last_omega = inner.domain_generator(last_round);
    let last_folded_omega = pow_u64(last_omega, 1u64 << last_k);
    let last_folded_bits = last_domain_bits - last_k;
    let t_last = inner.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    if num_rounds == 1 {
        if !proof.final_ext_openings.is_empty() || proof.column_openings.len() != t_last {
            return Err(Error("unexpected final LiftWHIR column opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.column_openings) {
            if opening.flat_values.len() != params.num_rows * last_block_size {
                return Err(Error("unexpected final LiftWHIR column block size"));
            }
            let leaf = hash_lift_column_leaf::<F, H>(&context, block_idx, &opening.flat_values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final LiftWHIR column Merkle opening"));
            }
            let mut combined = vec![E::zero(); last_block_size];
            for (i, &r_i) in row_challenges.iter().enumerate() {
                let row_slice =
                    &opening.flat_values[i * last_block_size..(i + 1) * last_block_size];
                for (dst, &val) in combined.iter_mut().zip(row_slice) {
                    *dst += r_i * val;
                }
            }
            let folded = fold_block_ext(
                &combined,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, inner.final_vars);
            if folded != expected {
                return Err(Error("final LiftWHIR polynomial coset consistency check failed"));
            }
        }
    } else {
        if proof.final_ext_openings.len() != t_last {
            return Err(Error("unexpected final extension opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.final_ext_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final extension block size"));
            }
            let leaf =
                hash_ext_block::<E, H>(&inner_context, last_round, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final extension Merkle opening"));
            }
            let folded = fold_block_ext(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, inner.final_vars);
            if folded != expected {
                return Err(Error("final LiftWHIR polynomial coset consistency check failed"));
            }
        }
    }

    // Final sumcheck constraint: row_w0 + deep_gamma * eq(pow(deep_alpha), .) + shifts.
    let mut w_final = eval_row_w0_on_final_cube(&all_alphas)?;
    if w_final.len() != proof.final_poly.len() {
        return Err(Error("final LiftWHIR weight cube length mismatch"));
    }
    let m_final = inner.final_vars;
    {
        let mut z_pow = deep_alpha;
        let mut prefix_factor = deep_gamma;
        for &a in &all_alphas {
            prefix_factor *= eq_term(z_pow, a);
            z_pow *= z_pow;
        }
        add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
    }
    for c in &constraints {
        let prefix_alphas = &all_alphas[c.var_offset..];
        let mut gamma_pow = c.gamma;
        for &z in &c.points {
            let mut z_pow = z;
            let mut prefix_factor = gamma_pow;
            for &a in prefix_alphas {
                prefix_factor *= eq_term(z_pow, a);
                z_pow *= z_pow;
            }
            add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
            gamma_pow *= c.gamma;
        }
    }

    let mut lhs = E::zero();
    for (&f_val, &w_val) in proof.final_poly.iter().zip(&w_final) {
        lhs += f_val * w_val;
    }
    if lhs != sigma {
        return Err(Error("final LiftWHIR sumcheck evaluation failed"));
    }
    Ok(())
}

/// Multi-root batched LiftWHIR opening proof sharing one inner WHIR folding chain
/// across `R` LiftWHIR tables (`R * m` total base-field rows), automatically collapsing
/// shared joint-tree groups to ONE deduplicated Merkle multiproof per shared tree.
/// VEIL (`refs/2026-683.pdf` Sec. 1.2) + CFW26 (`refs/2026-391.pdf` Lemma 3.29) opening mask
/// attached to `LiftMultiRootProof` when `params.zk_tail_len > 0` (0% NTT / Merkle doubling).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftZkOpening<F, E, O> {
    /// Merkle root of the fresh 1-row random VEIL mask (`M_mask + X^{row_len} * R_mask`).
    pub mask_tree_root: O,
    /// Linear claim `<M_mask, row_weights>` bound before `row_challenges`.
    pub mask_eval_claim: E,
    /// Blinded DEEP evaluation `M_mask(alpha) + alpha^{row_len} * R_mask(alpha)` bound before `row_challenges`.
    pub mask_deep_eval: E,
    /// Blinded combined tail `R_mask + sum_{t,i} r_{t,i} * R_{t,i}` (degree `< zk_tail_len`).
    pub combined_tail: Vec<E>,
    /// Opened 1-row mask coset blocks at Round-0 `unique_indices`.
    pub mask_column_values: Vec<Vec<F>>,
    /// Merkle multiproof for `mask_column_values` against `mask_tree_root`.
    pub mask_multiproof: MerkleMultiProof<O>,
}

/// Multi-root batched LiftWHIR proof across `R` tables sharing one `row_weights` vector.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftMultiRootProof<F, E, O> {
    /// Raw Merkle tree roots for each committed LiftWHIR table.
    pub tree_roots: Vec<O>,
    /// Joint-tree group slot index for each table (`0` for standalone tables).
    pub group_indices: Vec<u32>,
    /// Joint-tree group size for each table (`1` for standalone tables).
    pub group_sizes: Vec<u32>,
    /// Per-table commitment-time DEEP evaluations binding `tree_roots[t]` to `commitments[t]`.
    pub commit_deep_evals: Vec<Vec<E>>,
    /// Per-table evaluations of every row at the single fresh batch DEEP point.
    pub batch_deep_evals: Vec<Vec<E>>,
    /// Round-0 sumcheck polynomials (`k_0` quadratic polynomials).
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-table column values for each unique sorted round-0 query block index.
    pub column_values: Vec<Vec<Vec<F>>>,
    /// One deduplicated Merkle multiproof per unique shared Merkle tree group.
    pub column_multiproofs: Vec<MerkleMultiProof<O>>,
    /// Shared intermediate WHIR rounds `1..num_rounds`.
    pub rounds: Vec<RoundProof<E, O>>,
    /// Shared final multilinear polynomial on `{0,1}^{final_vars}`.
    pub final_poly: Vec<E>,
    /// Shared final extension-field STIR openings (empty when `num_rounds == 1`).
    pub final_ext_openings: Vec<ExtBlockOpening<E, O>>,
    /// Proof-of-work nonce binding Round 0.
    pub pow_nonce: u64,
    /// Optional VEIL/CFW26 zero-overhead ZK opening mask (`Some` iff `params.zk_tail_len > 0`).
    pub zk_opening: Option<LiftZkOpening<F, E, O>>,
}

/// Group tables by shared `(tree_root, group_size)` in deterministic first-seen order,
/// verifying every group of size `G` contains all slots `0..G` exactly once.
fn resolve_lift_groups<O: Copy + PartialEq>(
    tree_roots: &[O],
    group_indices: &[u32],
    group_sizes: &[u32],
) -> Result<Vec<(O, Vec<usize>)>, Error> {
    let n = tree_roots.len();
    if group_indices.len() != n || group_sizes.len() != n {
        return Err(Error("LiftWHIR group metadata length mismatch"));
    }
    let mut groups: Vec<(O, usize, Vec<Option<usize>>)> = Vec::new();
    for t in 0..n {
        let gsize = group_sizes[t] as usize;
        let gidx = group_indices[t] as usize;
        if gsize == 0 || gidx >= gsize {
            return Err(Error("invalid LiftWHIR group slot"));
        }
        if gsize == 1 {
            groups.push((tree_roots[t], 1, vec![Some(t)]));
            continue;
        }
        if let Some((_, sz, slots)) = groups.iter_mut().find(|(r, sz, _)| *r == tree_roots[t] && *sz > 1) {
            if *sz != gsize || slots[gidx].is_some() {
                return Err(Error("inconsistent or duplicate LiftWHIR group slot"));
            }
            slots[gidx] = Some(t);
        } else {
            let mut slots = vec![None; gsize];
            slots[gidx] = Some(t);
            groups.push((tree_roots[t], gsize, slots));
        }
    }
    let mut out = Vec::with_capacity(groups.len());
    for (root, _, slots) in groups {
        let members: Vec<usize> = slots
            .into_iter()
            .map(|s| s.ok_or(Error("incomplete LiftWHIR joint-tree group in multi-root opening")))
            .collect::<Result<_, _>>()?;
        out.push((root, members));
    }
    Ok(out)
}

/// Prove per-row weighted linear constraints `<U_{t,i}, row_weights> = row_eval_claims[t][i]`
/// across `R` committed LiftWHIR tables sharing one `row_weights` vector, using a single
/// batched LiftWHIR folding chain over all `R * m` rows and deduplicated Merkle multiproofs.
pub fn lift_prove_multi_root<F, E, H>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&LiftState<F, E, H>],
    mut row_weights: Vec<E>,
    row_eval_claims: &[Vec<E>],
) -> Result<LiftMultiRootProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let num_tables = states.len();
    let num_rows = params.num_rows;
    let row_len = 1usize << params.inner.num_vars;
    if num_tables == 0
        || row_eval_claims.len() != num_tables
        || row_weights.len() != row_len
        || row_eval_claims.iter().any(|c| c.len() != num_rows)
    {
        return Err(Error("LiftWHIR multi-root prover input shape mismatch"));
    }
    let context = params.context::<H>();
    for st in states {
        if st.context != context {
            return Err(Error("LiftWHIR state parameter context mismatch"));
        }
    }

    let bound_roots: Vec<H::Output> = states.iter().map(|s| s.bound_root).collect();
    let tree_roots: Vec<H::Output> = states.iter().map(|s| s.tree.root).collect();
    let group_indices: Vec<u32> = states.iter().map(|s| s.group_index).collect();
    let group_sizes: Vec<u32> = states.iter().map(|s| s.group_size).collect();
    let groups = resolve_lift_groups(&tree_roots, &group_indices, &group_sizes)?;
    let commit_deep_evals: Vec<Vec<E>> = states.iter().map(|s| s.deep_evals.clone()).collect();

    transcript.append_message(
        b"HasteBoots LiftWHIR multi-root v2",
        &(
            context,
            &bound_roots,
            &tree_roots,
            &group_indices,
            &group_sizes,
            &commit_deep_evals,
            row_eval_claims,
        ),
    );
    let batch_deep_alpha = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha");
    let q = params.zk_tail_len;
    let batch_alpha_row_pow = if q > 0 {
        pow_ext::<F, E>(batch_deep_alpha, row_len)
    } else {
        E::zero()
    };

    let flat_deep: Vec<E> = (0..num_tables * num_rows)
        .into_par_iter()
        .map(|idx| {
            let t = idx / num_rows;
            let i = idx % num_rows;
            let row = &states[t].evals[i * row_len..(i + 1) * row_len];
            let mut v =
                eval_multilinear_at_pow_base::<F, E>(row, batch_deep_alpha, params.inner.num_vars);
            if q > 0 {
                v += batch_alpha_row_pow
                    * eval_poly_base_at_ext::<F, E>(&states[t].zk_tails[i], batch_deep_alpha);
            }
            v
        })
        .collect();
    let batch_deep_evals: Vec<Vec<E>> = flat_deep
        .chunks_exact(num_rows)
        .map(|c| c.to_vec())
        .collect();

    transcript.append_message(b"LiftWHIR batch DEEP evals", &batch_deep_evals);

    // Optional VEIL/CFW26 1-row random mask (`M_mask + X^{row_len} * R_mask`) committed BEFORE
    // `row_challenges` so the combined polynomial and combined tail are 100% uniform.
    let zk_mask_state = if q > 0 {
        if states.iter().any(|s| s.zk_tails.len() != num_rows) {
            return Err(Error("LiftWHIR state missing zk_tails"));
        }
        let mut mask_rng = rand::rng();
        let mut mask_msg = Vec::with_capacity(row_len);
        for _ in 0..row_len {
            let rv: u64 = mask_rng.random();
            mask_msg.push(F::from(rv as usize));
        }
        let mut mask_tail = Vec::with_capacity(q);
        for _ in 0..q {
            let rv: u64 = mask_rng.random();
            mask_tail.push(F::from(rv as usize));
        }
        let mut coeffs = Vec::with_capacity(row_len + q);
        coeffs.extend_from_slice(&mask_msg);
        evals_to_monomial_coeffs(&mut coeffs);
        coeffs.extend_from_slice(&mask_tail);
        let row_domain_len = params.inner.domain_len(0);
        let mask_cw =
            fft_bit_reversed_ntt_staged(&coeffs, row_domain_len, params.inner.domain_root, 0);
        let k0 = params.inner.folding_factors[0];
        let block_size = 1usize << k0;
        let num_blocks = row_domain_len / block_size;
        let mask_leaves: Vec<H::Output> = if num_blocks >= 8 && num_blocks % 8 == 0 {
            let cfg = bincode::config::standard().with_fixed_int_encoding();
            let est_bytes = 128 + block_size * 16;
            let mut out = vec![H::Output::default(); num_blocks];
            out.par_chunks_exact_mut(8).enumerate().for_each_init(
                || std::array::from_fn::<Vec<u8>, 8, _>(|_| vec![0u8; est_bytes]),
                |bufs, (group_idx, dst)| {
                    let mut used_lens = [0usize; 8];
                    for lane in 0..8 {
                        let block_idx = group_idx * 8 + lane;
                        let start = block_idx * block_size;
                        let payload = (
                            b"LWH1",
                            &context,
                            block_idx as u64,
                            &mask_cw[start..start + block_size],
                        );
                        match bincode::serde::encode_into_slice(&payload, &mut bufs[lane], cfg) {
                            Ok(n) => used_lens[lane] = n,
                            Err(_) => {
                                bufs[lane] = bincode::serde::encode_to_vec(&payload, cfg)
                                    .expect("LiftWHIR mask leaf serialization");
                                used_lens[lane] = bufs[lane].len();
                            }
                        }
                    }
                    let common_len = used_lens[0];
                    if used_lens.iter().all(|&l| l == common_len) {
                        let refs: [&[u8]; 8] =
                            std::array::from_fn(|lane| &bufs[lane][..common_len]);
                        dst.copy_from_slice(&H::hash_8x(refs));
                    } else {
                        for lane in 0..8 {
                            let mut h = H::new();
                            h.update_hash_value(&bufs[lane][..used_lens[lane]]);
                            dst[lane] = h.output_reset();
                        }
                    }
                },
            );
            out
        } else {
            (0..num_blocks)
                .into_par_iter()
                .map(|block_idx| {
                    let start = block_idx * block_size;
                    hash_lift_column_leaf::<F, H>(
                        &context,
                        block_idx,
                        &mask_cw[start..start + block_size],
                    )
                })
                .collect()
        };
        let mut mask_tree = MerkleTree::<H>::new();
        mask_tree.generate(&mask_leaves);
        let mask_eval_claim: E = mask_msg
            .par_iter()
            .zip(row_weights.par_iter())
            .map(|(&m, &w)| w * m)
            .reduce(E::zero, |a, b| a + b);
        let mask_deep_eval =
            eval_multilinear_at_pow_base::<F, E>(&mask_msg, batch_deep_alpha, params.inner.num_vars)
                + batch_alpha_row_pow * eval_poly_base_at_ext::<F, E>(&mask_tail, batch_deep_alpha);
        transcript.append_message(
            b"LiftWHIR VEIL ZK mask commit v1",
            &(mask_tree.root, mask_eval_claim, mask_deep_eval),
        );
        Some((
            mask_msg,
            mask_tail,
            mask_cw,
            mask_tree,
            mask_eval_claim,
            mask_deep_eval,
        ))
    } else {
        None
    };

    let row_challenges: Vec<E> = (0..num_tables * num_rows)
        .map(|_| transcript.get_challenge(b"LiftWHIR multi-root row fold r"))
        .collect();
    let deep_gamma: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma");

    // Cache-friendly tiled folding of all `R * m` base-field rows (+ optional VEIL mask row).
    let mut f_evals = vec![E::zero(); row_len];
    let tile = 256usize.min(row_len).max(1);
    let mask_msg_ref = zk_mask_state.as_ref().map(|s| s.0.as_slice());
    f_evals
        .par_chunks_mut(tile)
        .enumerate()
        .for_each(|(tile_idx, out)| {
            let j_start = tile_idx * tile;
            let len = out.len();
            if let Some(m) = mask_msg_ref {
                for (dst, &val) in out.iter_mut().zip(&m[j_start..j_start + len]) {
                    *dst = E::from_base(val);
                }
            }
            for (t, st) in states.iter().enumerate() {
                for i in 0..num_rows {
                    let r = row_challenges[t * num_rows + i];
                    let src = &st.evals[i * row_len + j_start..i * row_len + j_start + len];
                    for (dst, &val) in out.iter_mut().zip(src) {
                        *dst += r * val;
                    }
                }
            }
        });

    let combined_tail: Vec<E> = if let Some((_, mask_tail, _, _, _, _)) = &zk_mask_state {
        let tail: Vec<E> = (0..q)
            .into_par_iter()
            .map(|k| {
                let mut acc = E::from_base(mask_tail[k]);
                for (t, st) in states.iter().enumerate() {
                    for i in 0..num_rows {
                        acc += row_challenges[t * num_rows + i] * st.zk_tails[i][k];
                    }
                }
                acc
            })
            .collect();
        transcript.append_message(b"LiftWHIR VEIL ZK combined tail v1", &tail);
        tail
    } else {
        Vec::new()
    };

    add_pow_eq_table(
        &mut row_weights,
        batch_deep_alpha,
        params.inner.num_vars,
        deep_gamma,
    );
    let mut y_eval = zk_mask_state.as_ref().map_or(E::zero(), |s| s.4);
    let mut y_deep = zk_mask_state.as_ref().map_or(E::zero(), |s| s.5);
    for t in 0..num_tables {
        for i in 0..num_rows {
            let r = row_challenges[t * num_rows + i];
            y_eval += r * row_eval_claims[t][i];
            y_deep += r * batch_deep_evals[t][i];
        }
    }
    if q > 0 {
        y_deep -=
            batch_alpha_row_pow * eval_poly_ext_at_ext::<F, E>(&combined_tail, batch_deep_alpha);
    }
    let mut sigma = y_eval + deep_gamma * y_deep;

    let inner = &params.inner;
    let inner_context = inner.context::<H>();
    let k0 = inner.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas) =
        prove_sumcheck_rounds(transcript, &mut f_evals, &mut row_weights, &mut sigma, k0, 0);

    let num_rounds = inner.num_rounds();
    let mut column_values: Vec<Vec<Vec<F>>> = Vec::new();
    let mut column_multiproofs: Vec<MerkleMultiProof<H::Output>> = Vec::new();
    let mut zk_mask_col_values: Vec<Vec<F>> = Vec::new();
    let mut zk_mask_multiproof: Option<MerkleMultiProof<H::Output>> = None;
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;

    for round in 1..num_rounds {
        let m_i = inner.round_vars(round);
        let domain_len_i = inner.domain_len(round);
        let omega_i = inner.domain_generator(round);
        let k_i = inner.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i: Vec<H::Output> = codeword_i
            .par_chunks_exact(block_size_i)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(&inner_context, round, block_idx, block))
            .collect();
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let y_ood = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, y_ood));
        let round_pow_nonce = grind_pow::<H, E>(transcript, inner.pow_bits);

        let prev_k = inner.folding_factors[round - 1];
        let prev_domain_bits = inner.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = inner.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = inner.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let mut folded_vals = Vec::with_capacity(t_prev);
        let mut ext_openings = Vec::new();

        if round == 1 {
            let mut unique_indices = query_indices.clone();
            unique_indices.sort_unstable();
            unique_indices.dedup();
            column_values = states
                .par_iter()
                .map(|st| {
                    unique_indices
                        .iter()
                        .map(|&block_idx| {
                            let start = block_idx * prev_block_size;
                            let mut flat = Vec::with_capacity(num_rows * prev_block_size);
                            for cw in &st.row_codewords {
                                flat.extend_from_slice(&cw[start..start + prev_block_size]);
                            }
                            flat
                        })
                        .collect()
                })
                .collect();
            column_multiproofs = groups
                .par_iter()
                .map(|(_, members)| states[members[0]].tree.query_multi(&unique_indices))
                .collect();
            if let Some((_, _, mask_cw, mask_tree, _, _)) = &zk_mask_state {
                zk_mask_col_values = unique_indices
                    .iter()
                    .map(|&block_idx| {
                        let start = block_idx * prev_block_size;
                        mask_cw[start..start + prev_block_size].to_vec()
                    })
                    .collect();
                zk_mask_multiproof = Some(mask_tree.query_multi(&unique_indices));
            }
            let prev_domain_mask = (1usize << prev_domain_bits) - 1;
            let folded_unique: Vec<E> = unique_indices
                .par_iter()
                .enumerate()
                .map(|(u_pos, &block_idx)| {
                    let mut combined = vec![E::zero(); prev_block_size];
                    if q > 0 {
                        for (dst, &mv) in combined.iter_mut().zip(&zk_mask_col_values[u_pos]) {
                            *dst = E::from_base(mv);
                        }
                    }
                    for t in 0..num_tables {
                        let flat = &column_values[t][u_pos];
                        for i in 0..num_rows {
                            let r = row_challenges[t * num_rows + i];
                            let slice = &flat[i * prev_block_size..(i + 1) * prev_block_size];
                            for (dst, &val) in combined.iter_mut().zip(slice) {
                                *dst += r * val;
                            }
                        }
                    }
                    if q > 0 {
                        for j in 0..prev_block_size {
                            let global_idx = (block_idx << prev_k) | j;
                            let exp = bit_reverse_index(global_idx, prev_domain_bits);
                            let x = pow_u64(prev_omega, exp as u64);
                            let x_pow = pow_u64(
                                prev_omega,
                                ((exp * row_len) & prev_domain_mask) as u64,
                            );
                            let tail_val = eval_poly_ext_at_base::<F, E>(&combined_tail, x);
                            combined[j] -= tail_val * x_pow;
                        }
                    }
                    fold_block_ext(
                        &combined,
                        block_idx,
                        prev_domain_bits,
                        prev_omega,
                        &prev_alphas,
                    )
                })
                .collect();
            for &block_idx in &query_indices {
                let u_pos = unique_indices.binary_search(&block_idx).unwrap();
                folded_vals.push(folded_unique[u_pos]);
            }
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            ext_openings.reserve(t_prev);
            for &block_idx in &query_indices {
                let start = block_idx * prev_block_size;
                let block = prev_cw[start..start + prev_block_size].to_vec();
                let folded = fold_block_ext(
                    &block,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                );
                folded_vals.push(folded);
                ext_openings.push(ExtBlockOpening {
                    values: block,
                    path: prev_t.query(block_idx),
                });
            }
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut row_weights, z_ood, m_i, gamma_pow);

        let mut base_pts_and_scales = Vec::with_capacity(t_prev);
        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            );
            base_pts_and_scales.push((z_j, gamma_pow));
        }
        add_many_pow_eq_tables_base::<F, E>(&mut row_weights, &base_pts_and_scales, m_i);

        let (sumcheck_i, alphas_i) = prove_sumcheck_rounds(
            transcript,
            &mut f_evals,
            &mut row_weights,
            &mut sigma,
            k_i,
            round,
        );

        rounds.push(RoundProof {
            root: root_i,
            ood_eval: y_ood,
            ext_openings,
            sumcheck: sumcheck_i,
            pow_nonce: round_pow_nonce,
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);
    let pow_nonce = grind_pow::<H, E>(transcript, inner.pow_bits);

    let last_round = num_rounds - 1;
    let last_k = inner.folding_factors[last_round];
    let last_domain_bits = inner.domain_bits(last_round);
    let last_num_blocks = 1usize << (last_domain_bits - last_k);
    let last_block_size = 1usize << last_k;
    let t_last = inner.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    let mut final_ext_openings = Vec::new();
    if num_rounds == 1 {
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        column_values = states
            .par_iter()
            .map(|st| {
                unique_indices
                    .iter()
                    .map(|&block_idx| {
                        let start = block_idx * last_block_size;
                        let mut flat = Vec::with_capacity(num_rows * last_block_size);
                        for cw in &st.row_codewords {
                            flat.extend_from_slice(&cw[start..start + last_block_size]);
                        }
                        flat
                    })
                    .collect()
            })
            .collect();
        column_multiproofs = groups
            .par_iter()
            .map(|(_, members)| states[members[0]].tree.query_multi(&unique_indices))
            .collect();
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        final_ext_openings.reserve(t_last);
        for &block_idx in &final_indices {
            let start = block_idx * last_block_size;
            let block = prev_cw[start..start + last_block_size].to_vec();
            final_ext_openings.push(ExtBlockOpening {
                values: block,
                path: prev_t.query(block_idx),
            });
        }
    }

    let zk_opening = zk_mask_state.map(|(_, _, _, mask_tree, mask_eval_claim, mask_deep_eval)| {
        LiftZkOpening {
            mask_tree_root: mask_tree.root,
            mask_eval_claim,
            mask_deep_eval,
            combined_tail,
            mask_column_values: zk_mask_col_values,
            mask_multiproof: zk_mask_multiproof.unwrap_or(MerkleMultiProof {
                aux_hashes: Vec::new(),
            }),
        }
    });

    Ok(LiftMultiRootProof {
        tree_roots,
        group_indices,
        group_sizes,
        commit_deep_evals,
        batch_deep_evals,
        initial_sumcheck,
        column_values,
        column_multiproofs,
        rounds,
        final_poly,
        final_ext_openings,
        pow_nonce,
        zk_opening,
    })
}

/// Verify a multi-root batched LiftWHIR proof across `R` commitments sharing one
/// `row_weights` vector, checking all `R` deduplicated Merkle multiproofs in parallel.
pub fn lift_verify_multi_root<F, E, H, W>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    row_eval_claims: &[Vec<E>],
    proof: &LiftMultiRootProof<F, E, H::Output>,
    eval_row_w0_on_final_cube: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let inner = &params.inner;
    let num_rounds = inner.num_rounds();
    let num_tables = commitments.len();
    let num_rows = params.num_rows;
    if num_tables == 0
        || row_eval_claims.len() != num_tables
        || proof.tree_roots.len() != num_tables
        || proof.group_indices.len() != num_tables
        || proof.group_sizes.len() != num_tables
        || proof.commit_deep_evals.len() != num_tables
        || proof.batch_deep_evals.len() != num_tables
        || proof.column_values.len() != num_tables
        || row_eval_claims.iter().any(|c| c.len() != num_rows)
        || proof.commit_deep_evals.iter().any(|c| c.len() != num_rows)
        || proof.batch_deep_evals.iter().any(|c| c.len() != num_rows)
        || proof.rounds.len() + 1 != num_rounds
        || proof.final_poly.len() != (1usize << inner.final_vars)
    {
        return Err(Error("unexpected LiftWHIR multi-root proof shape"));
    }

    let groups = resolve_lift_groups(&proof.tree_roots, &proof.group_indices, &proof.group_sizes)?;
    if proof.column_multiproofs.len() != groups.len() {
        return Err(Error("unexpected LiftWHIR multi-root group multiproof count"));
    }

    let context = params.context::<H>();
    let bound_roots: Vec<H::Output> = commitments.iter().map(|c| c.root).collect();
    for t in 0..num_tables {
        let expected_bound_root = compute_lift_bound_root_for::<E, H>(
            &context,
            &proof.tree_roots[t],
            proof.group_indices[t],
            proof.group_sizes[t],
            &proof.commit_deep_evals[t],
        );
        if expected_bound_root != commitments[t].root {
            return Err(Error("LiftWHIR multi-root commitment binding mismatch"));
        }
    }

    transcript.append_message(
        b"HasteBoots LiftWHIR multi-root v2",
        &(
            context,
            &bound_roots,
            &proof.tree_roots,
            &proof.group_indices,
            &proof.group_sizes,
            &proof.commit_deep_evals,
            row_eval_claims,
        ),
    );
    let batch_deep_alpha = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha");
    transcript.append_message(b"LiftWHIR batch DEEP evals", &proof.batch_deep_evals);

    let q = params.zk_tail_len;
    let row_len = 1usize << inner.num_vars;
    let zk_opt = if q > 0 {
        let zko = proof
            .zk_opening
            .as_ref()
            .ok_or(Error("missing LiftWHIR VEIL ZK opening"))?;
        if zko.combined_tail.len() != q {
            return Err(Error("unexpected LiftWHIR VEIL ZK combined_tail length"));
        }
        transcript.append_message(
            b"LiftWHIR VEIL ZK mask commit v1",
            &(zko.mask_tree_root, zko.mask_eval_claim, zko.mask_deep_eval),
        );
        Some(zko)
    } else {
        if proof.zk_opening.is_some() {
            return Err(Error("unexpected LiftWHIR VEIL ZK opening in non-ZK mode"));
        }
        None
    };

    let row_challenges: Vec<E> = (0..num_tables * num_rows)
        .map(|_| transcript.get_challenge(b"LiftWHIR multi-root row fold r"))
        .collect();
    let deep_gamma: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma");

    if let Some(zko) = zk_opt {
        transcript.append_message(b"LiftWHIR VEIL ZK combined tail v1", &zko.combined_tail);
    }

    let mut y_eval = zk_opt.map_or(E::zero(), |z| z.mask_eval_claim);
    let mut y_deep = zk_opt.map_or(E::zero(), |z| z.mask_deep_eval);
    for t in 0..num_tables {
        for i in 0..num_rows {
            let r = row_challenges[t * num_rows + i];
            y_eval += r * row_eval_claims[t][i];
            y_deep += r * proof.batch_deep_evals[t][i];
        }
    }
    if let Some(zko) = zk_opt {
        let alpha_row_pow = pow_ext::<F, E>(batch_deep_alpha, row_len);
        y_deep -= alpha_row_pow * eval_poly_ext_at_ext::<F, E>(&zko.combined_tail, batch_deep_alpha);
    }
    let mut sigma = y_eval + deep_gamma * y_deep;

    let inner_context = inner.context::<H>();
    let k0 = inner.folding_factors[0];
    let mut prev_alphas =
        verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
    let mut all_alphas = prev_alphas.clone();

    let mut prev_root = H::Output::default();
    let mut constraints: Vec<ShiftConstraint<E>> = Vec::with_capacity(num_rounds.saturating_sub(1));

    for round in 1..num_rounds {
        let rp = &proof.rounds[round - 1];
        let m_i = inner.round_vars(round);
        let k_i = inner.folding_factors[round];

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));
        verify_pow::<H, E>(transcript, inner.pow_bits, rp.pow_nonce)?;

        let prev_k = inner.folding_factors[round - 1];
        let prev_domain_bits = inner.domain_bits(round - 1);
        let prev_folded_bits = prev_domain_bits - prev_k;
        let prev_num_blocks = 1usize << prev_folded_bits;
        let prev_block_size = 1usize << prev_k;
        let prev_omega = inner.domain_generator(round - 1);
        let t_prev = inner.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let mut folded_vals = Vec::with_capacity(t_prev);
        if round == 1 {
            if !rp.ext_openings.is_empty() {
                return Err(Error("unexpected LiftWHIR multi-root ext openings at round 1"));
            }
            let mut unique_indices = query_indices.clone();
            unique_indices.sort_unstable();
            unique_indices.dedup();
            let expected_flat_len = num_rows * prev_block_size;

            groups
                .par_iter()
                .enumerate()
                .try_for_each(|(g_idx, (tree_root, members))| {
                    for &t in members {
                        if proof.column_values[t].len() != unique_indices.len() {
                            return Err(Error("unexpected LiftWHIR multi-root column count"));
                        }
                    }
                    let mut leaf_hashes = Vec::with_capacity(unique_indices.len());
                    if members.len() == 1 {
                        let t = members[0];
                        for (&block_idx, flat_vals) in
                            unique_indices.iter().zip(&proof.column_values[t])
                        {
                            if flat_vals.len() != expected_flat_len {
                                return Err(Error(
                                    "unexpected LiftWHIR multi-root column block size",
                                ));
                            }
                            leaf_hashes.push(hash_lift_column_leaf::<F, H>(
                                &context, block_idx, flat_vals,
                            ));
                        }
                    } else {
                        let mut concat = Vec::with_capacity(members.len() * expected_flat_len);
                        for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
                            concat.clear();
                            for &t in members {
                                let flat_vals = &proof.column_values[t][u_pos];
                                if flat_vals.len() != expected_flat_len {
                                    return Err(Error(
                                        "unexpected LiftWHIR multi-root column block size",
                                    ));
                                }
                                concat.extend_from_slice(flat_vals);
                            }
                            leaf_hashes.push(hash_lift_column_leaf::<F, H>(
                                &context, block_idx, &concat,
                            ));
                        }
                    }
                    if !MerkleTree::<H>::check_multi(
                        tree_root,
                        prev_folded_bits,
                        &unique_indices,
                        &leaf_hashes,
                        &proof.column_multiproofs[g_idx],
                    ) {
                        return Err(Error("invalid LiftWHIR multi-root Merkle multiproof"));
                    }
                    Ok(())
                })?;

            if let Some(zko) = zk_opt {
                if zko.mask_column_values.len() != unique_indices.len() {
                    return Err(Error("unexpected LiftWHIR VEIL ZK mask column count"));
                }
                let mut mask_leaf_hashes = Vec::with_capacity(unique_indices.len());
                for (&block_idx, vals) in unique_indices.iter().zip(&zko.mask_column_values) {
                    if vals.len() != prev_block_size {
                        return Err(Error("unexpected LiftWHIR VEIL ZK mask block size"));
                    }
                    mask_leaf_hashes.push(hash_lift_column_leaf::<F, H>(
                        &context, block_idx, vals,
                    ));
                }
                if !MerkleTree::<H>::check_multi(
                    &zko.mask_tree_root,
                    prev_folded_bits,
                    &unique_indices,
                    &mask_leaf_hashes,
                    &zko.mask_multiproof,
                ) {
                    return Err(Error("invalid LiftWHIR VEIL ZK mask Merkle multiproof"));
                }
            }

            let prev_domain_mask = (1usize << prev_domain_bits) - 1;
            let folded_unique: Vec<E> = unique_indices
                .par_iter()
                .enumerate()
                .map(|(u_pos, &block_idx)| {
                    let mut combined = vec![E::zero(); prev_block_size];
                    if let Some(zko) = zk_opt {
                        for (dst, &mv) in combined.iter_mut().zip(&zko.mask_column_values[u_pos]) {
                            *dst = E::from_base(mv);
                        }
                    }
                    for t in 0..num_tables {
                        let flat = &proof.column_values[t][u_pos];
                        for i in 0..num_rows {
                            let r = row_challenges[t * num_rows + i];
                            let slice = &flat[i * prev_block_size..(i + 1) * prev_block_size];
                            for (dst, &val) in combined.iter_mut().zip(slice) {
                                *dst += r * val;
                            }
                        }
                    }
                    if let Some(zko) = zk_opt {
                        for j in 0..prev_block_size {
                            let global_idx = (block_idx << prev_k) | j;
                            let exp = bit_reverse_index(global_idx, prev_domain_bits);
                            let x = pow_u64(prev_omega, exp as u64);
                            let x_pow = pow_u64(
                                prev_omega,
                                ((exp * row_len) & prev_domain_mask) as u64,
                            );
                            let tail_val = eval_poly_ext_at_base::<F, E>(&zko.combined_tail, x);
                            combined[j] -= tail_val * x_pow;
                        }
                    }
                    fold_block_ext(
                        &combined,
                        block_idx,
                        prev_domain_bits,
                        prev_omega,
                        &prev_alphas,
                    )
                })
                .collect();
            for &block_idx in &query_indices {
                let u_pos = unique_indices.binary_search(&block_idx).unwrap();
                folded_vals.push(folded_unique[u_pos]);
            }
        } else {
            if rp.ext_openings.len() != t_prev {
                return Err(Error("unexpected extension opening count"));
            }
            for (&block_idx, opening) in query_indices.iter().zip(&rp.ext_openings) {
                if opening.values.len() != prev_block_size {
                    return Err(Error("unexpected extension block size"));
                }
                let leaf =
                    hash_ext_block::<E, H>(&inner_context, round - 1, block_idx, &opening.values);
                if opening.path.is_empty()
                    || opening.path[0] != leaf
                    || opening.path.len() != prev_folded_bits + 1
                    || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
                {
                    return Err(Error("invalid intermediate Merkle opening"));
                }
                folded_vals.push(fold_block_ext(
                    &opening.values,
                    block_idx,
                    prev_domain_bits,
                    prev_omega,
                    &prev_alphas,
                ));
            }
        }

        let mut points = Vec::with_capacity(1 + t_prev);
        points.push(z_ood);
        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * rp.ood_eval;

        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        for (&block_idx, &folded_val) in query_indices.iter().zip(&folded_vals) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = E::from_base(pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            ));
            points.push(z_j);
        }

        constraints.push(ShiftConstraint {
            var_offset: inner.num_vars - m_i,
            m_i,
            points,
            gamma: gamma_i,
        });

        let alphas_i = verify_sumcheck_rounds(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);
    verify_pow::<H, E>(transcript, inner.pow_bits, proof.pow_nonce)?;

    let last_round = num_rounds - 1;
    let last_k = inner.folding_factors[last_round];
    let last_domain_bits = inner.domain_bits(last_round);
    let last_folded_bits = last_domain_bits - last_k;
    let last_num_blocks = 1usize << last_folded_bits;
    let last_block_size = 1usize << last_k;
    let last_omega = inner.domain_generator(last_round);
    let last_folded_omega = pow_u64(last_omega, 1u64 << last_k);
    let t_last = inner.queries[last_round];
    let final_indices = sample_indices(transcript, last_num_blocks, t_last);

    if num_rounds == 1 {
        if !proof.final_ext_openings.is_empty() {
            return Err(Error("unexpected final LiftWHIR multi-root ext openings"));
        }
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        let expected_flat_len = num_rows * last_block_size;

        groups
            .par_iter()
            .enumerate()
            .try_for_each(|(g_idx, (tree_root, members))| {
                for &t in members {
                    if proof.column_values[t].len() != unique_indices.len() {
                        return Err(Error("unexpected final LiftWHIR multi-root column count"));
                    }
                }
                let mut leaf_hashes = Vec::with_capacity(unique_indices.len());
                if members.len() == 1 {
                    let t = members[0];
                    for (&block_idx, flat_vals) in
                        unique_indices.iter().zip(&proof.column_values[t])
                    {
                        if flat_vals.len() != expected_flat_len {
                            return Err(Error(
                                "unexpected final LiftWHIR multi-root column block size",
                            ));
                        }
                        leaf_hashes.push(hash_lift_column_leaf::<F, H>(
                            &context, block_idx, flat_vals,
                        ));
                    }
                } else {
                    let mut concat = Vec::with_capacity(members.len() * expected_flat_len);
                    for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
                        concat.clear();
                        for &t in members {
                            let flat_vals = &proof.column_values[t][u_pos];
                            if flat_vals.len() != expected_flat_len {
                                return Err(Error(
                                    "unexpected final LiftWHIR multi-root column block size",
                                ));
                            }
                            concat.extend_from_slice(flat_vals);
                        }
                        leaf_hashes.push(hash_lift_column_leaf::<F, H>(
                            &context, block_idx, &concat,
                        ));
                    }
                }
                if !MerkleTree::<H>::check_multi(
                    tree_root,
                    last_folded_bits,
                    &unique_indices,
                    &leaf_hashes,
                    &proof.column_multiproofs[g_idx],
                ) {
                    return Err(Error("invalid final LiftWHIR multi-root Merkle multiproof"));
                }
                Ok(())
            })?;

        for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
            let mut combined = vec![E::zero(); last_block_size];
            for t in 0..num_tables {
                let flat = &proof.column_values[t][u_pos];
                for i in 0..num_rows {
                    let r = row_challenges[t * num_rows + i];
                    let slice = &flat[i * last_block_size..(i + 1) * last_block_size];
                    for (dst, &val) in combined.iter_mut().zip(slice) {
                        *dst += r * val;
                    }
                }
            }
            let folded = fold_block_ext(
                &combined,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, inner.final_vars);
            if folded != expected {
                return Err(Error(
                    "final LiftWHIR multi-root polynomial coset consistency check failed",
                ));
            }
        }
    } else {
        if proof.final_ext_openings.len() != t_last {
            return Err(Error("unexpected final extension opening count"));
        }
        for (&block_idx, opening) in final_indices.iter().zip(&proof.final_ext_openings) {
            if opening.values.len() != last_block_size {
                return Err(Error("unexpected final extension block size"));
            }
            let leaf =
                hash_ext_block::<E, H>(&inner_context, last_round, block_idx, &opening.values);
            if opening.path.is_empty()
                || opening.path[0] != leaf
                || opening.path.len() != last_folded_bits + 1
                || !MerkleTree::<H>::check(&prev_root, block_idx, &opening.path)
            {
                return Err(Error("invalid final extension Merkle opening"));
            }
            let folded = fold_block_ext(
                &opening.values,
                block_idx,
                last_domain_bits,
                last_omega,
                &prev_alphas,
            );
            let z_j = E::from_base(pow_u64(
                last_folded_omega,
                bit_reverse_index(block_idx, last_folded_bits) as u64,
            ));
            let expected = eval_multilinear_at_pow(&proof.final_poly, z_j, inner.final_vars);
            if folded != expected {
                return Err(Error(
                    "final LiftWHIR multi-root polynomial coset consistency check failed",
                ));
            }
        }
    }

    let mut w_final = eval_row_w0_on_final_cube(&all_alphas)?;
    if w_final.len() != proof.final_poly.len() {
        return Err(Error("final LiftWHIR multi-root weight cube length mismatch"));
    }
    let m_final = inner.final_vars;
    {
        let mut z_pow = batch_deep_alpha;
        let mut prefix_factor = deep_gamma;
        for &a in &all_alphas {
            prefix_factor *= eq_term(z_pow, a);
            z_pow *= z_pow;
        }
        add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
    }
    for c in &constraints {
        let prefix_alphas = &all_alphas[c.var_offset..];
        let mut gamma_pow = c.gamma;
        for &z in &c.points {
            let mut z_pow = z;
            let mut prefix_factor = gamma_pow;
            for &a in prefix_alphas {
                prefix_factor *= eq_term(z_pow, a);
                z_pow *= z_pow;
            }
            add_pow_eq_table(&mut w_final, z_pow, m_final, prefix_factor);
            gamma_pow *= c.gamma;
        }
    }

    let mut lhs = E::zero();
    for (&f_val, &w_val) in proof.final_poly.iter().zip(&w_final) {
        lhs += f_val * w_val;
    }
    if lhs != sigma {
        return Err(Error("final LiftWHIR multi-root sumcheck evaluation failed"));
    }
    Ok(())
}

/// Zero-knowledge LiftWHIR prover state: commits each witness row padded with a uniform
/// random second half (`row_vars + 1` variables per row, `total_vars + 1` total) so
/// coset queries hide the witness evaluations, paired with a fresh blinding LiftWHIR
/// commitment during opening (`refs/2026-1561.pdf` + `refs/2022-1355.pdf` Appendix A).
pub struct LiftZkState<F, E, H: Hash + Send + Sync> {
    /// Underlying `(total_vars + 1)`-variable LiftWHIR state (`row_vars + 1` per row).
    pub inner: LiftState<F, E, H>,
}

impl<F, E, H: Hash + Send + Sync> LiftZkState<F, E, H> {
    /// Public hiding LiftWHIR commitment root.
    pub fn commitment(&self) -> Commitment<H::Output> {
        self.inner.commitment()
    }
}

/// Zero-knowledge LiftWHIR opening proof hiding both oracle queries and sumcheck messages.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftZkProof<F, E, O> {
    /// Bound commitment root of the fresh uniform random blinding LiftWHIR oracle `g`.
    pub mask_root: O,
    /// Per-row blinding evaluations `<g_i, (row_weights, 0)>` for `i in 0..m`.
    pub mask_row_eval_claims: Vec<E>,
    /// Single multi-root LiftWHIR proof over `[witness, mask]`.
    pub multi_proof: LiftMultiRootProof<F, E, O>,
}

/// Commit a `2^{total_vars}` witness polynomial with per-row uniform random hiding
/// padding (`params_zk.total_vars == total_vars + 1`, `params_zk.lift_vars == lift_vars`).
pub fn lift_commit_zk<F, E, H, R>(
    params_zk: &LiftParameters<F, E>,
    evals: &[F],
    rng: &mut R,
) -> Result<(Commitment<H::Output>, LiftZkState<F, E, H>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: rand::Rng + rand::CryptoRng,
{
    if params_zk.inner.num_vars == 0 {
        return Err(Error("ZK LiftWHIR requires at least 1 row variable"));
    }
    let half_row = 1usize << (params_zk.inner.num_vars - 1);
    let expected_witness_len = params_zk.num_rows * half_row;
    if evals.len() != expected_witness_len {
        return Err(Error("ZK LiftWHIR witness length mismatch"));
    }
    let mut padded = Vec::with_capacity(expected_witness_len * 2);
    for r in 0..params_zk.num_rows {
        padded.extend_from_slice(&evals[r * half_row..(r + 1) * half_row]);
        for _ in 0..half_row {
            let v: u64 = rng.random();
            padded.push(F::from(v as usize));
        }
    }
    let (comm, inner) = lift_commit::<F, E, H>(params_zk, padded)?;
    Ok((comm, LiftZkState { inner }))
}

/// Prove per-row weighted linear constraints `<U_i, row_weights> = row_eval_claims[i]`
/// with zero-knowledge blinding (`refs/2026-1561.pdf` + `refs/2022-1355.pdf` Appendix A).
pub fn lift_prove_zk<F, E, H, R>(
    params_zk: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    state: &LiftZkState<F, E, H>,
    row_weights: &[E],
    row_eval_claims: &[E],
    rng: &mut R,
) -> Result<LiftZkProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: rand::Rng + rand::CryptoRng,
{
    let full_row = 1usize << params_zk.inner.num_vars;
    let half_row = full_row / 2;
    if row_weights.len() != half_row || row_eval_claims.len() != params_zk.num_rows {
        return Err(Error("ZK LiftWHIR prover input shape mismatch"));
    }
    let total_len = 1usize << params_zk.total_vars;
    let mut mask_evals = Vec::with_capacity(total_len);
    for _ in 0..total_len {
        let v: u64 = rng.random();
        mask_evals.push(F::from(v as usize));
    }
    let (mask_comm, mask_state) = lift_commit::<F, E, H>(params_zk, mask_evals)?;

    let mut padded_w = vec![E::zero(); full_row];
    padded_w[..half_row].copy_from_slice(row_weights);

    let mask_row_eval_claims: Vec<E> = (0..params_zk.num_rows)
        .map(|r| {
            let row = &mask_state.evals[r * full_row..r * full_row + half_row];
            row.iter()
                .zip(row_weights)
                .fold(E::zero(), |acc, (&m, &w)| acc + w * m)
        })
        .collect();

    transcript.append_message(
        b"HasteBoots LiftWHIR ZK mask v1",
        &(mask_comm.root, &mask_row_eval_claims),
    );
    let multi_proof = lift_prove_multi_root::<F, E, H>(
        params_zk,
        transcript,
        &[&state.inner, &mask_state],
        padded_w,
        &[row_eval_claims.to_vec(), mask_row_eval_claims.clone()],
    )?;
    Ok(LiftZkProof {
        mask_root: mask_comm.root,
        mask_row_eval_claims,
        multi_proof,
    })
}

/// Verify a zero-knowledge LiftWHIR proof given `eval_row_w0_on_final_cube(all_alphas)`
/// evaluating the padded weight `(row_weights, 0)` on the final cube `{0,1}^{m_M}`.
pub fn lift_verify_zk<F, E, H, W>(
    params_zk: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    row_eval_claims: &[E],
    proof: &LiftZkProof<F, E, H::Output>,
    eval_padded_row_w0_on_final_cube: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    if row_eval_claims.len() != params_zk.num_rows
        || proof.mask_row_eval_claims.len() != params_zk.num_rows
    {
        return Err(Error("ZK LiftWHIR verifier claim length mismatch"));
    }
    transcript.append_message(
        b"HasteBoots LiftWHIR ZK mask v1",
        &(proof.mask_root, &proof.mask_row_eval_claims),
    );
    let mask_comm = Commitment {
        root: proof.mask_root,
    };
    lift_verify_multi_root::<F, E, H, W>(
        params_zk,
        transcript,
        &[commitment.clone(), mask_comm],
        &[row_eval_claims.to_vec(), proof.mask_row_eval_claims.clone()],
        &proof.multi_proof,
        eval_padded_row_w0_on_final_cube,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks, GoldilocksExtension3, GoldilocksExtension4};
    use num_traits::{One, Zero};
    use sha2::Sha512;

    type F = Goldilocks;
    type E = GoldilocksExtension3;
    type E4 = GoldilocksExtension4;

    #[test]
    fn whir_multi_root_batching_and_size_reduction() {
        let m0 = 10;
        let num_roots = 8usize;
        // Blowup = 4, t_0 = 135 (unconditional 128-bit Johnson-bound schedule over E4).
        let params = Parameters::<F, E4>::new(m0, 4, 135).expect("params");
        let n = 1usize << m0;

        let mut comms = Vec::with_capacity(num_roots);
        let mut states = Vec::with_capacity(num_roots);
        let mut weights = Vec::with_capacity(num_roots);
        let mut claims = Vec::with_capacity(num_roots);

        for r in 0..num_roots {
            let evals: Vec<F> = (0..n)
                .map(|i| F::new(((i as u64 * (17 + r as u64 * 4) + 3 + r as u64) % 997) + 1))
                .collect();
            let (comm, state) = commit::<F, E4, Sha512>(&params, evals.clone()).expect("commit");
            let w: Vec<E4> = (0..n)
                .map(|i| E4::from_base(F::new((i as u64 * (31 + r as u64 * 6) + 7) % 1009)))
                .collect();
            let c: E4 = evals
                .iter()
                .zip(&w)
                .fold(E4::zero(), |acc, (&f, &wv)| acc + E4::from_base(f) * wv);
            comms.push(comm);
            states.push(state);
            weights.push(w);
            claims.push(c);
        }

        let state_refs: Vec<&State<F, Sha512>> = states.iter().collect();
        let mut pt = Transcript::<E4>::new_direct_extension::<F>();
        let multi_proof =
            prove_multi_root::<F, E4, Sha512>(&params, &mut pt, &state_refs, weights.clone(), &claims)
                .expect("prove_multi_root");

        let eval_weights = |z_star: &[E4]| -> Result<Vec<E4>, Error> {
            let mut out = Vec::with_capacity(num_roots);
            for w in &weights {
                let mut cur = w.clone();
                for &z in z_star {
                    let half = cur.len() / 2;
                    for i in 0..half {
                        cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
                    }
                    cur.truncate(half);
                }
                out.push(cur[0]);
            }
            Ok(out)
        };

        let mut vt = Transcript::<E4>::new_direct_extension::<F>();
        verify_multi_root::<F, E4, Sha512, _>(
            &params,
            &mut vt,
            &comms,
            &claims,
            &multi_proof,
            eval_weights,
        )
        .expect("verify multi-root valid proof");

        // Compare proof size against 8 independent WHIR proofs.
        let multi_bytes =
            bincode::serde::encode_to_vec(&multi_proof, bincode::config::standard()).unwrap();
        let mut single_pt = Transcript::<E4>::new_direct_extension::<F>();
        let single_proof =
            prove::<F, E4, Sha512>(&params, &mut single_pt, &states[0], weights[0].clone(), claims[0])
                .expect("prove single");
        let single_bytes =
            bincode::serde::encode_to_vec(&single_proof, bincode::config::standard()).unwrap();
        println!(
            "[WHIR multi-root (R={}, blowup=4, t0=135)] batched={} bytes vs {}x single={} bytes ({:.2}x smaller)",
            num_roots,
            multi_bytes.len(),
            num_roots,
            single_bytes.len() * num_roots,
            (single_bytes.len() * num_roots) as f64 / multi_bytes.len() as f64
        );
        assert!(multi_bytes.len() < single_bytes.len() * num_roots);

        // Also test joint-tree batch commitment (1 shared Merkle tree for all R=8 polynomials).
        let evals_list: Vec<Vec<F>> = states.iter().map(|s| s.evals.clone()).collect();
        let (joint_comm, joint_state) =
            commit_batch::<F, E4, Sha512>(&params, evals_list).expect("commit_batch");
        let mut jpt = Transcript::<E4>::new_direct_extension::<F>();
        let joint_proof =
            prove_joint_batch::<F, E4, Sha512>(&params, &mut jpt, &joint_state, weights.clone(), &claims)
                .expect("prove_joint_batch");
        let mut jvt = Transcript::<E4>::new_direct_extension::<F>();
        verify_joint_batch::<F, E4, Sha512, _>(
            &params,
            &mut jvt,
            &joint_comm,
            &claims,
            &joint_proof,
            eval_weights,
        )
        .expect("verify joint_batch");
        let joint_bytes =
            bincode::serde::encode_to_vec(&joint_proof, bincode::config::standard()).unwrap();
        println!(
            "[WHIR joint-tree batch (R={}, blowup=4, t0=135)] joint_batch={} bytes vs {}x single={} bytes ({:.2}x smaller)",
            num_roots,
            joint_bytes.len(),
            num_roots,
            single_bytes.len() * num_roots,
            (single_bytes.len() * num_roots) as f64 / joint_bytes.len() as f64
        );
        assert!(joint_bytes.len() < multi_bytes.len());

        // Tamper with evals_at_point -> must reject.
        let mut bad_proof = multi_proof.clone();
        bad_proof.evals_at_point[0] += E4::one();
        let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            verify_multi_root::<F, E4, Sha512, _>(
                &params,
                &mut vt_bad,
                &comms,
                &claims,
                &bad_proof,
                eval_weights
            )
            .is_err()
        );
    }

    #[test]
    fn whir_prove_verify_and_tamper_rejection() {
        let m0 = 10;
        let params = Parameters::<F, E>::new(m0, 4, 24).expect("params");
        let n = 1usize << m0;
        let evals: Vec<F> = (0..n).map(|i| F::new((i as u64 * 17 + 3) % 997)).collect();
        let (comm, state) = commit::<F, E, Sha512>(&params, evals.clone()).expect("commit");

        let weights: Vec<E> = (0..n)
            .map(|i| E::from_base(F::new((i as u64 * 31 + 7) % 1009)))
            .collect();
        let claim: E = evals
            .iter()
            .zip(&weights)
            .fold(E::zero(), |acc, (&f, &w)| acc + E::from_base(f) * w);

        let mut pt = Transcript::<E>::new_direct_extension::<F>();
        let proof = prove::<F, E, Sha512>(&params, &mut pt, &state, weights.clone(), claim)
            .expect("prove");

        let eval_w0 = |alphas: &[E]| -> Result<Vec<E>, Error> {
            let mut cur = weights.clone();
            for &a in alphas {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(half);
            }
            Ok(cur)
        };

        let mut vt = Transcript::<E>::new_direct_extension::<F>();
        verify::<F, E, Sha512, _>(&params, &mut vt, &comm, claim, &proof, eval_w0)
            .expect("verify valid proof");

        // Tamper with claim -> must reject.
        let mut vt_bad = Transcript::<E>::new_direct_extension::<F>();
        assert!(
            verify::<F, E, Sha512, _>(
                &params,
                &mut vt_bad,
                &comm,
                claim + E::one(),
                &proof,
                |alphas| {
                    let mut cur = weights.clone();
                    for &a in alphas {
                        let half = cur.len() / 2;
                        for i in 0..half {
                            cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                        }
                        cur.truncate(half);
                    }
                    Ok(cur)
                }
            )
            .is_err()
        );

        // Tamper with final_poly -> must reject.
        let mut bad_proof = proof.clone();
        bad_proof.final_poly[0] += E::one();
        let mut vt_bad2 = Transcript::<E>::new_direct_extension::<F>();
        assert!(
            verify::<F, E, Sha512, _>(&params, &mut vt_bad2, &comm, claim, &bad_proof, |alphas| {
                let mut cur = weights.clone();
                for &a in alphas {
                    let half = cur.len() / 2;
                    for i in 0..half {
                        cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                    }
                    cur.truncate(half);
                }
                Ok(cur)
            })
            .is_err()
        );

        // Tamper with a base Merkle opening -> must reject.
        let mut bad_proof3 = proof.clone();
        bad_proof3.base_openings[0].values[0] += F::one();
        let mut vt_bad3 = Transcript::<E>::new_direct_extension::<F>();
        assert!(
            verify::<F, E, Sha512, _>(
                &params,
                &mut vt_bad3,
                &comm,
                claim,
                &bad_proof3,
                |alphas| {
                    let mut cur = weights.clone();
                    for &a in alphas {
                        let half = cur.len() / 2;
                        for i in 0..half {
                            cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                        }
                        cur.truncate(half);
                    }
                    Ok(cur)
                }
            )
            .is_err()
        );
    }

    #[test]
    fn whir_concrete_ntt_matches_reference_dif_fft() {
        for &(m0, blowup) in &[(6usize, 4usize), (8usize, 8usize), (15usize, 4usize)] {
            let params = Parameters::<F, E4>::new(m0, blowup, 16).unwrap();
            let n = 1usize << m0;
            let domain_len = params.domain_len(0);
            let coeffs: Vec<F> = (0..n).map(|i| F::new((i as u64 * 37 + 13) % 997)).collect();
            let ref_out = fft_bit_reversed_base(&coeffs, domain_len, params.domain_root);
            let ntt_out = fft_bit_reversed_ntt(&coeffs, domain_len, params.domain_root);
            assert_eq!(ref_out, ntt_out, "concrete-ntt output must match DIF FFT bit-for-bit");
        }
    }

    #[test]
    fn whir_pow_grinding_fragmented_and_zk() {
        use rand::{SeedableRng, rngs::StdRng};

        // 1. PoW grinding (12 bits for fast unit test).
        let m0 = 10;
        let params_pow = Parameters::<F, E4>::new(m0, 4, 24)
            .unwrap()
            .with_pow_bits(12)
            .unwrap();
        let n = 1usize << m0;
        let evals: Vec<F> = (0..n).map(|i| F::new((i as u64 * 19 + 5) % 997)).collect();
        let (comm, state) = commit::<F, E4, Sha512>(&params_pow, evals.clone()).unwrap();
        let weights: Vec<E4> = (0..n)
            .map(|i| E4::from_base(F::new((i as u64 * 29 + 11) % 1009)))
            .collect();
        let claim: E4 = evals
            .iter()
            .zip(&weights)
            .fold(E4::zero(), |acc, (&f, &w)| acc + E4::from_base(f) * w);

        let mut pt = Transcript::<E4>::new_direct_extension::<F>();
        let proof = prove::<F, E4, Sha512>(&params_pow, &mut pt, &state, weights.clone(), claim)
            .unwrap();
        let mut vt = Transcript::<E4>::new_direct_extension::<F>();
        verify::<F, E4, Sha512, _>(&params_pow, &mut vt, &comm, claim, &proof, |alphas| {
            let mut cur = weights.clone();
            for &a in alphas {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(half);
            }
            Ok(cur)
        })
        .expect("verify PoW proof");

        // Tampered PoW nonce must reject.
        let mut bad_pow = proof.clone();
        bad_pow.pow_nonce = bad_pow.pow_nonce.wrapping_add(1);
        let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            verify::<F, E4, Sha512, _>(&params_pow, &mut vt_bad, &comm, claim, &bad_pow, |_| {
                Ok(vec![])
            })
            .is_err()
        );

        // 2. Fragmented WHIR (Shred-to-Shine 2025-1354 + WHIR): split m0=10 into 4 fragments of m_frag=8.
        let fparams = FragmentedParams::<F, E4>::new(10, 8, 4, 24).unwrap();
        let (fcomm, fstate) = commit_fragmented::<F, E4, Sha512>(&fparams, &evals).unwrap();
        let mut fpt = Transcript::<E4>::new_direct_extension::<F>();
        let fproof =
            prove_fragmented::<F, E4, Sha512>(&fparams, &mut fpt, &fstate, &weights, claim)
                .unwrap();
        let mut fvt = Transcript::<E4>::new_direct_extension::<F>();
        verify_fragmented::<F, E4, Sha512, _>(
            &fparams,
            &mut fvt,
            &fcomm,
            claim,
            &fproof,
            |z_star| {
                let frag_len = 1usize << 8;
                let mut out = Vec::with_capacity(4);
                for chunk in weights.chunks_exact(frag_len) {
                    let mut cur = chunk.to_vec();
                    for &z in z_star {
                        let half = cur.len() / 2;
                        for i in 0..half {
                            cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
                        }
                        cur.truncate(half);
                    }
                    out.push(cur[0]);
                }
                Ok(out)
            },
        )
        .expect("verify fragmented WHIR");

        // 3. Zero-Knowledge WHIR (masked commitment + masked sumcheck/opening).
        let params_zk = Parameters::<F, E4>::new(m0 + 1, 4, 24).unwrap();
        let mut rng = StdRng::seed_from_u64(12345);
        let (zk_comm, zk_state) =
            commit_zk::<F, E4, Sha512, _>(&params_zk, &evals, &mut rng).unwrap();
        let mut zpt = Transcript::<E4>::new_direct_extension::<F>();
        let zk_proof =
            prove_zk::<F, E4, Sha512, _>(&params_zk, &mut zpt, &zk_state, &weights, claim, &mut rng)
                .unwrap();
        let mut zvt = Transcript::<E4>::new_direct_extension::<F>();
        verify_zk::<F, E4, Sha512, _>(&params_zk, &mut zvt, &zk_comm, claim, &zk_proof, |z_pref| {
            let mut cur = weights.clone();
            for &z in z_pref {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(half);
            }
            Ok(cur[0])
        })
        .expect("verify ZK WHIR");
    }

    #[test]
    fn whir_lift_prove_verify_and_tamper_rejection() {
        let total_vars = 14usize;
        let lift_vars = 4usize; // m = 16 interleaved rows of 2^10 elements
        let params = LiftParameters::<F, E4>::new(total_vars, lift_vars, 4, 24).expect("params");
        let n = 1usize << total_vars;
        let row_len = 1usize << (total_vars - lift_vars);
        let evals: Vec<F> = (0..n).map(|i| F::new((i as u64 * 23 + 7) % 997)).collect();
        let (comm, state) = lift_commit::<F, E4, Sha512>(&params, evals.clone()).expect("commit");

        let row_weights: Vec<E4> = (0..row_len)
            .map(|i| E4::from_base(F::new((i as u64 * 41 + 13) % 1009)))
            .collect();
        let row_claims: Vec<E4> = evals
            .chunks_exact(row_len)
            .map(|row| {
                row.iter()
                    .zip(&row_weights)
                    .fold(E4::zero(), |acc, (&f, &w)| acc + w * f)
            })
            .collect();

        let mut pt = Transcript::<E4>::new_direct_extension::<F>();
        let proof = lift_prove::<F, E4, Sha512>(
            &params,
            &mut pt,
            &state,
            row_weights.clone(),
            &row_claims,
        )
        .expect("lift_prove");

        let eval_row_w0 = |alphas: &[E4]| -> Result<Vec<E4>, Error> {
            let mut cur = row_weights.clone();
            for &a in alphas {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(half);
            }
            Ok(cur)
        };

        let mut vt = Transcript::<E4>::new_direct_extension::<F>();
        lift_verify::<F, E4, Sha512, _>(&params, &mut vt, &comm, &row_claims, &proof, eval_row_w0)
            .expect("verify LiftWHIR proof");

        // Tamper with a row claim -> must reject.
        let mut bad_claims = row_claims.clone();
        bad_claims[3] += E4::one();
        let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            lift_verify::<F, E4, Sha512, _>(&params, &mut vt_bad, &comm, &bad_claims, &proof, eval_row_w0)
                .is_err()
        );

        // Tamper with DEEP eval -> must reject at commitment binding.
        let mut bad_proof = proof.clone();
        bad_proof.deep_evals[0] += E4::one();
        let mut vt_bad2 = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            lift_verify::<F, E4, Sha512, _>(&params, &mut vt_bad2, &comm, &row_claims, &bad_proof, eval_row_w0)
                .is_err()
        );
    }

    #[test]
    fn whir_lift_group_and_zk_prove_verify_and_tamper_rejection() {
        use rand::{SeedableRng, rngs::StdRng};

        // 1. Joint-tree group commit + multi-root opening across 2 groups (3 + 2 tables)
        let params = LiftParameters::<F, E4>::new(12, 4, 4, 24).expect("lift params");
        let len = 1usize << params.total_vars;
        let row_len = 1usize << params.inner.num_vars;
        let make_evals = |seed: u64| -> Vec<F> {
            (0..len)
                .map(|i| F::new((i as u64 * (seed * 17 + 3) + seed * 11 + 5) % 997))
                .collect()
        };
        let g1_evals = vec![make_evals(1), make_evals(2), make_evals(3)];
        let g2_evals = vec![make_evals(4), make_evals(5)];
        let (c1, s1) = lift_commit_group::<F, E4, Sha512>(&params, g1_evals).expect("g1");
        let (c2, s2) = lift_commit_group::<F, E4, Sha512>(&params, g2_evals).expect("g2");

        let all_comms: Vec<_> = c1.into_iter().chain(c2).collect();
        let all_states: Vec<&LiftState<F, E4, Sha512>> = s1.iter().chain(s2.iter()).collect();
        let row_w: Vec<E4> = (0..row_len)
            .map(|i| E4::from_base(F::new((i as u64 * 19 + 7) % 1009)))
            .collect();
        let row_claims: Vec<Vec<E4>> = all_states
            .iter()
            .map(|st| {
                (0..params.num_rows)
                    .map(|r| {
                        st.evals[r * row_len..(r + 1) * row_len]
                            .iter()
                            .zip(&row_w)
                            .fold(E4::zero(), |acc, (&a, &w)| acc + w * a)
                    })
                    .collect()
            })
            .collect();

        let mut pt = Transcript::<E4>::new_direct_extension::<F>();
        let proof = lift_prove_multi_root::<F, E4, Sha512>(
            &params,
            &mut pt,
            &all_states,
            row_w.clone(),
            &row_claims,
        )
        .expect("multi-root group prove");
        // 5 tables across 2 groups must collapse to ONLY 2 Merkle multiproofs!
        assert_eq!(proof.column_multiproofs.len(), 2);

        let eval_row_w0 = |alphas: &[E4]| -> Result<Vec<E4>, Error> {
            let mut cur = row_w.clone();
            for &a in alphas {
                let h = cur.len() / 2;
                for i in 0..h {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(h);
            }
            Ok(cur)
        };
        let mut vt = Transcript::<E4>::new_direct_extension::<F>();
        lift_verify_multi_root::<F, E4, Sha512, _>(
            &params,
            &mut vt,
            &all_comms,
            &row_claims,
            &proof,
            eval_row_w0,
        )
        .expect("multi-root group verify");

        // Tamper claim -> reject
        let mut bad_claims = row_claims.clone();
        bad_claims[2][5] += E4::one();
        let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            lift_verify_multi_root::<F, E4, Sha512, _>(
                &params,
                &mut vt_bad,
                &all_comms,
                &bad_claims,
                &proof,
                eval_row_w0,
            )
            .is_err()
        );

        // 2. Zero-knowledge LiftWHIR roundtrip + tamper rejection
        let params_zk = LiftParameters::<F, E4>::new(13, 4, 4, 24).expect("zk lift params");
        let witness = make_evals(9);
        let mut rng = StdRng::seed_from_u64(777);
        let (zk_comm, zk_state) =
            lift_commit_zk::<F, E4, Sha512, _>(&params_zk, &witness, &mut rng).expect("zk commit");
        let half_row = 1usize << (params_zk.inner.num_vars - 1);
        let zk_w: Vec<E4> = (0..half_row)
            .map(|i| E4::from_base(F::new((i as u64 * 29 + 3) % 991)))
            .collect();
        let zk_claims: Vec<E4> = (0..params_zk.num_rows)
            .map(|r| {
                witness[r * half_row..(r + 1) * half_row]
                    .iter()
                    .zip(&zk_w)
                    .fold(E4::zero(), |acc, (&a, &w)| acc + w * a)
            })
            .collect();
        let mut zpt = Transcript::<E4>::new_direct_extension::<F>();
        let zk_proof = lift_prove_zk::<F, E4, Sha512, _>(
            &params_zk,
            &mut zpt,
            &zk_state,
            &zk_w,
            &zk_claims,
            &mut rng,
        )
        .expect("zk prove");
        let mut padded_w = vec![E4::zero(); half_row * 2];
        padded_w[..half_row].copy_from_slice(&zk_w);
        let eval_zk_w0 = |alphas: &[E4]| -> Result<Vec<E4>, Error> {
            let mut cur = padded_w.clone();
            for &a in alphas {
                let h = cur.len() / 2;
                for i in 0..h {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(h);
            }
            Ok(cur)
        };
        let mut zvt = Transcript::<E4>::new_direct_extension::<F>();
        lift_verify_zk::<F, E4, Sha512, _>(
            &params_zk,
            &mut zvt,
            &zk_comm,
            &zk_claims,
            &zk_proof,
            eval_zk_w0,
        )
        .expect("zk verify");

        // Tamper ZK claim -> reject
        let mut bad_zk_claims = zk_claims.clone();
        bad_zk_claims[0] += E4::one();
        let mut zvt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            lift_verify_zk::<F, E4, Sha512, _>(
                &params_zk,
                &mut zvt_bad,
                &zk_comm,
                &bad_zk_claims,
                &zk_proof,
                eval_zk_w0,
            )
            .is_err()
        );

        // 3. VEIL (`2026-683.pdf`) + CFW26 (`2026-391.pdf`) zero-overhead ZK-LiftWHIR
        //    (compact q-query RS tail blinding + fresh 1-row VEIL mask, 0% domain doubling!)
        let params_veil = LiftParameters::<F, E4>::new(14, 4, 4, 24)
            .expect("veil lift params")
            .with_zk_tail(64)
            .expect("veil zk_tail");
        let veil_len = 1usize << 14;
        let veil_row_len = 1usize << params_veil.inner.num_vars;
        let make_veil_evals = |seed: usize| -> Vec<F> {
            (0..veil_len)
                .map(|i| F::new(((i * (13 + seed) + seed * 7 + 1) % 997) as u64))
                .collect()
        };
        let mut vrng = StdRng::seed_from_u64(888);
        let (vcomms, vstates) = lift_commit_group_with_rng::<F, E4, Sha512, _>(
            &params_veil,
            vec![make_veil_evals(1), make_veil_evals(2), make_veil_evals(3)],
            Some(&mut vrng),
        )
        .expect("veil commit group");
        let vw: Vec<E4> = (0..veil_row_len)
            .map(|i| E4::from_base(F::new((i as u64 * 17 + 5) % 991)))
            .collect();
        let vclaims: Vec<Vec<E4>> = vstates
            .iter()
            .map(|st| {
                (0..params_veil.num_rows)
                    .map(|r| {
                        st.evals[r * veil_row_len..(r + 1) * veil_row_len]
                            .iter()
                            .zip(&vw)
                            .fold(E4::zero(), |acc, (&a, &w)| acc + w * a)
                    })
                    .collect()
            })
            .collect();
        let vrefs: Vec<&LiftState<F, E4, Sha512>> = vstates.iter().collect();
        let mut vpt = Transcript::<E4>::new_direct_extension::<F>();
        let vproof = lift_prove_multi_root::<F, E4, Sha512>(
            &params_veil,
            &mut vpt,
            &vrefs,
            vw.clone(),
            &vclaims,
        )
        .expect("veil multi-root prove");
        let eval_vw = |alphas: &[E4]| -> Result<Vec<E4>, Error> {
            let mut cur = vw.clone();
            for &a in alphas {
                let h = cur.len() / 2;
                for i in 0..h {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(h);
            }
            Ok(cur)
        };
        let mut vvt = Transcript::<E4>::new_direct_extension::<F>();
        lift_verify_multi_root::<F, E4, Sha512, _>(
            &params_veil,
            &mut vvt,
            &vcomms,
            &vclaims,
            &vproof,
            eval_vw,
        )
        .expect("veil multi-root verify");
        // Tamper combined_tail -> reject
        let mut bad_vproof = vproof.clone();
        bad_vproof.zk_opening.as_mut().unwrap().combined_tail[0] += E4::one();
        let mut vvt_bad = Transcript::<E4>::new_direct_extension::<F>();
        assert!(
            lift_verify_multi_root::<F, E4, Sha512, _>(
                &params_veil,
                &mut vvt_bad,
                &vcomms,
                &vclaims,
                &bad_vproof,
                eval_vw,
            )
            .is_err()
        );
    }
}
