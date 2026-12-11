//! WHIR (Reed–Solomon Proximity Testing with Super-Fast Verification),
//! Construction 5.1 + Construction 5.5 batching from `refs/2024-1586.pdf`.
//!
//! Operates over a smooth radix-2 subgroup of base field `F` with interactive
//! challenges and folding in an extension field `E: AbstractExtensionField<F>`.
//! The initial committed oracle is stored and hashed in the base field `F`.

use crate::utils::{hash::Hash, merkle_tree::MerkleTree};
use algebra::{AbstractExtensionField, Field, NTTField};
use helper::{FiatShamirTranscript, Transcript};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::marker::PhantomData;

/// Invalid WHIR parameters, prover witness, or rejected proof.
#[derive(Debug, thiserror::Error)]
#[error("WHIR PCS: {0}")]
pub struct Error(pub &'static str);

/// Default per-round folding factor `k` (2^4 = 16-element coset blocks).
pub const DEFAULT_FOLDING_FACTOR: usize = 4;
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
    /// Per-round coset query counts `[t_0, ..., t_{M-1}]`.
    pub queries: Vec<usize>,
    /// Remaining variables `m_M = m_0 - sum(k_i)` sent in the clear.
    pub final_vars: usize,
    /// Primitive `N_0`-th root of unity in `F`, where `N_0 = 2^{m_0} * blowup`.
    pub domain_root: F,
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
        if num_vars == 0
            || blowup < 2
            || !blowup.is_power_of_two()
            || initial_queries == 0
            || folding_factor == 0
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
        let mut queries = Vec::new();
        let mut remaining = num_vars;
        let mut beta = beta0;
        let mut cur_domain_bits = domain_bits as usize;

        while remaining > max_final_vars || folding_factors.is_empty() {
            let k = if remaining > max_final_vars {
                folding_factor.min(remaining - max_final_vars).max(1)
            } else {
                folding_factor.min(remaining)
            };
            if k == 0 || cur_domain_bits < k {
                break;
            }
            // Scale query count proportionally to inverse log-rate:
            // (1 - delta_i)^t_i <= 2^(-beta_i * t_i / 2) matches round 0.
            let t_i = (initial_queries * beta0).div_ceil(beta).max(1);
            folding_factors.push(k);
            queries.push(t_i);
            remaining -= k;
            // Domain halves each round while degree drops by 2^k, so inverse rate
            // grows by 2^(k - 1).
            beta += k.saturating_sub(1);
            cur_domain_bits -= 1;
            if remaining == 0 {
                break;
            }
        }

        Ok(Self {
            num_vars,
            blowup,
            folding_factors,
            queries,
            final_vars: remaining,
            domain_root: root,
            _ext: PhantomData,
        })
    }

    /// Number of WHIR folding rounds `M`.
    pub fn num_rounds(&self) -> usize {
        self.folding_factors.len()
    }

    /// Domain size `|L_i| = N_0 / 2^i` at round `i`.
    pub fn domain_len(&self, round: usize) -> usize {
        (1usize << self.num_vars) * self.blowup >> round
    }

    /// Log2 of domain size at round `i`.
    pub fn domain_bits(&self, round: usize) -> usize {
        self.domain_len(round).ilog2() as usize
    }

    /// Generator `omega_i = omega_0^(2^i)` of domain `L_i`.
    pub fn domain_generator(&self, round: usize) -> F {
        let mut w = self.domain_root;
        for _ in 0..round {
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
    let codeword = fft_bit_reversed_base(&coeffs, domain_len, params.domain_root);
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

    // Lift f_0 evaluations into E for interactive folding.
    let mut f_evals: Vec<E> = state.evals.iter().copied().map(E::from_base).collect();
    let mut sigma = claim;

    // Initial k_0-round sumcheck.
    let k0 = params.folding_factors[0];
    let (initial_sumcheck, mut prev_alphas) =
        prove_sumcheck_rounds(transcript, &mut f_evals, &mut weight_table, &mut sigma, k0, 0);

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

        // Update sigma and weight_table with OOD + STIR query constraints.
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
        });

        prev_alphas = alphas_i;
        prev_ext_codeword = Some(codeword_i);
        prev_ext_tree = Some(tree_i);
    }

    // Final polynomial f_M sent in the clear.
    let final_poly = f_evals;
    transcript.append_message(b"WHIR final poly v1", &final_poly);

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

fn prove_sumcheck_rounds<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    f_evals: &mut Vec<E>,
    w_evals: &mut Vec<E>,
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
) -> (Vec<SumcheckPoly<E>>, Vec<E>) {
    let mut polys = Vec::with_capacity(rounds);
    let mut alphas = Vec::with_capacity(rounds);
    let inv_two = E::one() / (E::one() + E::one());

    for step in 0..rounds {
        let half = f_evals.len() / 2;
        let (h0, h1, h2) = if half >= 4096 {
            (0..half)
                .into_par_iter()
                .map(|i| {
                    let f0 = f_evals[2 * i];
                    let f1 = f_evals[2 * i + 1];
                    let w0 = w_evals[2 * i];
                    let w1 = w_evals[2 * i + 1];
                    let f2 = f1 + f1 - f0;
                    let w2 = w1 + w1 - w0;
                    (f0 * w0, f1 * w1, f2 * w2)
                })
                .reduce(
                    || (E::zero(), E::zero(), E::zero()),
                    |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                )
        } else {
            let mut s0 = E::zero();
            let mut s1 = E::zero();
            let mut s2 = E::zero();
            for i in 0..half {
                let f0 = f_evals[2 * i];
                let f1 = f_evals[2 * i + 1];
                let w0 = w_evals[2 * i];
                let w1 = w_evals[2 * i + 1];
                s0 += f0 * w0;
                s1 += f1 * w1;
                s2 += (f1 + f1 - f0) * (w1 + w1 - w0);
            }
            (s0, s1, s2)
        };

        let c0 = h0;
        let c2 = (h2 - h1 - h1 + h0) * inv_two;
        let c1 = h1 - c0 - c2;
        let poly = SumcheckPoly { c0, c1, c2 };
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
        for base in (0..n).step_by(step) {
            for j in 0..stride {
                let low = values[base + j];
                values[base + stride + j] -= low;
            }
        }
        stride = step;
    }
}

/// Radix-2 decimation-in-frequency FFT over `F`, outputting evaluations in
/// bit-reversed order: `out[bit_rev(j, log N)] = P(omega^j)`.
pub fn fft_bit_reversed_base<F: Field>(coeffs: &[F], domain_len: usize, omega: F) -> Vec<F> {
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    let mut a = vec![F::zero(); domain_len];
    a[..coeffs.len()].copy_from_slice(coeffs);

    let mut len = domain_len;
    while len >= 2 {
        let half = len >> 1;
        let step_root = pow_u64(omega, (domain_len / len) as u64);
        let mut twiddles = Vec::with_capacity(half);
        let mut w = F::one();
        for _ in 0..half {
            twiddles.push(w);
            w *= step_root;
        }
        if domain_len >= 4096 && domain_len / len >= 4 {
            a.par_chunks_exact_mut(len).for_each(|chunk| {
                let (left, right) = chunk.split_at_mut(half);
                for j in 0..half {
                    let u = left[j];
                    let v = right[j];
                    left[j] = u + v;
                    right[j] = (u - v) * twiddles[j];
                }
            });
        } else {
            for chunk in a.chunks_exact_mut(len) {
                let (left, right) = chunk.split_at_mut(half);
                for j in 0..half {
                    let u = left[j];
                    let v = right[j];
                    left[j] = u + v;
                    right[j] = (u - v) * twiddles[j];
                }
            }
        }
        len = half;
    }
    a
}

/// Radix-2 DIF FFT of an extension-field polynomial using base-field twiddles.
pub fn fft_bit_reversed_ext<F, E>(coeffs: &[E], domain_len: usize, omega: F) -> Vec<E>
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    let coords: Vec<Vec<F>> = (0..E::D)
        .map(|d| {
            let mut c = vec![F::zero(); coeffs.len()];
            for (i, v) in coeffs.iter().enumerate() {
                c[i] = v.as_base_slice().get(d).copied().unwrap_or_else(F::zero);
            }
            fft_bit_reversed_base(&c, domain_len, omega)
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
    let bytes = bincode::serde::encode_to_vec(value, bincode::config::standard())
        .expect("WHIR hash serialization");
    let mut hasher = H::new();
    hasher.update_hash_value(&bytes);
    hasher.output_reset()
}

fn hash_base_block<F: Serialize, H: Hash>(
    context: &H::Output,
    round: usize,
    block_idx: usize,
    values: &[F],
) -> H::Output {
    hash_value::<H, _>(&(
        b"HasteBoots WHIR base block v1".as_slice(),
        context,
        round as u64,
        block_idx as u64,
        values,
    ))
}

fn hash_ext_block<E: Serialize, H: Hash>(
    context: &H::Output,
    round: usize,
    block_idx: usize,
    values: &[E],
) -> H::Output {
    hash_value::<H, _>(&(
        b"HasteBoots WHIR ext block v1".as_slice(),
        context,
        round as u64,
        block_idx as u64,
        values,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks, GoldilocksExtension3};
    use num_traits::{One, Zero};
    use sha2::Sha512;

    type F = Goldilocks;
    type E = GoldilocksExtension3;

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
}
