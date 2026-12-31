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
use rand::{CryptoRng, Rng, RngCore, SeedableRng};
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

#[inline]
fn whir_square_n<F, S: Fn(F) -> F>(mut x: F, mut n: usize, square: &S) -> F {
    while n > 0 {
        x = square(x);
        n -= 1;
    }
    x
}

// get_ntt_root(max(bits, 5)) supplies a candidate for order 2^(max(bits, 5)+1).
// In odd characteristic the half-power test alone certifies the exact order.
#[inline]
fn whir_checked_root<F: Copy, S: Fn(F) -> F, T: Fn(F) -> bool>(
    candidate: F,
    bits: usize,
    square: &S,
    is_minus_one: &T,
) -> Option<F> {
    if bits == 0 {
        return None;
    }
    let rounds = if bits < 5 { 6 - bits } else { 1 };
    let root = whir_square_n(candidate, rounds, square);
    let half = whir_square_n(root, bits - 1, square);
    if is_minus_one(half) { Some(root) } else { None }
}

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
    /// Number of BEEP (`refs/2026-2930.pdf`) unbatched DEEP samples folded along sumcheck
    /// (`0` = legacy 1-OOD WHIR / 2-round LiftWHIR; e.g. `5` = zero-MCA BEEP v2 for `E_3`/`E_5`).
    pub beep_samples: usize,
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
        let candidate = F::get_ntt_root(domain_bits.max(5))
            .map_err(|_| Error("unsupported base-field NTT domain"))?;
        let root = whir_checked_root(candidate, domain_bits as usize, &|x| x * x, &|x| x == -F::one())
            .ok_or(Error("domain root does not have exact order N_0"))?;

        let beta0 = blowup.ilog2() as usize;
        let mut folding_factors = Vec::new();
        let mut domain_shifts = Vec::new();
        let mut queries = Vec::new();
        let mut remaining = num_vars;
        let mut beta = beta0;
        let mut cur_domain_bits = domain_bits as usize;

        while remaining > max_final_vars || folding_factors.is_empty() {
            if folding_factors.is_empty() && first_folding == 0 && remaining > max_final_vars {
                folding_factors.push(0);
                domain_shifts.push(0);
                queries.push(initial_queries);
                continue;
            }
            let round_fold = if folding_factors.is_empty() {
                first_folding.max(1)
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
            // Scale query count proportionally to inverse log-rate with a 10% safety margin
            // on higher-beta rounds so even odd-beta schedules (`k0=2 -> beta=2,3,5`) stay
            // strictly above 128-bit classical / PQ-128 target on every round.
            let t_i = if beta == beta0 {
                initial_queries
            } else {
                (initial_queries * beta0 * 11).div_ceil(beta * 10).max(1)
            };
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
            beep_samples: 0,
            _ext: PhantomData,
        })
    }

    /// Construct Shamir-safe ZK WHIR parameters for a `2^{logical_vars}` base-field polynomial.
    ///
    /// Uses compact round-0 folding `k_0 = 2` (`block_size = 4`) and pads to `padded_vars` such
    /// that the random suffix length `R = 2^{padded_vars} - 2^{logical_vars}` satisfies
    /// `R >= initial_queries * 2^{k_0} + 64`, guaranteeing Vandermonde Shamir `q`-query hiding
    /// of ALL opened RS codeword coordinates with zero witness leakage.
    pub fn new_zk(
        logical_vars: usize,
        blowup: usize,
        initial_queries: usize,
        pow_bits: usize,
    ) -> Result<Self, Error> {
        let k0 = 2usize;
        let block_size = 1usize << k0;
        let logical_len = 1usize
            .checked_shl(u32::try_from(logical_vars).map_err(|_| Error("logical_vars overflow"))?)
            .ok_or(Error("logical length overflow"))?;
        let min_randoms = initial_queries
            .checked_mul(block_size)
            .and_then(|v| v.checked_add(64))
            .ok_or(Error("zk random suffix overflow"))?;
        let full_len = logical_len
            .checked_add(min_randoms)
            .and_then(usize::checked_next_power_of_two)
            .ok_or(Error("zk padded length overflow"))?;
        let padded_vars = (full_len.ilog2() as usize).max(logical_vars + 1);
        let mut p = Self::with_first_folding(
            padded_vars,
            blowup,
            initial_queries,
            k0,
            3,
            6,
        )?;
        if pow_bits > 0 {
            p = p.with_pow_bits(pow_bits)?;
        }
        Ok(p)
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

    /// Enable BEEP v2 (`refs/2026-2930.pdf`) `m`-sample unbatched DEEP folding along sumcheck
    /// (`m = 0` disables BEEP; `m >= 2`, e.g. `m = 5`, enables zero-MCA BEEP for `E_3`/`E_5`).
    pub fn with_beep_samples(mut self, beep_samples: usize) -> Result<Self, Error> {
        if beep_samples == 1 || beep_samples > 32 {
            return Err(Error("invalid BEEP DEEP sample count"));
        }
        self.beep_samples = beep_samples;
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
        whir_square_n(self.domain_root, self.total_domain_shift(round), &|x| x * x)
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

/// Prover-side retained state for a committed multilinear polynomial (standalone or joint-tree).
pub struct State<F, H: Hash + Send + Sync> {
    /// Boolean hypercube evaluations of `f_0`, length `2^{m_0}`.
    pub evals: Vec<F>,
    /// Bit-reversed RS codeword over `L_0`, length `N_0 = 2^{m_0} * blowup`.
    pub codeword: Vec<F>,
    /// Merkle tree over `2^{k_0}`-element coset blocks of `codeword` (shared when `group_size > 1`).
    pub tree: Arc<MerkleTree<H>>,
    /// Position of this table inside its joint Merkle tree (`0` for standalone).
    pub group_index: u32,
    /// Number of tables committed in `tree` (`1` for standalone).
    pub group_size: u32,
    /// Public bound commitment root (`tree.root` when standalone, or domain-bound group slot root).
    pub bound_root: H::Output,
    /// Parameter digest bound at commit time.
    pub context: H::Output,
}

impl<F, H: Hash + Send + Sync> State<F, H> {
    /// Public Merkle commitment.
    pub fn commitment(&self) -> Commitment<H::Output> {
        Commitment {
            root: self.bound_root,
        }
    }
}

/// Immutable opening data shared by the round verifier and the Merkle workers.
struct RoundTables<'a, F, O> {
    extension_context: &'a O,
    context: &'a O,
    groups: &'a [(O, Vec<usize>)],
    columns: &'a [Vec<Vec<F>>],
    paths: &'a [MerkleMultiProof<O>],
    heights: &'a [usize],
    lifted: bool,
}

fn check_table_counts<F>(
    columns: &[Vec<Vec<F>>],
    lifted: bool,
    members: &[usize],
    count: usize,
) -> Result<(), Error> {
    let mut j = 0;
    while j < members.len() {
        let t = members[j];
        let blocks = &columns[t];
        if blocks.len() != count {
            return Err(Error(if lifted {
                "unexpected LiftWHIR multi-root column count"
            } else {
                "unexpected shared multi-root base block count"
            }));
        }
        j += 1;
    }
    Ok(())
}

fn join_table_blocks<F: Copy>(
    columns: &[Vec<Vec<F>>],
    heights: &[usize],
    lifted: bool,
    members: &[usize],
    position: usize,
    width: usize,
    mut flat: Vec<F>,
) -> Result<Vec<F>, Error> {
    flat.clear();
    let mut j = 0;
    while j < members.len() {
        let t = members[j];
        let blocks = &columns[t];
        let block = &blocks[position];
        if lifted {
            let expected = match heights[t].checked_mul(width) {
                Some(n) => n,
                None => return Err(Error("LiftWHIR column block size overflow")),
            };
            if expected != block.len() {
                return Err(Error("unexpected LiftWHIR multi-root column block size"));
            }
        } else if block.len() != width {
            return Err(Error("unexpected shared multi-root base block size"));
        }
        flat.extend_from_slice(block);
        j += 1;
    }
    Ok(flat)
}

fn hash_table_block<F: Serialize, H: Hash>(
    lifted: bool,
    context: &H::Output,
    block_idx: usize,
    size: usize,
    values: &[F],
) -> H::Output {
    if lifted {
        hash_lift_column_leaf::<F, H>(context, block_idx, values)
    } else if size == 1 {
        hash_base_block::<F, H>(context, 0, block_idx, values)
    } else {
        hash_value_fixed::<H, _>(&(b"WHG1", context, block_idx as u64, values))
    }
}

fn table_hashes<F: Copy + Serialize, H: Hash>(
    context: &H::Output,
    columns: &[Vec<Vec<F>>],
    heights: &[usize],
    lifted: bool,
    indices: &[usize],
    width: usize,
    members: &[usize],
) -> Result<Vec<H::Output>, Error> {
    check_table_counts(columns, lifted, members, indices.len())?;
    let mut hashes = Vec::with_capacity(indices.len());
    let mut flat = Vec::new();
    let mut u = 0;
    while u < indices.len() {
        flat = join_table_blocks(columns, heights, lifted, members, u, width, flat)?;
        hashes.push(hash_table_block::<F, H>(
            lifted,
            context,
            indices[u],
            members.len(),
            &flat,
        ));
        u += 1;
    }
    Ok(hashes)
}

fn verify_table_group<F: Copy + Serialize, H: Hash + Send + Sync>(
    tables: &RoundTables<'_, F, H::Output>,
    indices: &[usize],
    depth: usize,
    width: usize,
    group: usize,
) -> Result<(), Error> {
    let (root, members) = &tables.groups[group];
    let hashes = table_hashes::<F, H>(
        tables.context,
        tables.columns,
        tables.heights,
        tables.lifted,
        indices,
        width,
        members,
    )?;
    if !MerkleTree::<H>::check_multi(root, depth, indices, &hashes, &tables.paths[group]) {
        return Err(Error(if tables.lifted {
            "invalid LiftWHIR multi-root Merkle multiproof"
        } else {
            "invalid shared multi-root round-0 Merkle multiproof"
        }));
    }
    Ok(())
}

fn verify_table_paths<F: NTTField + Serialize, H: Hash + Send + Sync>(
    tables: &RoundTables<'_, F, H::Output>,
    indices: &[usize],
    depth: usize,
    width: usize,
) -> Result<(), Error> {
    (0..tables.groups.len()).into_par_iter().try_for_each(|g| {
        verify_table_group::<F, H>(tables, indices, depth, width, g)
    })
}

fn verify_table_roots<H: Hash>(
    lifted: bool,
    context: &H::Output,
    commitments: &[Commitment<H::Output>],
    tree_roots: &[H::Output],
    slots: &[u32],
    counts: &[u32],
    mismatch: Error,
) -> Result<Vec<H::Output>, Error> {
    let mut roots = Vec::with_capacity(commitments.len());
    let mut i = 0;
    while i < commitments.len() {
        let tree = &tree_roots[i];
        let expected = if lifted {
            compute_lift_bound_root_for::<H>(context, tree, slots[i], counts[i])
        } else {
            compute_plain_bound_root_for::<H>(context, tree, slots[i], counts[i])
        };
        let root = commitments[i].root;
        if expected != root {
            return Err(mismatch);
        }
        roots.push(root);
        i += 1;
    }
    Ok(roots)
}

fn compute_plain_bound_root_for<H: Hash>(
    context: &H::Output,
    tree_root: &H::Output,
    group_index: u32,
    group_size: u32,
) -> H::Output {
    if group_size == 1 && group_index == 0 {
        *tree_root
    } else {
        hash_value_fixed::<H, _>(&(
            b"HasteBoots WHIR group bound root v1".as_slice(),
            context,
            tree_root,
            group_index,
            group_size,
        ))
    }
}

fn hash_plain_group_leaf<F: Field + Serialize, H: Hash>(
    context: &H::Output,
    block_idx: usize,
    blocks: &[&[F]],
) -> H::Output {
    if blocks.len() == 1 {
        return hash_base_block::<F, H>(context, 0, block_idx, blocks[0]);
    }
    let total_elems: usize = blocks.iter().map(|b| b.len()).sum();
    let cfg = bincode::config::standard().with_fixed_int_encoding();
    if let Some(wire_bytes) = F::FIXED_LE_BYTES {
        let elem_bytes = std::mem::size_of::<F>();
        let mut buf = bincode::serde::encode_to_vec(
            &(b"WHG1", context, block_idx as u64, total_elems as u64),
            cfg,
        )
        .expect("WHIR group leaf header serialization");
        buf.reserve(total_elems * elem_bytes);
        for b in blocks {
            buf.extend_from_slice(wire_bytes(b));
        }
        let mut h = H::new();
        h.update_hash_value(&buf);
        return h.output_reset();
    }
    let mut flat = Vec::with_capacity(total_elems);
    for b in blocks {
        flat.extend_from_slice(b);
    }
    hash_value_fixed::<H, _>(&(b"WHG1", context, block_idx as u64, flat))
}

fn hash_plain_group_leaves_8x<F: NTTField + Serialize, H: Hash + Send + Sync>(
    context: &H::Output,
    codewords: &[Vec<F>],
    block_size: usize,
    num_blocks: usize,
) -> Vec<H::Output> {
    if codewords.len() == 1 {
        return (0..num_blocks)
            .into_par_iter()
            .map(|block_idx| {
                let start = block_idx * block_size;
                hash_base_block::<F, H>(context, 0, block_idx, &codewords[0][start..start + block_size])
            })
            .collect();
    }
    let flat_elems = codewords.len() * block_size;
    if let Some(wire_bytes) = F::FIXED_LE_BYTES.filter(|_| num_blocks >= 8 && num_blocks % 8 == 0) {
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        let elem_bytes = std::mem::size_of::<F>();
        let block_bytes = block_size * elem_bytes;
        let header_template = bincode::serde::encode_to_vec(
            &(b"WHG1", context, 0u64, flat_elems as u64),
            cfg,
        )
        .expect("WHIR group leaf header serialization");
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
                        bufs[lane][block_idx_off..block_idx_off + 8]
                            .copy_from_slice(&(block_idx as u64).to_le_bytes());
                    }
                    let mut pos = header_len;
                    for cw in codewords {
                        for lane in 0..8 {
                            let start = (group_idx * 8 + lane) * block_size;
                            let src = wire_bytes(&cw[start..start + block_size]);
                            bufs[lane][pos..pos + block_bytes].copy_from_slice(src);
                        }
                        pos += block_bytes;
                    }
                    let refs: [&[u8]; 8] =
                        std::array::from_fn(|lane| &bufs[lane][..total_bytes]);
                    dst.copy_from_slice(&H::hash_8x(refs));
                },
            );
        return out;
    }
    (0..num_blocks)
        .into_par_iter()
        .map(|block_idx| {
            let start = block_idx * block_size;
            let blocks: Vec<&[F]> = codewords
                .iter()
                .map(|cw| &cw[start..start + block_size])
                .collect();
            hash_plain_group_leaf::<F, H>(context, block_idx, &blocks)
        })
        .collect()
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

/// Plain WHIR hashes and opens slices of this same buffer. Lazy FFT words
/// must have a unique encoding before either operation observes them.
fn canonical_codeword<F: Field>(mut words: Vec<F>) -> Vec<F> {
    if words.len() >= 1 << 16 {
        words
            .par_chunks_mut(4096)
            .for_each(algebra::canonicalize_chunk);
    } else {
        algebra::canonicalize_chunk(&mut words);
    }
    words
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
    let codeword =
        canonical_codeword(fft_bit_reversed_ntt(&coeffs, domain_len, params.domain_root));
    let k0 = params.folding_factors[0];
    let block_size = 1usize << k0;
    let leaves = hash_base_blocks_8x::<F, H>(&context, 0, &codeword, block_size);
    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    let root = tree.root;
    Ok((
        Commitment { root },
        State {
            evals,
            codeword,
            tree: Arc::new(tree),
            group_index: 0,
            group_size: 1,
            bound_root: root,
            context,
        },
    ))
}

/// Commit `G` plain-WHIR multilinear polynomials sharing `params` into ONE joint Merkle tree
/// (eliminating `G - 1` separate Merkle multiproofs in `prove_shared_multi_root`).
pub fn commit_group<F, E, H>(
    params: &Parameters<F, E>,
    evals_list: Vec<Vec<F>>,
) -> Result<(Vec<Commitment<H::Output>>, Vec<State<F, H>>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let group_size = evals_list.len();
    if group_size == 0 {
        return Err(Error("empty WHIR group commit"));
    }
    if group_size == 1 {
        let evals = evals_list.into_iter().next().unwrap();
        let (c, s) = commit::<F, E, H>(params, evals)?;
        return Ok((vec![c], vec![s]));
    }
    let expected_len = 1usize << params.num_vars;
    for evals in &evals_list {
        if evals.len() != expected_len {
            return Err(Error("WHIR group evaluation length mismatch"));
        }
    }
    let context = params.context::<H>();
    let domain_len = params.domain_len(0);
    let domain_root = params.domain_root;
    let codewords: Vec<Vec<F>> = evals_list
        .par_iter()
        .map(|evals| {
            let mut coeffs = evals.clone();
            evals_to_monomial_coeffs_serial(&mut coeffs);
            canonical_codeword(fft_bit_reversed_ntt_serial_from_coeffs(
                &coeffs, domain_len, domain_root,
            ))
        })
        .collect();
    let k0 = params.folding_factors[0];
    let block_size = 1usize << k0;
    let num_blocks = domain_len / block_size;
    let leaves =
        hash_plain_group_leaves_8x::<F, H>(&context, &codewords, block_size, num_blocks);
    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    let tree_root = tree.root;
    let shared_tree = Arc::new(tree);

    let mut comms = Vec::with_capacity(group_size);
    let mut states = Vec::with_capacity(group_size);
    for (g, (evals, codeword)) in evals_list.into_iter().zip(codewords).enumerate() {
        let bound_root = compute_plain_bound_root_for::<H>(
            &context,
            &tree_root,
            g as u32,
            group_size as u32,
        );
        comms.push(Commitment { root: bound_root });
        states.push(State {
            evals,
            codeword,
            tree: Arc::clone(&shared_tree),
            group_index: g as u32,
            group_size: group_size as u32,
            bound_root,
            context,
        });
    }
    Ok((comms, states))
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
        let leaves_i = hash_ext_blocks_8x::<E, H>(&context, round, &codeword_i, block_size_i);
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
        verify_sumcheck_in_place(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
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

        let alphas_i = verify_sumcheck_in_place(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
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
                    E::sumcheck_quad_pairs(
                        &f_evals[2 * start..2 * end],
                        &w_evals[2 * start..2 * end],
                    )
                })
                .reduce(|| (E::zero(), E::zero()), |a, b| (a.0 + b.0, a.1 + b.1))
        } else {
            E::sumcheck_quad_pairs(&f_evals[..2 * half], &w_evals[..2 * half])
        };

        let poly = projective_sumcheck_poly(*sigma, h0, c2);
        // The same three field values must give the same challenge bytes.
        let poly = SumcheckPoly {
            c0: poly.c0.canonicalized(),
            c1: poly.c1.canonicalized(),
            c2: poly.c2.canonicalized(),
        };
        debug_assert_eq!(poly.boolean_sum(), *sigma);

        transcript.append_message(
            b"WHIR sumcheck poly v1",
            &(whir_round as u64, step as u64, &poly),
        );
        let alpha = transcript.get_challenge(b"WHIR sumcheck alpha v1");
        *sigma = poly.eval(alpha);

        // Fold f_evals and w_evals in place (using AVX-512 8-wide linear fold when large).
        if half >= 4096 {
            let mut next_f = vec![E::zero(); half];
            let mut next_w = vec![E::zero(); half];
            rayon::join(
                || {
                    next_f
                        .par_chunks_mut(2048)
                        .zip(f_evals.par_chunks(4096))
                        .for_each(|(dst, src)| E::fold_pairs_linear(dst, src, alpha));
                },
                || {
                    next_w
                        .par_chunks_mut(2048)
                        .zip(w_evals.par_chunks(4096))
                        .for_each(|(dst, src)| E::fold_pairs_linear(dst, src, alpha));
                },
            );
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

fn eval_multilinear_even_at_pow<E: Field>(evals: &[E], z_sq: E, half_m: usize) -> E {
    let half = evals.len() / 2;
    debug_assert_eq!(half, 1usize << half_m);
    if half_m == 0 {
        return evals[0];
    }
    let mut cur: Vec<E> = if half >= 4096 {
        let q = half / 2;
        (0..q)
            .into_par_iter()
            .map(|i| {
                let a = evals[4 * i];
                a + z_sq * (evals[4 * i + 2] - a)
            })
            .collect()
    } else {
        let q = half / 2;
        let mut v = Vec::with_capacity(q);
        for i in 0..q {
            let a = evals[4 * i];
            v.push(a + z_sq * (evals[4 * i + 2] - a));
        }
        v
    };
    let mut z_pow = z_sq * z_sq;
    for _ in 1..half_m {
        let h = cur.len() / 2;
        if h >= 4096 {
            let zp = z_pow;
            cur = (0..h)
                .into_par_iter()
                .map(|i| {
                    let a = cur[2 * i];
                    a + zp * (cur[2 * i + 1] - a)
                })
                .collect();
        } else {
            for i in 0..h {
                cur[i] = cur[2 * i] + z_pow * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(h);
        }
        z_pow *= z_pow;
    }
    cur[0]
}

/// Fold `rounds` sumcheck steps while simultaneously propagating `m` unbatched BEEP DEEP claims
/// (`refs/2026-2930.pdf` Construction 4.3/4.4). When `beep_zs` is empty, behaves identically to
/// `prove_sumcheck_rounds`.
#[allow(clippy::type_complexity)]
fn prove_sumcheck_rounds_beep<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    f_evals: &mut Vec<E>,
    w_evals: &mut Vec<E>,
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
    beep_zs: &[E],
    beep_evals: &[E],
) -> (Vec<SumcheckPoly<E>>, Vec<E>, Vec<Vec<E>>, Vec<E>, Vec<E>) {
    if beep_zs.is_empty() {
        let (polys, alphas) =
            prove_sumcheck_rounds(transcript, f_evals, w_evals, sigma, rounds, whir_round);
        return (polys, alphas, Vec::new(), Vec::new(), Vec::new());
    }
    let m = beep_zs.len();
    debug_assert_eq!(beep_evals.len(), m);
    let mut cur_zs = beep_zs.to_vec();
    let mut cur_bs = beep_evals.to_vec();
    let mut polys = Vec::with_capacity(rounds);
    let mut alphas = Vec::with_capacity(rounds);
    let mut beep_fold_halves = Vec::with_capacity(rounds);

    for step in 0..rounds {
        let half = f_evals.len() / 2;
        let half_m = half.ilog2() as usize;
        let b_even: Vec<E> = (0..m)
            .map(|t| eval_multilinear_even_at_pow(f_evals, cur_zs[t] * cur_zs[t], half_m).canonicalized())
            .collect();
        transcript.append_message(
            b"BEEP fold even evals v1",
            &(whir_round as u64, step as u64, &b_even),
        );

        let (h0, c2) = if half >= 4096 {
            let chunk = 4096usize;
            let num_chunks = half.div_ceil(chunk);
            (0..num_chunks)
                .into_par_iter()
                .map(|ch| {
                    let start = ch * chunk;
                    let end = (start + chunk).min(half);
                    E::sumcheck_quad_pairs(
                        &f_evals[2 * start..2 * end],
                        &w_evals[2 * start..2 * end],
                    )
                })
                .reduce(|| (E::zero(), E::zero()), |a, b| (a.0 + b.0, a.1 + b.1))
        } else {
            E::sumcheck_quad_pairs(&f_evals[..2 * half], &w_evals[..2 * half])
        };

        let poly = projective_sumcheck_poly(*sigma, h0, c2);
        let poly = SumcheckPoly {
            c0: poly.c0.canonicalized(),
            c1: poly.c1.canonicalized(),
            c2: poly.c2.canonicalized(),
        };
        debug_assert_eq!(poly.boolean_sum(), *sigma);

        transcript.append_message(
            b"WHIR sumcheck poly v1",
            &(whir_round as u64, step as u64, &poly),
        );
        let alpha = transcript.get_challenge(b"WHIR sumcheck alpha v1");
        *sigma = poly.eval(alpha);

        for t in 0..m {
            let z = cur_zs[t];
            let be = b_even[t];
            let bo = if !z.is_zero() {
                (cur_bs[t] - (E::one() - z) * be) / z
            } else {
                // `z == 0` -> derive `b_odd` directly on prover side (occurs with prob `1/|E|`)
                let mut odd = Vec::with_capacity(half);
                for i in 0..half {
                    odd.push(f_evals[2 * i + 1]);
                }
                eval_multilinear_at_pow(&odd, E::zero(), half_m)
            };
            cur_bs[t] = be + alpha * (bo - be);
            cur_zs[t] = z * z;
        }

        if half >= 4096 {
            let mut next_f = vec![E::zero(); half];
            let mut next_w = vec![E::zero(); half];
            rayon::join(
                || {
                    next_f
                        .par_chunks_mut(2048)
                        .zip(f_evals.par_chunks(4096))
                        .for_each(|(dst, src)| E::fold_pairs_linear(dst, src, alpha));
                },
                || {
                    next_w
                        .par_chunks_mut(2048)
                        .zip(w_evals.par_chunks(4096))
                        .for_each(|(dst, src)| E::fold_pairs_linear(dst, src, alpha));
                },
            );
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

        beep_fold_halves.push(b_even);
        polys.push(poly);
        alphas.push(alpha);
    }

    (polys, alphas, beep_fold_halves, cur_zs, cur_bs)
}

// Share the count check and the pairing of each intermediate proof
// with its one-based WHIR round and folding factor in both verifiers.
#[inline(always)]
fn visit_whir_rounds<R, Fail, P, D, S>(
    rounds: &[R],
    factors: &[usize],
    beep_samples: usize,
    params: &P,
    context: &D,
    visit: &mut impl FnMut(usize, &R, usize, usize, &[R], &P, &D, S) -> Result<S, Fail>,
    mut state: S,
    mismatch: Fail,
) -> Result<S, Fail> {
    if factors.is_empty() || rounds.len() != factors.len() - 1 {
        return Err(mismatch);
    }
    for (idx, rp) in rounds.iter().enumerate() {
        let round = idx + 1;
        state = visit(
            round, rp, factors[round], beep_samples, rounds, params, context, state,
        )?;
    }
    Ok(state)
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn verify_sumcheck_rounds_beep<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    polys: &[SumcheckPoly<E>],
    beep_fold_halves: &[Vec<E>],
    sigma: E,
    rounds: usize,
    whir_round: usize,
    beep_samples: usize,
    beep_zs: &[E],
    beep_evals: &[E],
) -> Result<((Vec<E>, E), Vec<E>, Vec<E>), Error> {
    if beep_samples == 0 || beep_zs.is_empty() {
        if !beep_fold_halves.is_empty() {
            return Err(Error("unexpected BEEP fold halves when BEEP disabled"));
        }
        let batch = verify_sumcheck_rounds(transcript, polys, sigma, rounds, whir_round)?;
        return Ok((batch, Vec::new(), Vec::new()));
    }
    let mut sigma = sigma;
    let m = beep_zs.len();
    if polys.len() != rounds || beep_fold_halves.len() != rounds || beep_evals.len() != m {
        return Err(Error("unexpected BEEP sumcheck round or sample count"));
    }
    let mut cur_zs = beep_zs.to_vec();
    let mut cur_bs = beep_evals.to_vec();
    let mut alphas = Vec::with_capacity(rounds);

    for step in 0..rounds {
        let b_even = &beep_fold_halves[step];
        if b_even.len() != m {
            return Err(Error("unexpected BEEP even-half evaluation length"));
        }
        transcript.append_message(
            b"BEEP fold even evals v1",
            &(whir_round as u64, step as u64, b_even),
        );
        let poly = &polys[step];
        if poly.boolean_sum() != sigma {
            return Err(Error("sumcheck round check failed"));
        }
        transcript.append_message(
            b"WHIR sumcheck poly v1",
            &(whir_round as u64, step as u64, poly),
        );
        let alpha = transcript.get_challenge(b"WHIR sumcheck alpha v1");
        sigma = poly.eval(alpha);
        for t in 0..m {
            let z = cur_zs[t];
            let be = b_even[t];
            if z.is_zero() {
                return Err(Error("degenerate zero BEEP DEEP point"));
            }
            let bo = (cur_bs[t] - (E::one() - z) * be) / z;
            cur_bs[t] = be + alpha * (bo - be);
            cur_zs[t] = z * z;
        }
        alphas.push(alpha);
    }
    Ok(((alphas, sigma), cur_zs, cur_bs))
}

fn verify_sumcheck_in_place<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    polys: &[SumcheckPoly<E>],
    sigma: &mut E,
    rounds: usize,
    whir_round: usize,
) -> Result<Vec<E>, Error> {
    let (alphas, next) =
        verify_sumcheck_rounds(transcript, polys, *sigma, rounds, whir_round)?;
    *sigma = next;
    Ok(alphas)
}

fn verify_sumcheck_rounds<E: Field + Serialize>(
    transcript: &mut Transcript<E>,
    polys: &[SumcheckPoly<E>],
    mut sigma: E,
    rounds: usize,
    whir_round: usize,
) -> Result<(Vec<E>, E), Error> {
    if polys.len() != rounds {
        return Err(Error("unexpected sumcheck round count"));
    }
    let mut alphas = Vec::with_capacity(rounds);
    for (step, poly) in polys.iter().enumerate() {
        if poly.boolean_sum() != sigma {
            return Err(Error("sumcheck round check failed"));
        }
        transcript.append_message(
            b"WHIR sumcheck poly v1",
            &(whir_round as u64, step as u64, poly),
        );
        let alpha = transcript.get_challenge(b"WHIR sumcheck alpha v1");
        sigma = poly.eval(alpha);
        alphas.push(alpha);
    }
    Ok((alphas, sigma))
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
    let mut cur = if evals.len() >= 4096 {
        let half = evals.len() / 2;
        let mut next = vec![E::zero(); half];
        next.par_iter_mut().enumerate().for_each(|(i, dst)| {
            let a = evals[2 * i];
            *dst = a + z * (evals[2 * i + 1] - a);
        });
        next
    } else {
        let mut v = evals.to_vec();
        let half = v.len() / 2;
        for i in 0..half {
            v[i] = v[2 * i] + z * (v[2 * i + 1] - v[2 * i]);
        }
        v.truncate(half);
        v
    };
    let mut z_pow = z * z;
    for _ in 1..m {
        let half = cur.len() / 2;
        if half >= 4096 {
            let mut next = vec![E::zero(); half];
            let zp = z_pow;
            next.par_iter_mut().enumerate().for_each(|(i, dst)| {
                let a = cur[2 * i];
                *dst = a + zp * (cur[2 * i + 1] - a);
            });
            cur = next;
        } else {
            for i in 0..half {
                cur[i] = cur[2 * i] + z_pow * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(half);
        }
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
/// Build the multilinear equality table for `(z, z^2, ..., z^{2^{m-1}})`, matching
/// `eval_multilinear_at_pow_base` and `add_pow_eq_table` bit-for-bit.
pub fn build_pow_eq_table<E: Field>(z: E, m: usize) -> Vec<E> {
    if m == 0 {
        return vec![E::one()];
    }
    let mut pows = Vec::with_capacity(m);
    let mut cur = z;
    for _ in 0..m {
        pows.push(cur);
        cur *= cur;
    }
    let build_small = |ps: &[E]| -> Vec<E> {
        let mut b = vec![E::zero(); 1usize << ps.len()];
        b[0] = E::one();
        let mut sz = 1usize;
        for &p in ps.iter().rev() {
            let one_minus_p = E::one() - p;
            for i in (0..sz).rev() {
                let v = b[i];
                b[2 * i] = v * one_minus_p;
                b[2 * i + 1] = v * p;
            }
            sz *= 2;
        }
        b
    };
    if m < 12 {
        return build_small(&pows);
    }
    let lo_m = m / 2;
    let lo_tbl = build_small(&pows[..lo_m]);
    let hi_tbl = build_small(&pows[lo_m..]);
    let lo_len = lo_tbl.len();
    let mut buf = vec![E::zero(); 1usize << m];
    buf.par_chunks_exact_mut(lo_len)
        .zip(hi_tbl.par_iter())
        .for_each(|(dst, &h)| {
            for (d, &l) in dst.iter_mut().zip(&lo_tbl) {
                *d = h * l;
            }
        });
    buf
}

/// Add `scale * eq((z, z^2, ..., z^{2^{m-1}}), .)` into `dst`.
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
    fold_whir_block(block, block_idx, domain_bits, omega, alphas, inv_two)
}

fn fold_whir_block<F: Field, E: AbstractExtensionField<F>>(
    block: &[E],
    block_idx: usize,
    domain_bits: usize,
    omega: F,
    alphas: &[E],
    inv_two: E,
) -> E {
    let k = alphas.len();
    let mut cur = block.to_vec();
    let mut cur_omega = omega;
    let mut cur_bits = domain_bits;

    let mut step = 0;
    while step < k {
        let alpha = alphas[step];
        let rem = k - step;
        let half = 1usize << (rem - 1);
        let cur_len = 1usize << cur_bits;
        let mut j = 0;
        while j < half {
            let global_left_idx = (block_idx << rem) | (2 * j);
            let exp = bit_reverse_index(global_left_idx, cur_bits);
            // x = cur_omega^exp, so x^{-1} = cur_omega^{(cur_len - exp) mod cur_len}.
            let inv_exp = (cur_len - exp) & (cur_len - 1);
            let x_inv = E::from_base(pow_u64(cur_omega, inv_exp as u64));
            let a = cur[2 * j];
            let b = cur[2 * j + 1];
            cur[j] = ((a + b) + alpha * (a - b) * x_inv) * inv_two;
            j += 1;
        }
        cur_omega *= cur_omega;
        cur_bits -= 1;
        step += 1;
    }
    cur[0]
}

#[inline(always)]
fn visit_monomial_stages<P: FnMut(usize, usize)>(n: usize, visit: &mut P) {
    let mut stride = 1usize;
    while stride < n {
        let step = stride + stride;
        visit(stride, step);
        stride = step;
    }
}

/// In-place fast Möbius transform: converts Boolean hypercube evaluations
/// `f(b_1, ..., b_m)` (bit 0 = `b_1`) to multilinear monomial coefficients.
pub fn evals_to_monomial_coeffs<F: Field>(values: &mut [F]) {
    let n = values.len();
    debug_assert!(n.is_power_of_two());
    visit_monomial_stages(n, &mut |stride, step| {
        if n >= 8192 && n / step >= 4 {
            values.par_chunks_exact_mut(step).for_each(|chunk| {
                let (lo, hi) = chunk.split_at_mut(stride);
                F::sub_assign_slice(hi, lo);
            });
        } else if stride >= 4096 {
            for chunk in values.chunks_exact_mut(step) {
                let (lo, hi) = chunk.split_at_mut(stride);
                lo.par_chunks_mut(2048)
                    .zip(hi.par_chunks_mut(2048))
                    .for_each(|(l, h)| {
                        F::sub_assign_slice(h, l);
                    });
            }
        } else {
            for chunk in values.chunks_exact_mut(step) {
                let (lo, hi) = chunk.split_at_mut(stride);
                F::sub_assign_slice(hi, lo);
            }
        }
    });
}

#[inline]
fn dif_powers<F: Copy, M: Fn(F, F) -> F>(count: usize, omega: F, one: F, mul: &M) -> Vec<F> {
    let mut tw = Vec::with_capacity(count);
    let mut w = one;
    while tw.len() < count {
        tw.push(w);
        w = mul(w, omega);
    }
    tw
}

#[inline(always)]
fn dif_lanes<F: Copy, B: Fn(F, F, F) -> (F, F)>(
    left: &mut [F],
    right: &mut [F],
    twiddles: &[F],
    base: usize,
    stride: usize,
    butterfly: &B,
) {
    let mut j = 0;
    while j < left.len() {
        let tw = twiddles[(base + j) * stride];
        let (sum, diff) = butterfly(left[j], right[j], tw);
        left[j] = sum;
        right[j] = diff;
        j += 1;
    }
}

#[inline(always)]
fn visit_dif_stages<P: FnMut(usize, usize, usize)>(mut len: usize, visit: &mut P) {
    let mut stride = 1usize;
    while len >= 2 {
        let half = len / 2;
        visit(len, half, stride);
        len = half;
        stride += stride;
    }
}

// The stage stride equals the number of complete chunks in the array.
#[inline]
fn dif_partition(size: usize, half: usize, stride: usize) -> (bool, usize) {
    if size >= 4096 && stride >= 4 {
        (true, half)
    } else if half >= 4096 {
        (false, 2048)
    } else {
        (false, half)
    }
}

#[inline]
fn dif_block_offset(block: usize, width: usize) -> usize {
    block * width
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

    let twiddles = precompute_dif_twiddles(domain_len, omega);
    let butterfly = |u: F, v: F, tw: F| (u + v, (u - v) * tw);
    visit_dif_stages(domain_len, &mut |len, half, stride| {
        let (parallel_chunks, width) = dif_partition(domain_len, half, stride);
        if parallel_chunks {
            a.par_chunks_exact_mut(len).for_each(|chunk| {
                let (left, right) = chunk.split_at_mut(half);
                dif_lanes(left, right, &twiddles, 0, stride, &butterfly);
            });
        } else if width < half {
            for chunk in a.chunks_exact_mut(len) {
                let (left, right) = chunk.split_at_mut(half);
                left.par_chunks_mut(width)
                    .zip(right.par_chunks_mut(width))
                    .enumerate()
                    .for_each(|(blk, (l_blk, r_blk))| {
                        let base = dif_block_offset(blk, width);
                        dif_lanes(l_blk, r_blk, &twiddles, base, stride, &butterfly);
                    });
            }
        } else {
            for chunk in a.chunks_exact_mut(len) {
                let (left, right) = chunk.split_at_mut(half);
                dif_lanes(left, right, &twiddles, 0, stride, &butterfly);
            }
        }
    });
    algebra::canonicalize_chunk(&mut a);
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

/// Serial in-place fast Möbius transform (uses AVX-512 `sub_assign_slice` on Goldilocks).
#[inline]
pub(crate) fn evals_to_monomial_coeffs_serial<F: Field>(values: &mut [F]) {
    let n = values.len();
    debug_assert!(n.is_power_of_two());
    visit_monomial_stages(n, &mut |stride, step| {
        for chunk in values.chunks_exact_mut(step) {
            let (lo, hi) = chunk.split_at_mut(stride);
            F::sub_assign_slice(hi, lo);
        }
    });
}

/// Zero-overflow integer Möbius transform for `u8`-valued (`0..255`) Boolean hypercube tables:
/// For `n <= 2^{24}`, every intermediate and final Möbius coefficient satisfies
/// `|c_S| <= 255 * 2^{23} = 2,139,095,040 < i32::MAX`, so ALL <= 24 Möbius butterfly layers
/// run in packed AVX-512 signed `i32` with ZERO modular reductions!
#[inline]
pub(crate) fn evals_u8_to_monomial_coeffs_i32(src_u8: &[u8], n: usize) -> Vec<i32> {
    debug_assert!(n.is_power_of_two() && n <= (1usize << 24));
    let active = src_u8.len().min(n);
    let mut buf = vec![0i32; n];
    for (d, &b) in buf[..active].iter_mut().zip(&src_u8[..active]) {
        *d = b as i32;
    }
    visit_monomial_stages(n, &mut |stride, step| {
        for chunk in buf.chunks_exact_mut(step) {
            let (lo, hi) = chunk.split_at_mut(stride);
            for (h, &l) in hi.iter_mut().zip(lo.iter()) {
                *h -= l;
            }
        }
    });
    buf
}

pub(crate) fn evals_u8_to_monomial_coeffs_fast<F: Field>(
    src_u8: &[u8],
    dst: &mut [F],
    i32_buf: &mut Vec<i32>,
) {
    let n = dst.len();
    debug_assert!(n.is_power_of_two());
    let active = src_u8.len().min(n);
    if n <= (1usize << 24) {
        if i32_buf.len() != n {
            i32_buf.resize(n, 0);
        }
        for (d, &b) in i32_buf[..active].iter_mut().zip(&src_u8[..active]) {
            *d = b as i32;
        }
        if active < n {
            i32_buf[active..n].fill(0);
        }
        visit_monomial_stages(n, &mut |stride, step| {
            for chunk in i32_buf.chunks_exact_mut(step) {
                let (lo, hi) = chunk.split_at_mut(stride);
                for (h, &l) in hi.iter_mut().zip(lo.iter()) {
                    *h -= l;
                }
            }
        });
        F::from_i32_slice(dst, i32_buf);
    } else {
        let mut buf = vec![0i64; n];
        for (d, &b) in buf[..active].iter_mut().zip(&src_u8[..active]) {
            *d = b as i64;
        }
        visit_monomial_stages(n, &mut |stride, step| {
            for chunk in buf.chunks_exact_mut(step) {
                let (lo, hi) = chunk.split_at_mut(stride);
                for (h, &l) in hi.iter_mut().zip(lo.iter()) {
                    *h -= l;
                }
            }
        });
        for (d, &v) in dst.iter_mut().zip(buf.iter()) {
            use algebra::AsInto;
            *d = if v >= 0 {
                F::new((v as u64).as_into())
            } else {
                -F::new(v.unsigned_abs().as_into())
            };
        }
    }
}

/// Exact inverse of `evals_to_monomial_coeffs_serial` (Boolean Möbius inverse: `hi += lo`).
pub(crate) fn monomial_coeffs_to_evals_serial<F: Field>(values: &mut [F]) {
    let n = values.len();
    debug_assert!(n.is_power_of_two());
    visit_monomial_stages(n, &mut |stride, step| {
        for chunk in values.chunks_exact_mut(step) {
            let (lo, hi) = chunk.split_at_mut(stride);
            for (h, &l) in hi.iter_mut().zip(lo.iter()) {
                *h += l;
            }
        }
    });
}

/// Pruned radix-2 DIF FFT: extracts ONLY the sorted `want_blocks` (each of size `block_size`)
/// from the bit-reversed RS codeword of `src[..active_len]` on `domain_len`, skipping all
/// unqueried DIF subtrees and eliminating >75% of lower butterfly stages + 8 MiB per-row allocs!
#[allow(clippy::too_many_arguments)]
pub(crate) fn fft_bit_reversed_pruned_rec<F: Field>(
    src: &[F],
    len: usize,
    stride: usize,
    out_lo: usize,
    want_blocks: &[usize],
    block_size: usize,
    omega: F,
    twiddles: &[F],
    scratch: &mut [F],
    out: &mut Vec<F>,
) {
    if want_blocks.is_empty() {
        return;
    }
    let active = src.len();
    // Multi-point AVX-512 Horner leaf for ANY power-of-two `block_size`: stops recursion once
    // a subtree has `<= 16` total target points (1-2 AVX-512 8-lane passes reading `src` ONCE!),
    // or `<= 24` points once `len <= 262144`. Returns strictly canonicalized (`< P`) evaluations.
    let total_pts = want_blocks.len().saturating_mul(block_size);
    if total_pts <= 16 || (total_pts <= 24 && len <= 262144) {
        let log_len = len.ilog2() as usize;
        let mut xs = [F::zero(); 24];
        let mut vals = [F::zero(); 24];
        let mut k = 0usize;
        for &target in want_blocks {
            let base = target * block_size - out_lo;
            for off in 0..block_size {
                let exp = (stride as u64) * (bit_reverse_index(base + off, log_len) as u64);
                xs[k] = pow_u64(omega, exp);
                k += 1;
            }
        }
        F::eval_poly_multi_horner(src, &xs[..k], &mut vals[..k]);
        out.extend_from_slice(&vals[..k]);
        return;
    }
    if len == block_size {
        debug_assert_eq!(want_blocks.len(), 1);
        debug_assert_eq!(want_blocks[0] * block_size, out_lo);
        let base_out = out.len();
        let copy_n = active.min(block_size);
        out.extend_from_slice(&src[..copy_n]);
        out.resize(base_out + block_size, F::zero());
        let blk = &mut out[base_out..base_out + block_size];
        let mut sub_len = block_size;
        let mut sub_stride = stride;
        while sub_len > 1 {
            let half = sub_len >> 1;
            for chunk in blk.chunks_exact_mut(sub_len) {
                for j in 0..half {
                    let a = chunk[j];
                    let b = chunk[j + half];
                    chunk[j] = a + b;
                    chunk[j + half] = (a - b) * twiddles[j * sub_stride];
                }
            }
            sub_len = half;
            sub_stride <<= 1;
        }
        algebra::canonicalize_chunk(blk);
        return;
    }
    let half = len >> 1;
    let mid = out_lo + half;
    let split = want_blocks.partition_point(|&b| b * block_size < mid);
    let (want_lo, want_hi) = want_blocks.split_at(split);
    let next_stride = stride << 1;

    if active <= half {
        // Upper half of `src` is identically zero: `lo` branch needs ZERO work/copies!
        if !want_lo.is_empty() {
            fft_bit_reversed_pruned_rec(
                src,
                half,
                next_stride,
                out_lo,
                want_lo,
                block_size,
                omega,
                twiddles,
                scratch,
                out,
            );
        }
        if !want_hi.is_empty() {
            let (hi_buf, rest) = scratch.split_at_mut(active);
            F::mul_slice_twiddle(hi_buf, src, twiddles, stride);
            fft_bit_reversed_pruned_rec(
                hi_buf,
                half,
                next_stride,
                mid,
                want_hi,
                block_size,
                omega,
                twiddles,
                rest,
                out,
            );
        }
    } else {
        let overlap = active - half;
        if !want_lo.is_empty() {
            let (lo_buf, rest) = scratch.split_at_mut(half);
            for j in 0..overlap {
                lo_buf[j] = src[j] + src[j + half];
            }
            lo_buf[overlap..half].copy_from_slice(&src[overlap..half]);
            fft_bit_reversed_pruned_rec(
                lo_buf,
                half,
                next_stride,
                out_lo,
                want_lo,
                block_size,
                omega,
                twiddles,
                rest,
                out,
            );
        }
        if !want_hi.is_empty() {
            let (hi_buf, rest) = scratch.split_at_mut(half);
            F::sub_mul_slice_twiddle(
                &mut hi_buf[..overlap],
                &src[..overlap],
                &src[half..half + overlap],
                twiddles,
                stride,
            );
            if overlap < half {
                F::mul_slice_twiddle(
                    &mut hi_buf[overlap..half],
                    &src[overlap..half],
                    &twiddles[overlap * stride..],
                    stride,
                );
            }
            fft_bit_reversed_pruned_rec(
                hi_buf,
                half,
                next_stride,
                mid,
                want_hi,
                block_size,
                omega,
                twiddles,
                rest,
                out,
            );
        }
    }
}

/// Precompute radix-2 DIF twiddles `[1, omega, omega^2, ..., omega^{domain_len/2 - 1}]`.
pub(crate) fn precompute_dif_twiddles<F: Field>(domain_len: usize, omega: F) -> Vec<F> {
    dif_powers(domain_len >> 1, omega, F::one(), &|a, b| a * b)
}

// Only the active prefix of left || right is initialized for this row.
// Materialize the full odd branch and keep the even branch implicit beyond its prefix.
#[inline(always)]
fn fft_split_active<F: Copy, B: Fn(F, F) -> (F, F)>(
    left: &mut [F],
    right: &mut [F],
    active: usize,
    zero: F,
    butterfly: &B,
) -> usize {
    let half = left.len();
    if active <= half {
        right[0..active].copy_from_slice(&left[0..active]);
        right[active..half].fill(zero);
        active
    } else {
        let overlap = active - half;
        let mut j = 0;
        while j < overlap {
            let (sum, diff) = butterfly(left[j], right[j]);
            left[j] = sum;
            right[j] = diff;
            j += 1;
        }
        right[overlap..half].copy_from_slice(&left[overlap..half]);
        half
    }
}

#[inline]
fn fft_matching_plan<F, T, L: Fn(u32) -> Option<(T, F)>, E: Fn(F, F) -> bool>(
    len: usize,
    omega: F,
    lookup: &L,
    equal: &E,
) -> Option<T> {
    if len < 64 {
        return None;
    }
    let log_n = usize::BITS - 1 - len.leading_zeros();
    if log_n > 28 {
        return None;
    }
    let Some((table, root)) = lookup(log_n - 1) else {
        return None;
    };
    if equal(root, omega) {
        Some(table)
    } else {
        None
    }
}

#[inline]
fn fft_cached_plan<F: NTTField>(len: usize, omega: F) -> Option<std::sync::Arc<F::Table>> {
    use algebra::transformation::AbstractNTT;
    fft_matching_plan(
        len,
        omega,
        &|log| {
            let table = F::get_ntt_table(log).ok()?;
            let root = table.root();
            Some((table, root))
        },
        &|root, expected| root == expected,
    )
}

/// Zero-allocation serial cyclic DIF FFT into a preallocated `buf` of length `domain_len`,
/// using cached AVX-512 `concrete-ntt` negacyclic plans and zero-skipping upper halves.
fn fft_bit_reversed_ntt_serial_from_coeffs_into<F: NTTField>(
    coeffs: &[F],
    buf: &mut [F],
    mut omega: F,
) {
    use algebra::transformation::AbstractNTT;
    let domain_len = buf.len();
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    if domain_len < 64 {
        let done = fft_bit_reversed_base(coeffs, domain_len, omega);
        buf.copy_from_slice(&done);
        return;
    }
    let mut active = coeffs.len();
    buf[..active].copy_from_slice(coeffs);
    let mut cur: &mut [F] = buf;
    while let Some(table) = fft_cached_plan(cur.len(), omega) {
        let half = cur.len() >> 1;
        let (left, right) = cur.split_at_mut(half);
        active = fft_split_active(left, right, active, F::zero(), &|a, b| (a + b, a - b));
        table.transform_slice(right);
        cur = left;
        omega *= omega;
    }
    if cur.len() > 1 {
        let cur_len = cur.len();
        let use_len = active.min(cur_len);
        let done = fft_bit_reversed_base(&cur[..use_len], cur_len, omega);
        cur.copy_from_slice(&done);
    }
}

/// In-place cyclic DIF FFT over a freshly zero-allocated buffer `buf` whose prefix
/// `buf[..active_len]` already holds the monomial coefficients (`buf[active_len..]` == 0).
/// Avoids intermediate `coeffs` allocation, extra `coeffs -> buf` copy, and redundant zero-fills.
fn fft_bit_reversed_ntt_zero_padded_inplace<F: NTTField>(
    buf: &mut [F],
    mut active: usize,
    mut omega: F,
) {
    use algebra::transformation::AbstractNTT;
    let domain_len = buf.len();
    debug_assert!(domain_len.is_power_of_two() && active <= domain_len);
    if domain_len < 64 {
        let done = fft_bit_reversed_base(&buf[..active], domain_len, omega);
        buf.copy_from_slice(&done);
        return;
    }
    let mut cur: &mut [F] = buf;
    while let Some(table) = fft_cached_plan(cur.len(), omega) {
        let half = cur.len() >> 1;
        let (left, right) = cur.split_at_mut(half);
        if active <= half {
            right[..active].copy_from_slice(&left[..active]);
        } else {
            let overlap = active - half;
            F::butterfly_add_sub_slice(&mut left[..overlap], &mut right[..overlap]);
            right[overlap..half].copy_from_slice(&left[overlap..half]);
            active = half;
        }
        table.transform_slice(right);
        cur = left;
        omega *= omega;
    }
    if cur.len() > 1 {
        let cur_len = cur.len();
        let use_len = active.min(cur_len);
        let done = fft_bit_reversed_base(&cur[..use_len], cur_len, omega);
        cur.copy_from_slice(&done);
    }
}

/// Zero-skipping serial cyclic DIF FFT from a possibly shorter coefficient slice (`coeffs.len() <= domain_len`),
/// skipping butterfly additions/subtractions on zero-padded upper halves.
pub(crate) fn fft_bit_reversed_ntt_serial_from_coeffs<F: NTTField>(
    coeffs: &[F],
    domain_len: usize,
    omega: F,
) -> Vec<F> {
    let mut buf = vec![F::zero(); domain_len];
    fft_bit_reversed_ntt_serial_from_coeffs_into(coeffs, &mut buf, omega);
    buf
}

/// Zero-allocation in-place cyclic DIF FFT using cached `concrete-ntt` negacyclic plans.
fn fft_bit_reversed_ntt_serial_inplace<F: NTTField>(buf: &mut [F], mut omega: F) {
    use algebra::transformation::AbstractNTT;
    let mut cur = buf;
    while let Some(table) = fft_cached_plan(cur.len(), omega) {
        let half = cur.len() >> 1;
        let (left, right) = cur.split_at_mut(half);
        F::butterfly_add_sub_slice(left, right);
        table.transform_slice(right);
        cur = left;
        omega *= omega;
    }
    if cur.len() > 1 {
        let done = fft_bit_reversed_base(cur, cur.len(), omega);
        cur.copy_from_slice(&done);
    }
}

/// Evaluate ONLY the `coset_idx`-th contiguous bit-reversed coset slice
/// `codeword[coset_idx * M .. (coset_idx + 1) * M]` (`M = domain_len / num_cosets`)
/// of polynomial `coeffs` on `<omega>` of size `domain_len`, writing into `out` (`len == M`).
///
/// Bit-for-bit identical to `&fft_bit_reversed_ntt_serial_from_coeffs(coeffs, domain_len, omega)[coset_idx*M..(coset_idx+1)*M]`,
/// using `num_cosets`x less working memory and zero folding passes whenever `coeffs.len() <= M`!
fn eval_coset_bit_reversed_ntt_from_coeffs_into<F: NTTField>(
    coeffs: &[F],
    domain_len: usize,
    omega: F,
    coset_idx: usize,
    num_cosets: usize,
    out: &mut [F],
) {
    debug_assert!(domain_len.is_power_of_two() && num_cosets.is_power_of_two());
    debug_assert!(coset_idx < num_cosets);
    let m = domain_len / num_cosets;
    debug_assert_eq!(out.len(), m);
    if num_cosets == 1 {
        fft_bit_reversed_ntt_serial_from_coeffs_into(coeffs, out, omega);
        return;
    }
    let c_bits = num_cosets.ilog2() as usize;
    let rev_k = bit_reverse_index(coset_idx, c_bits) as u64;
    let alpha_k = pow_u64(omega, rev_k);
    let omega_sub = pow_u64(omega, num_cosets as u64);

    if coeffs.len() <= m {
        let active = coeffs.len();
        out[..active].copy_from_slice(coeffs);
        out[active..m].fill(F::zero());
        if rev_k != 0 {
            F::mul_geom_slice(&mut out[..active], F::one(), alpha_k);
        }
        fft_bit_reversed_ntt_zero_padded_inplace(out, active, omega_sub);
    } else {
        let s_k = pow_u64(alpha_k, m as u64);
        F::fold_coset_and_twiddle(out, coeffs, s_k, alpha_k, rev_k != 0);
        fft_bit_reversed_ntt_serial_inplace(out, omega_sub);
    }
}

/// Zero-copy ZK variant of `eval_coset_bit_reversed_ntt_from_coeffs_into` for split
/// `P(X) = base_coeffs(X) + X^{base_coeffs.len()} * tail_coeffs(X)` where `base_coeffs.len()`
/// is a power of 2: avoids copying `evals_list` into a brand-new `all_coeffs` buffer during
/// ZK LiftWHIR commit (`-15 GiB` RAM at `K=128` + enables 4 GiB coset budget!).
fn eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into<F: NTTField>(
    base_coeffs: &[F],
    tail_coeffs: &[F],
    domain_len: usize,
    omega: F,
    coset_idx: usize,
    num_cosets: usize,
    out: &mut [F],
) {
    debug_assert!(domain_len.is_power_of_two() && num_cosets.is_power_of_two());
    debug_assert!(base_coeffs.len().is_power_of_two());
    debug_assert!(coset_idx < num_cosets);
    let m = domain_len / num_cosets;
    debug_assert_eq!(out.len(), m);
    let base_len = base_coeffs.len();
    let tail_len = tail_coeffs.len();
    if num_cosets == 1 {
        debug_assert!(base_len + tail_len <= m);
        out[..base_len].copy_from_slice(base_coeffs);
        out[base_len..base_len + tail_len].copy_from_slice(tail_coeffs);
        out[base_len + tail_len..m].fill(F::zero());
        fft_bit_reversed_ntt_zero_padded_inplace(out, base_len + tail_len, omega);
        return;
    }
    let c_bits = num_cosets.ilog2() as usize;
    let rev_k = bit_reverse_index(coset_idx, c_bits) as u64;
    let alpha_k = pow_u64(omega, rev_k);
    let omega_sub = pow_u64(omega, num_cosets as u64);

    if base_len + tail_len <= m {
        let active = base_len + tail_len;
        out[..base_len].copy_from_slice(base_coeffs);
        out[base_len..active].copy_from_slice(tail_coeffs);
        out[active..m].fill(F::zero());
        if rev_k != 0 {
            F::mul_geom_slice(&mut out[..active], F::one(), alpha_k);
        }
        fft_bit_reversed_ntt_zero_padded_inplace(out, active, omega_sub);
    } else {
        debug_assert!(base_len >= m && base_len % m == 0);
        let s_k = pow_u64(alpha_k, m as u64);
        F::fold_coset_and_twiddle(out, base_coeffs, s_k, alpha_k, false);
        let mut cur_s = pow_u64(s_k, (base_len / m) as u64);
        let mut off = 0usize;
        while off < tail_len {
            let chunk = &tail_coeffs[off..(off + m).min(tail_len)];
            F::add_scaled_slice(&mut out[..chunk.len()], chunk, cur_s);
            cur_s *= s_k;
            off += m;
        }
        if rev_k != 0 {
            F::mul_geom_slice(out, F::one(), alpha_k);
        }
        fft_bit_reversed_ntt_serial_inplace(out, omega_sub);
    }
}

/// Zero-scratch fused coset NTT directly from `i32` Möbius coefficients (AVX-512 branchless).
fn eval_coset_bit_reversed_ntt_from_i32_coeffs_into<F: NTTField>(
    coeffs: &[i32],
    domain_len: usize,
    omega: F,
    coset_idx: usize,
    num_cosets: usize,
    out: &mut [F],
) {
    debug_assert!(domain_len.is_power_of_two() && num_cosets.is_power_of_two());
    debug_assert!(coset_idx < num_cosets);
    let m = domain_len / num_cosets;
    debug_assert_eq!(out.len(), m);
    if num_cosets == 1 {
        let active = coeffs.len();
        F::from_i32_slice(&mut out[..active], coeffs);
        out[active..m].fill(F::zero());
        fft_bit_reversed_ntt_zero_padded_inplace(out, active, omega);
        return;
    }
    let c_bits = num_cosets.ilog2() as usize;
    let rev_k = bit_reverse_index(coset_idx, c_bits) as u64;
    let alpha_k = pow_u64(omega, rev_k);
    let omega_sub = pow_u64(omega, num_cosets as u64);

    if coeffs.len() <= m {
        let active = coeffs.len();
        F::from_i32_slice(&mut out[..active], coeffs);
        out[active..m].fill(F::zero());
        if rev_k != 0 {
            F::mul_geom_slice(&mut out[..active], F::one(), alpha_k);
        }
        fft_bit_reversed_ntt_zero_padded_inplace(out, active, omega_sub);
    } else {
        let s_k = pow_u64(alpha_k, m as u64);
        F::fold_coset_and_twiddle_i32(out, coeffs, s_k, alpha_k, rev_k != 0);
        fft_bit_reversed_ntt_serial_inplace(out, omega_sub);
    }
}

/// Zero-scratch ZK variant of `eval_coset_bit_reversed_ntt_from_i32_coeffs_into`.
fn eval_coset_bit_reversed_ntt_from_i32_coeffs_with_tail_into<F: NTTField>(
    base_coeffs: &[i32],
    tail_coeffs: &[F],
    domain_len: usize,
    omega: F,
    coset_idx: usize,
    num_cosets: usize,
    out: &mut [F],
) {
    debug_assert!(domain_len.is_power_of_two() && num_cosets.is_power_of_two());
    debug_assert!(base_coeffs.len().is_power_of_two());
    debug_assert!(coset_idx < num_cosets);
    let m = domain_len / num_cosets;
    debug_assert_eq!(out.len(), m);
    let base_len = base_coeffs.len();
    let tail_len = tail_coeffs.len();
    if num_cosets == 1 {
        debug_assert!(base_len + tail_len <= m);
        F::from_i32_slice(&mut out[..base_len], base_coeffs);
        out[base_len..base_len + tail_len].copy_from_slice(tail_coeffs);
        out[base_len + tail_len..m].fill(F::zero());
        fft_bit_reversed_ntt_zero_padded_inplace(out, base_len + tail_len, omega);
        return;
    }
    let c_bits = num_cosets.ilog2() as usize;
    let rev_k = bit_reverse_index(coset_idx, c_bits) as u64;
    let alpha_k = pow_u64(omega, rev_k);
    let omega_sub = pow_u64(omega, num_cosets as u64);

    if base_len + tail_len <= m {
        let active = base_len + tail_len;
        F::from_i32_slice(&mut out[..base_len], base_coeffs);
        out[base_len..active].copy_from_slice(tail_coeffs);
        out[active..m].fill(F::zero());
        if rev_k != 0 {
            F::mul_geom_slice(&mut out[..active], F::one(), alpha_k);
        }
        fft_bit_reversed_ntt_zero_padded_inplace(out, active, omega_sub);
    } else {
        debug_assert!(base_len >= m && base_len % m == 0);
        let s_k = pow_u64(alpha_k, m as u64);
        F::fold_coset_and_twiddle_i32(out, base_coeffs, s_k, alpha_k, false);
        let mut cur_s = pow_u64(s_k, (base_len / m) as u64);
        let mut off = 0usize;
        while off < tail_len {
            let chunk = &tail_coeffs[off..(off + m).min(tail_len)];
            F::add_scaled_slice(&mut out[..chunk.len()], chunk, cur_s);
            cur_s *= s_k;
            off += m;
        }
        if rev_k != 0 {
            F::mul_geom_slice(out, F::one(), alpha_k);
        }
        fft_bit_reversed_ntt_serial_inplace(out, omega_sub);
    }
}

/// Choose a power-of-2 coset chunk count `C >= 2` for streaming low-RAM LiftWHIR commit
/// when total LDE exceeds `512 MiB`. When `allow_large_coset` is true (`!keep_evals && q == 0`),
/// uses up to `4 GiB` for the transient coset buffer (which is dropped together with `evals`
/// BEFORE Merkle tree generation and Mult-GKR), cutting K=128 coset re-reads by 8x!
fn choose_lift_coset_count(
    total_rows: usize,
    row_len: usize,
    row_domain_len: usize,
    block_size: usize,
    elem_bytes: usize,
    allow_large_coset: bool,
) -> Option<usize> {
    const STREAM_THRESHOLD_BYTES: usize = 512 * 1024 * 1024;
    let witness_bytes = total_rows.saturating_mul(row_len).saturating_mul(elem_bytes);
    let target_coset_bytes: usize = if allow_large_coset && witness_bytes >= 2 * 1024 * 1024 * 1024 {
        4 * 1024 * 1024 * 1024
    } else if witness_bytes >= 8 * 1024 * 1024 * 1024 {
        2 * 1024 * 1024 * 1024
    } else {
        1024 * 1024 * 1024
    };
    let total_lde_bytes = total_rows.checked_mul(row_domain_len)?.checked_mul(elem_bytes)?;
    if total_lde_bytes <= STREAM_THRESHOLD_BYTES {
        return None;
    }
    let num_blocks = row_domain_len / block_size;
    let min_coset_len = 4096usize.max(block_size.saturating_mul(32));
    if row_domain_len < min_coset_len.saturating_mul(2) {
        return None;
    }
    let max_cosets = (row_domain_len / min_coset_len).min(num_blocks / 32);
    if max_cosets < 2 {
        return None;
    }
    let mut c = (total_lde_bytes.div_ceil(target_coset_bytes)).next_power_of_two().max(2);
    let blowup = (row_domain_len / row_len).max(1);
    if blowup.is_power_of_two() && blowup >= c && blowup <= max_cosets {
        let blowup_bytes = total_lde_bytes / blowup;
        if blowup_bytes <= target_coset_bytes {
            c = blowup;
        }
    }
    let max_pow2 = 1usize << max_cosets.ilog2();
    c = c.min(max_pow2);
    if c >= 2 && num_blocks % c == 0 {
        Some(c)
    } else {
        None
    }
}

/// Radix-2 DIF FFT of an extension-field polynomial using base-field twiddles.
pub fn fft_bit_reversed_ext<F, E>(coeffs: &[E], domain_len: usize, omega: F) -> Vec<E>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
{
    debug_assert!(domain_len.is_power_of_two() && coeffs.len() <= domain_len);
    // All E::D coordinates run in parallel; 3 top stages on large domains yields
    // 8 * E::D concurrent L3-resident `concrete-ntt` workers (saturating 20+ cores on E3).
    let top_stages = if domain_len >= 1 << 18 {
        3
    } else if domain_len >= 1 << 14 {
        2
    } else {
        0
    };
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

fn scan_queries<K>(keys: &[K], unpack: impl Fn(&K) -> (usize, usize)) -> (Vec<usize>, Vec<usize>) {
    let mut unique = Vec::with_capacity(keys.len());
    let mut ranks = vec![0; keys.len()];
    let mut i = 0usize;
    while i < keys.len() {
        let (block, draw) = unpack(&keys[i]);
        let len = unique.len();
        if len == 0 || unique[len - 1] != block {
            unique.push(block);
        }
        let rank = unique.len() - 1;
        ranks[draw] = rank;
        i += 1;
    }
    (unique, ranks)
}

// The low byte records the draw index. Check both bounds before packing
// so duplicates keep their distinct positions when the keys are sorted.
fn small_draws(queries: &[usize]) -> bool {
    if queries.len() > 256 {
        return false;
    }
    for &block in queries {
        if block >= (1 << 24) {
            return false;
        }
    }
    true
}

fn query_keys<K>(queries: &[usize], key: impl Fn(usize, usize) -> K) -> Vec<K> {
    let mut keys = Vec::with_capacity(queries.len());
    for (index, &block) in queries.iter().enumerate() {
        keys.push(key(block, index));
    }
    keys
}

/// Sorted Merkle leaves and the position of each draw in that list.
/// Duplicate draws share one opening but retain their separate gamma powers.
fn ranked_queries(queries: &[usize]) -> (Vec<usize>, Vec<usize>) {
    if small_draws(queries) {
        let mut keys = query_keys(queries, |block, i| ((block as u32) << 8) | i as u32);
        keys.sort_unstable();
        scan_queries(&keys, |&key| ((key >> 8) as usize, (key & 255) as usize))
    } else {
        let mut keys = query_keys(queries, |block, i| (block, i));
        keys.sort_unstable();
        scan_queries(&keys, |&key| key)
    }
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
    let mut indices = Vec::with_capacity(bytes.len() / 8);
    let mut i = 0usize;
    while i < bytes.len() / 8 {
        let j = 8 * i;
        let arr = [
            bytes[j],
            bytes[j + 1],
            bytes[j + 2],
            bytes[j + 3],
            bytes[j + 4],
            bytes[j + 5],
            bytes[j + 6],
            bytes[j + 7],
        ];
        indices.push((u64::from_le_bytes(arr) as usize) & mask);
        i += 1;
    }
    indices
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

/// Hash all `num_blocks` base-field coset leaves in parallel using 8-way AVX-512 hashing and
/// zero-copy direct byte serialization when `F`'s in-memory layout matches fixed-int bincode
/// (bit-for-bit identical to `hash_base_block`).
fn hash_base_blocks_8x<F: Field + Serialize, H: Hash + Send + Sync>(
    context: &H::Output,
    round: usize,
    codeword: &[F],
    block_size: usize,
) -> Vec<H::Output> {
    let num_blocks = codeword.len() / block_size;
    if let Some(wire_bytes) = F::FIXED_LE_BYTES.filter(|_| num_blocks >= 8 && num_blocks % 8 == 0) {
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        let elem_bytes = std::mem::size_of::<F>();
        let block_bytes = block_size * elem_bytes;
        let header_template = bincode::serde::encode_to_vec(
            &(b"WHB1", context, round as u32, 0u64, block_size as u64),
            cfg,
        )
        .expect("WHIR base leaf header serialization");
        let header_len = header_template.len();
        let block_idx_off = header_len - 16;
        let total_bytes = header_len + block_bytes;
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
                        bufs[lane][block_idx_off..block_idx_off + 8]
                            .copy_from_slice(&(block_idx as u64).to_le_bytes());
                        let start = block_idx * block_size;
                        let raw = wire_bytes(&codeword[start..start + block_size]);
                        bufs[lane][header_len..total_bytes].copy_from_slice(raw);
                    }
                    let refs: [&[u8]; 8] =
                        std::array::from_fn(|lane| &bufs[lane][..total_bytes]);
                    dst.copy_from_slice(&H::hash_8x(refs));
                },
            );
        out
    } else {
        codeword
            .par_chunks_exact(block_size)
            .enumerate()
            .map(|(block_idx, block)| hash_base_block::<F, H>(context, round, block_idx, block))
            .collect()
    }
}

fn hash_ext_block<E: Serialize, H: Hash>(
    context: &H::Output,
    round: usize,
    block_idx: usize,
    values: &[E],
) -> H::Output {
    hash_value_fixed::<H, _>(&(b"WHE1", context, round as u32, block_idx as u64, values))
}

/// Hash all `num_blocks` extension-field coset leaves in parallel using 8-way AVX-512 hashing,
/// using zero-copy direct raw bytes when `E`'s layout matches fixed-int bincode (bit-for-bit
/// identical to `hash_ext_block`).
fn hash_ext_blocks_8x<E: Field + Serialize + Sync, H: Hash + Send + Sync>(
    context: &H::Output,
    round: usize,
    codeword: &[E],
    block_size: usize,
) -> Vec<H::Output> {
    let num_blocks = codeword.len() / block_size;
    if num_blocks >= 8 && num_blocks % 8 == 0 {
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        if let Some(wire_bytes) = E::FIXED_LE_BYTES {
            let elem_bytes = std::mem::size_of::<E>();
            let block_bytes = block_size * elem_bytes;
            let header_template = bincode::serde::encode_to_vec(
                &(b"WHE1", context, round as u32, 0u64, block_size as u64),
                cfg,
            )
            .expect("WHIR ext leaf header serialization");
            let header_len = header_template.len();
            let block_idx_off = header_len - 16;
            let total_bytes = header_len + block_bytes;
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
                            bufs[lane][block_idx_off..block_idx_off + 8]
                                .copy_from_slice(&(block_idx as u64).to_le_bytes());
                            let start = block_idx * block_size;
                            let raw = wire_bytes(&codeword[start..start + block_size]);
                            bufs[lane][header_len..total_bytes].copy_from_slice(raw);
                        }
                        let refs: [&[u8]; 8] =
                            std::array::from_fn(|lane| &bufs[lane][..total_bytes]);
                        dst.copy_from_slice(&H::hash_8x(refs));
                    },
                );
            return out;
        }
        let est_bytes = 128 + block_size * std::mem::size_of::<E>().max(16) * 2;
        let mut out = vec![H::Output::default(); num_blocks];
        out.par_chunks_exact_mut(8)
            .enumerate()
            .for_each_init(
                || std::array::from_fn::<Vec<u8>, 8, _>(|_| vec![0u8; est_bytes]),
                |bufs, (group_idx, dst)| {
                    let mut used_lens = [0usize; 8];
                    for lane in 0..8 {
                        let block_idx = group_idx * 8 + lane;
                        let start = block_idx * block_size;
                        let payload = (
                            b"WHE1",
                            context,
                            round as u32,
                            block_idx as u64,
                            &codeword[start..start + block_size],
                        );
                        match bincode::serde::encode_into_slice(&payload, &mut bufs[lane], cfg) {
                            Ok(n) => used_lens[lane] = n,
                            Err(_) => {
                                bufs[lane] = bincode::serde::encode_to_vec(&payload, cfg)
                                    .expect("WHIR ext leaf serialization");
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
        codeword
            .par_chunks_exact(block_size)
            .enumerate()
            .map(|(block_idx, block)| hash_ext_block::<E, H>(context, round, block_idx, block))
            .collect()
    }
}

/// Construction 4.4 of `refs/2026-448.pdf` (Arnon–Chiesa–Fenzi–Yogev):
/// Compute all evaluations `b_s = P(x_s)` AND the single degree-`(d - 1)` batch quotient
/// polynomial `Q(X) = sum_s (P(X) - b_s) / (X - x_s)` in one parallel synthetic-division pass.
fn prove_batch_tail_eval<F, E>(coeffs: &[E], points: &[F]) -> (Vec<E>, Vec<E>)
where
    F: Field + Sync,
    E: AbstractExtensionField<F> + Sync,
{
    let q_len = coeffs.len();
    let m = points.len();
    if q_len == 0 || m == 0 {
        return (vec![E::zero(); m], Vec::new());
    }
    if q_len == 1 {
        return (vec![coeffs[0]; m], Vec::new());
    }
    let deg = q_len - 1;
    let chunk = (m / (rayon::current_num_threads() * 2).max(1)).max(16);
    let partials: Vec<(Vec<E>, Vec<E>)> = points
        .par_chunks(chunk)
        .map(|pts| {
            let mut local_evals = Vec::with_capacity(pts.len());
            let mut local_q = vec![E::zero(); deg];
            for &x in pts {
                let mut acc = coeffs[deg];
                local_q[deg - 1] += acc;
                for k in (1..deg).rev() {
                    acc = acc * x + coeffs[k];
                    local_q[k - 1] += acc;
                }
                local_evals.push(acc * x + coeffs[0]);
            }
            (local_evals, local_q)
        })
        .collect();
    let mut evals = Vec::with_capacity(m);
    let mut quotient = vec![E::zero(); deg];
    for (ev, lq) in partials {
        evals.extend(ev);
        for (dst, src) in quotient.iter_mut().zip(lq) {
            *dst += src;
        }
    }
    (evals, quotient)
}

/// Construction 4.4 of `refs/2026-448.pdf` linear-time verifier:
/// Checks `Q(z) == sum_s (P(z) - b_s) / (z - x_s)` using 2 Horner evaluations and
/// 1 Montgomery batch inversion (`O(d + |S|)` ops instead of `O(d * |S|)`).
fn verify_batch_tail_eval<F, E>(
    coeffs: &[E],
    points: &[F],
    evals: &[E],
    quotient: &[E],
    z: E,
) -> Result<(), Error>
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    let q_len = coeffs.len();
    let m = points.len();
    if evals.len() != m {
        return Err(Error("VEIL 2026-448 batch tail eval length mismatch"));
    }
    if q_len == 0 {
        if !quotient.is_empty() || evals.iter().any(|&v| v != E::zero()) {
            return Err(Error("VEIL 2026-448 empty tail eval mismatch"));
        }
        return Ok(());
    }
    if q_len == 1 {
        if !quotient.is_empty() || evals.iter().any(|&v| v != coeffs[0]) {
            return Err(Error("VEIL 2026-448 constant tail eval mismatch"));
        }
        return Ok(());
    }
    if quotient.len() != q_len - 1 {
        return Err(Error("VEIL 2026-448 batch quotient degree mismatch"));
    }
    if m == 0 {
        return Ok(());
    }
    let p_z = eval_poly_ext_at_ext::<F, E>(coeffs, z);
    let q_z = eval_poly_ext_at_ext::<F, E>(quotient, z);

    // Montgomery batch inversion for `denoms[s] = z - x_s`.
    let mut denoms = Vec::with_capacity(m);
    let mut prefix = Vec::with_capacity(m);
    let mut prod = E::one();
    for &x in points {
        let d = z - E::from_base(x);
        if d.is_zero() {
            return Err(Error("VEIL 2026-448 challenge hit evaluation domain"));
        }
        denoms.push(d);
        prefix.push(prod);
        prod *= d;
    }
    let mut inv_prod = prod.inv();
    let mut rhs = E::zero();
    for s in (0..m).rev() {
        let inv_d = prefix[s] * inv_prod;
        inv_prod *= denoms[s];
        rhs += (p_z - evals[s]) * inv_d;
    }
    if q_z != rhs {
        return Err(Error("VEIL 2026-448 batch tail evaluation check failed"));
    }
    Ok(())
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
    /// Final-round PoW grinding nonce (`0` when `pow_bits == 0`).
    pub pow_nonce: u64,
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
        let leaves_i = hash_ext_blocks_8x::<E, H>(&context, round, &codeword_i, block_size_i);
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
        pow_nonce,
    })
}

/// Compact shared-weight multi-root WHIR proof across `R` base-field commitments,
/// combining all `R` polynomials with one challenge `eta`, collapsing shared joint-tree
/// groups to ONE deduplicated Merkle multiproof per tree, running ONE WHIR folding/PoW
/// chain with deduplicated multiproofs on ALL rounds, and optional `E`-valued ZK mask.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SharedZkMaskOpening<F, E, O> {
    /// Joint Merkle root of the fresh `E::D`-row uniform `E`-valued opening mask.
    pub mask_tree_root: O,
    /// Claimed inner product `<mask_E, weight_table>` bound before `eta`.
    pub mask_claim: E,
    /// Opened `E::D`-row mask blocks at Round-0 unique query indices (`E::D * 2^{k_0}` elems each).
    pub mask_blocks: Vec<Vec<F>>,
    /// Deduplicated Merkle multiproof for `mask_blocks` against `mask_tree_root`.
    pub mask_multiproof: MerkleMultiProof<O>,
}

/// Compact shared-weight multi-root WHIR proof across `R` base-field commitments.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SharedMultiRootProof<F, E, O> {
    /// Underlying raw Merkle tree root for each committed table.
    pub tree_roots: Vec<O>,
    /// Joint-tree slot index for each table (`0` for standalone).
    pub group_indices: Vec<u32>,
    /// Joint-tree group size for each table (`1` for standalone).
    pub group_sizes: Vec<u32>,
    /// Optional fresh `E`-valued joint-tree opening mask (present in ZK mode).
    pub zk_mask: Option<SharedZkMaskOpening<F, E, O>>,
    /// Initial `k_0`-round sumcheck polynomials for `f_comb = sum_r eta^r f^{(r)} (+ eta^R mask_E)`.
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-root opened base-field coset blocks at the unique sorted Round-0 query indices.
    pub base_blocks: Vec<Vec<Vec<F>>>,
    /// One deduplicated Merkle multi-proof per unique shared Merkle tree group.
    pub base_multiproofs: Vec<MerkleMultiProof<O>>,
    /// Shared intermediate WHIR rounds `i = 1..M-1` with deduplicated Merkle multiproofs.
    pub rounds: Vec<LiftRoundProof<E, O>>,
    /// Shared final multilinear polynomial `f_M`.
    pub final_poly: Vec<E>,
    /// Shared final deduplicated extension coset openings from `f_{M-1}` (`None` when `M == 1`).
    pub final_ext_opening: Option<LiftExtMultiOpening<E, O>>,
    /// Final-round PoW grinding nonce.
    pub pow_nonce: u64,
}

/// Prove `R` commitments sharing the SAME `weight_table` (`<f^{(r)}, weight_table> = claims[r]`)
/// in ONE batched WHIR proof with per-round PoW grinding and deduplicated Merkle multiproofs.
pub fn prove_shared_multi_root<F, E, H>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&State<F, H>],
    weight_table: Vec<E>,
    claims: &[E],
) -> Result<SharedMultiRootProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    prove_shared_multi_root_inner::<F, E, H, rand::rngs::StdRng>(
        params,
        transcript,
        states,
        weight_table,
        claims,
        None,
        None,
    )
    .map(|(p, _, _)| p)
}

/// Zero-knowledge variant of `prove_shared_multi_root`: commits a fresh `E::D`-row joint-tree
/// uniform `E`-valued opening mask `mask_E = sum_d e_d m_d` before sampling `eta`, hiding all
/// initial sumcheck rounds, OOD evaluations, intermediate codewords, and `final_poly` with
/// exact one-time-pad uniformity over `E` while enforcing Shamir `q`-query RS codeword hiding.
pub fn prove_shared_multi_root_zk<F, E, H, R>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&State<F, H>],
    weight_table: Vec<E>,
    claims: &[E],
    rng: &mut R,
) -> Result<SharedMultiRootProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    prove_shared_multi_root_inner::<F, E, H, R>(
        params,
        transcript,
        states,
        weight_table,
        claims,
        Some(rng),
        None,
    )
    .map(|(p, _, _)| p)
}

/// Zero-knowledge OTP-blinded variant of `prove_shared_multi_root_zk` (full-transcript HVZK,
/// `z_IP = 0`): absorbs `masked_claims` (`claims[r] + claim_otps[r]`) and emits
/// `mask_claim + mask_otp`, returning `(proof, eta, sigma_otp)` where
/// `sigma_otp = eta^R * mask_otp + sum_{r<R} eta^r * claim_otps[r]`.
#[allow(clippy::too_many_arguments)]
pub fn prove_shared_multi_root_zk_blinded<F, E, H, R>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&State<F, H>],
    weight_table: Vec<E>,
    claims: &[E],
    masked_claims: &[E],
    claim_otps: &[E],
    mask_otp: E,
    rng: &mut R,
) -> Result<(SharedMultiRootProof<F, E, H::Output>, E, E), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    if masked_claims.len() != claims.len() || claim_otps.len() != claims.len() {
        return Err(Error("blinded shared multi-root OTP count mismatch"));
    }
    prove_shared_multi_root_inner::<F, E, H, R>(
        params,
        transcript,
        states,
        weight_table,
        claims,
        Some(rng),
        Some((masked_claims, claim_otps, mask_otp)),
    )
}

#[allow(clippy::too_many_arguments)]
fn prove_shared_multi_root_inner<F, E, H, R>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&State<F, H>],
    mut weight_table: Vec<E>,
    claims: &[E],
    zk_rng: Option<&mut R>,
    blinded: Option<(&[E], &[E], E)>,
) -> Result<(SharedMultiRootProof<F, E, H::Output>, E, E), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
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
    let mut tree_roots = Vec::with_capacity(num_roots);
    let mut group_indices = Vec::with_capacity(num_roots);
    let mut group_sizes = Vec::with_capacity(num_roots);
    for st in states {
        if st.evals.len() != expected_len {
            return Err(Error("shared multi-root table length mismatch"));
        }
        if st.context != context {
            return Err(Error("shared multi-root state context mismatch"));
        }
        roots.push(st.bound_root);
        tree_roots.push(st.tree.root);
        group_indices.push(st.group_index);
        group_sizes.push(st.group_size);
    }
    let groups = resolve_lift_groups(&tree_roots, &group_indices, &group_sizes)?;

    let claims_for_transcript = blinded.map_or(claims, |(mc, _, _)| mc);
    transcript.append_message(
        b"WHIR shared multi-root instance v2",
        &(
            context,
            &roots,
            &tree_roots,
            &group_indices,
            &group_sizes,
            claims_for_transcript,
        ),
    );

    // Optional fresh `E`-valued joint-tree opening mask (`E::D` uniform base-field rows).
    struct MaskData<F, E, H: Hash + Send + Sync> {
        evals_rows: Vec<Vec<F>>,
        codeword_rows: Vec<Vec<F>>,
        tree: MerkleTree<H>,
        claim: E,
    }
    let mask_data = if let Some(rng) = zk_rng {
        let k0 = params.folding_factors[0];
        let block_size = 1usize << k0;
        let revealed_max = params.queries[0] * block_size;
        let folded_rank = expected_len >> k0;
        if expected_len <= revealed_max + folded_rank + 2 * k0 + 1 {
            return Err(Error(
                "ZK WHIR domain too small for Shamir q-query hiding of opening mask + folded poly",
            ));
        }
        let ext_deg = E::D;
        let domain_len = params.domain_len(0);
        let domain_root = params.domain_root;
        let mask_rows: Vec<(Vec<F>, Vec<F>)> = mask_row_seeds(rng, ext_deg)
            .into_par_iter()
            .map(|s| {
                let mut r = rand::rngs::StdRng::from_seed(s);
                let ev = draw_mask_values(expected_len, &mut || F::random(&mut r));
                let mut coeffs = ev.clone();
                evals_to_monomial_coeffs_serial(&mut coeffs);
                let cw = fft_bit_reversed_ntt_serial_from_coeffs(&coeffs, domain_len, domain_root);
                let cw = canonical_codeword(cw);
                (ev, cw)
            })
            .collect();
        let (evals_rows, codeword_rows): (Vec<Vec<F>>, Vec<Vec<F>>) =
            mask_rows.into_iter().unzip();
        let num_blocks = domain_len / block_size;
        let leaves =
            hash_plain_group_leaves_8x::<F, H>(&context, &codeword_rows, block_size, num_blocks);
        let mut tree = MerkleTree::<H>::new();
        tree.generate(&leaves);
        let mut mask_claim = E::zero();
        for (d, row) in evals_rows.iter().enumerate() {
            let dot = E::dot_base(&weight_table, row);
            mask_claim += E::monomial(d) * dot;
        }
        let wire_mask_claim = match blinded {
            Some((_, _, mask_otp)) => (mask_claim + mask_otp).canonicalized(),
            None => mask_claim,
        };
        transcript.append_message(b"WHIR shared ZK mask v1", &(tree.root, wire_mask_claim));
        Some(MaskData {
            evals_rows,
            codeword_rows,
            tree,
            claim: mask_claim,
        })
    } else {
        None
    };

    let eta: E = transcript.get_challenge(b"WHIR shared multi-root eta v1");
    let mut eta_pows = Vec::with_capacity(num_roots + 1);
    let mut cur_eta = E::one();
    let mut sigma = E::zero();
    for &c in claims {
        eta_pows.push(cur_eta);
        sigma += cur_eta * c;
        cur_eta *= eta;
    }
    let eta_mask = cur_eta;
    let sigma_otp = if let Some((_, claim_otps, mask_otp)) = blinded {
        let mut s = eta_mask * mask_otp;
        for (r, &otp) in claim_otps.iter().enumerate() {
            s += eta_pows[r] * otp;
        }
        // Serialize only the field value, independent of the reduction history.
        let s = s.canonicalized();
        transcript.append_message(b"WHIR shared ZK blinded sigma_otp v1", &s);
        s
    } else {
        E::zero()
    };
    if let Some(ref md) = mask_data {
        sigma += eta_mask * md.claim;
    }

    let mut f_evals = vec![E::zero(); expected_len];
    let mut all_coeffs: Vec<E> = Vec::with_capacity(num_roots + E::D);
    let mut all_slices: Vec<&[F]> = Vec::with_capacity(num_roots + E::D);
    for (r, st) in states.iter().enumerate() {
        all_coeffs.push(eta_pows[r]);
        all_slices.push(&st.evals);
    }
    if let Some(ref md) = mask_data {
        for (d, row) in md.evals_rows.iter().enumerate() {
            all_coeffs.push(eta_mask * E::monomial(d));
            all_slices.push(row.as_slice());
        }
    }
    if expected_len >= 4096 {
        let tile = 256usize.min(expected_len);
        f_evals.par_chunks_mut(tile).enumerate().for_each_init(
            || Vec::<&[F]>::with_capacity(all_slices.len()),
            |tile_rows, (tile_idx, out)| {
                let j_start = tile_idx * tile;
                let j_end = j_start + out.len();
                tile_rows.clear();
                for &r in &all_slices {
                    tile_rows.push(&r[j_start..j_end]);
                }
                E::combine_base_rows(out, &all_coeffs, tile_rows);
            },
        );
    } else {
        E::combine_base_rows(&mut f_evals, &all_coeffs, &all_slices);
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
    let mut zk_mask_opening: Option<SharedZkMaskOpening<F, E, H::Output>> = None;
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;
    let mut prev_beep_post: Vec<(E, E)> = Vec::new();

    for round in 1..num_rounds {
        let m_i = params.round_vars(round);
        let domain_len_i = params.domain_len(round);
        let omega_i = params.domain_generator(round);
        let k_i = params.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i = hash_ext_blocks_8x::<E, H>(&context, round, &codeword_i, block_size_i);
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let mut beep_zs = Vec::new();
        let mut beep_ys = Vec::new();
        let mut beep_extra_ood_evals = Vec::new();
        let y_ood = if params.beep_samples >= 2 {
            // BEEP simultaneous OOD sampling (`BEEP.Scalar.Setup.main_thm`, Z = F^m):
            // draw all `m` OOD points BEFORE evaluating & absorbing replies in parallel!
            beep_zs.reserve(params.beep_samples);
            beep_zs.push(z_ood);
            for _ in 1..params.beep_samples {
                beep_zs.push(sample_ext_challenge::<F, E>(
                    transcript,
                    b"BEEP extra ood point v1",
                ));
            }
            beep_ys = beep_zs
                .par_iter()
                .map(|&zs| eval_multilinear_at_pow(&f_evals, zs, m_i).canonicalized())
                .collect();
            let y0 = beep_ys[0];
            beep_extra_ood_evals.extend_from_slice(&beep_ys[1..]);
            transcript.append_message(
                b"WHIR BEEP ood evals v2",
                &(round as u64, y0, &beep_extra_ood_evals),
            );
            y0
        } else {
            let y0 = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
            transcript.append_message(b"WHIR ood eval v1", &(round as u64, y0));
            y0
        };

        let round_pow_nonce = grind_pow::<H, E>(transcript, params.pow_bits);

        let prev_k = params.folding_factors[round - 1];
        let prev_domain_bits = params.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = params.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = params.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let (unique_indices, ranks) = ranked_queries(&query_indices);
        let folded_unique: Vec<E>;
        let mut ext_opening = None;

        if round == 1 {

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
            base_multiproofs = groups
                .iter()
                .map(|(_, members)| states[members[0]].tree.query_multi(&unique_indices))
                .collect();

            let mask_blocks_opt = if let Some(ref md) = mask_data {
                let ext_deg = E::D;
                let mb: Vec<Vec<F>> = unique_indices
                    .iter()
                    .map(|&block_idx| {
                        let start = block_idx * prev_block_size;
                        let mut flat = Vec::with_capacity(ext_deg * prev_block_size);
                        for cw in &md.codeword_rows {
                            flat.extend_from_slice(&cw[start..start + prev_block_size]);
                        }
                        flat
                    })
                    .collect();
                let mp = md.tree.query_multi(&unique_indices);
                let wire_claim = match blinded {
                    Some((_, _, mask_otp)) => (md.claim + mask_otp).canonicalized(),
                    None => md.claim,
                };
                zk_mask_opening = Some(SharedZkMaskOpening {
                    mask_tree_root: md.tree.root,
                    mask_claim: wire_claim,
                    mask_blocks: mb.clone(),
                    mask_multiproof: mp,
                });
                Some(mb)
            } else {
                None
            };

            folded_unique = unique_indices
                .par_iter()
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
                    if let Some(ref mb) = mask_blocks_opt {
                        let flat = &mb[u_pos];
                        let mut m_folded = E::zero();
                        for d in 0..E::D {
                            let blk = &flat[d * prev_block_size..(d + 1) * prev_block_size];
                            let fd = fold_block_base(
                                blk,
                                block_idx,
                                prev_domain_bits,
                                prev_omega,
                                &prev_alphas,
                            );
                            m_folded += E::monomial(d) * fd;
                        }
                        combined += eta_mask * m_folded;
                    }
                    combined
                })
                .collect();
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            let blocks: Vec<Vec<E>> = unique_indices
                .iter()
                .map(|&block_idx| {
                    let start = block_idx * prev_block_size;
                    prev_cw[start..start + prev_block_size].to_vec()
                })
                .collect();
            let multiproof = prev_t.query_multi(&unique_indices);
            folded_unique = unique_indices
                .par_iter()
                .enumerate()
                .map(|(u_pos, &block_idx)| {
                    fold_block_ext(
                        &blocks[u_pos],
                        block_idx,
                        prev_domain_bits,
                        prev_omega,
                        &prev_alphas,
                    )
                })
                .collect();
            ext_opening = Some(LiftExtMultiOpening { blocks, multiproof });
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut weight_table, z_ood, m_i, gamma_pow);
        for (&zs, &ys) in beep_zs.iter().skip(1).zip(beep_ys.iter().skip(1)) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * ys;
            add_pow_eq_table(&mut weight_table, zs, m_i, gamma_pow);
        }
        for &(pz, pb) in &prev_beep_post {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * pb;
            add_pow_eq_table(&mut weight_table, pz, m_i, gamma_pow);
        }

        let mut base_pts_and_scales = Vec::with_capacity(t_prev);
        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, rank) in query_indices.iter().zip(ranks) {
            let folded_val = folded_unique[rank];
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            );
            base_pts_and_scales.push((z_j, gamma_pow));
        }
        add_many_pow_eq_tables_base::<F, E>(&mut weight_table, &base_pts_and_scales, m_i);

        let (sumcheck_i, alphas_i, beep_fold_halves, post_zs, post_bs) =
            prove_sumcheck_rounds_beep(
                transcript,
                &mut f_evals,
                &mut weight_table,
                &mut sigma,
                k_i,
                round,
                &beep_zs,
                &beep_ys,
            );
        prev_beep_post = post_zs.into_iter().zip(post_bs).collect();

        rounds.push(LiftRoundProof {
            root: root_i,
            ood_eval: y_ood,
            beep_extra_ood_evals,
            beep_fold_halves,
            ext_opening,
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

    let mut final_ext_opening = None;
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
        base_multiproofs = groups
            .iter()
            .map(|(_, members)| states[members[0]].tree.query_multi(&unique_indices))
            .collect();
        if let Some(ref md) = mask_data {
            let ext_deg = E::D;
            let mb: Vec<Vec<F>> = unique_indices
                .iter()
                .map(|&block_idx| {
                    let start = block_idx * last_block_size;
                    let mut flat = Vec::with_capacity(ext_deg * last_block_size);
                    for cw in &md.codeword_rows {
                        flat.extend_from_slice(&cw[start..start + last_block_size]);
                    }
                    flat
                })
                .collect();
            let mp = md.tree.query_multi(&unique_indices);
            let wire_claim = match blinded {
                Some((_, _, mask_otp)) => (md.claim + mask_otp).canonicalized(),
                None => md.claim,
            };
            zk_mask_opening = Some(SharedZkMaskOpening {
                mask_tree_root: md.tree.root,
                mask_claim: wire_claim,
                mask_blocks: mb,
                mask_multiproof: mp,
            });
        }
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        let blocks: Vec<Vec<E>> = unique_indices
            .iter()
            .map(|&block_idx| {
                let start = block_idx * last_block_size;
                prev_cw[start..start + last_block_size].to_vec()
            })
            .collect();
        let multiproof = prev_t.query_multi(&unique_indices);
        final_ext_opening = Some(LiftExtMultiOpening { blocks, multiproof });
    }

    Ok((
        SharedMultiRootProof {
            tree_roots,
            group_indices,
            group_sizes,
            zk_mask: zk_mask_opening,
            initial_sumcheck,
            base_blocks,
            base_multiproofs,
            rounds,
            final_poly,
            final_ext_opening,
            pow_nonce,
        },
        eta,
        sigma_otp,
    ))
}

/// Verify a shared-weight multi-root WHIR proof across `R` commitments (non-ZK).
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
    verify_shared_multi_root_inner::<F, E, H, W>(
        params,
        transcript,
        commitments,
        claims,
        proof,
        false,
        None,
        eval_w0_on_final_cube,
    )
    .map(|_| ())
}

/// Verify a zero-knowledge shared-weight multi-root WHIR proof with `E`-valued opening mask.
pub fn verify_shared_multi_root_zk<F, E, H, W>(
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
    verify_shared_multi_root_inner::<F, E, H, W>(
        params,
        transcript,
        commitments,
        claims,
        proof,
        true,
        None,
        eval_w0_on_final_cube,
    )
    .map(|_| ())
}

/// Verify a zero-knowledge OTP-blinded shared-weight multi-root WHIR proof (`z_IP = 0`),
/// returning the drawn batch challenge `eta` so the caller can authenticate `sigma_otp`.
#[allow(clippy::too_many_arguments)]
pub fn verify_shared_multi_root_zk_blinded<F, E, H, W>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    masked_claims: &[E],
    sigma_otp: E,
    proof: &SharedMultiRootProof<F, E, H::Output>,
    eval_w0_on_final_cube: W,
) -> Result<E, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    verify_shared_multi_root_inner::<F, E, H, W>(
        params,
        transcript,
        commitments,
        masked_claims,
        proof,
        true,
        Some(sigma_otp),
        eval_w0_on_final_cube,
    )
}

// Carry the verifier's claim and its opening data together. Each step
// receives the previous successful return, including the last fold point.
struct WhirState<E> {
    sigma: E,
    previous: Vec<E>,
    alphas: Vec<E>,
    constraints: Vec<ShiftConstraint<E>>,
    post: Vec<(E, E)>,
}

fn whir_start<E: Copy>(batch: (Vec<E>, E), vars: usize, rounds: usize) -> WhirState<E> {
    let mut alphas = Vec::with_capacity(vars);
    alphas.extend_from_slice(&batch.0);
    WhirState {
        sigma: batch.1,
        previous: batch.0,
        alphas,
        constraints: Vec::with_capacity(rounds),
        post: Vec::new(),
    }
}

#[allow(clippy::type_complexity)]
fn whir_next<E: Copy>(
    state: WhirState<E>,
    constraint: ShiftConstraint<E>,
    batch: ((Vec<E>, E), Vec<E>, Vec<E>),
) -> WhirState<E> {
    let ((previous, sigma), zs, bs) = batch;
    let mut alphas = state.alphas;
    alphas.extend_from_slice(&previous);
    let mut constraints = state.constraints;
    constraints.push(constraint);
    let mut post = Vec::with_capacity(zs.len());
    let mut i = 0;
    while i < zs.len() && i < bs.len() {
        post.push((zs[i], bs[i]));
        i += 1;
    }
    WhirState { sigma, previous, alphas, constraints, post }
}

// At the terminal cube only 64 entries remain in the ordinary PQ128 profiles.
// Fold adjacent entries in place, consuming low-order coordinates first.
fn whir_tail_cube<E: Field>(poly: &[E], mut z: E, vars: usize) -> E {
    let mut values = poly.to_vec();
    let mut size = values.len();
    let mut layer = 0;
    while layer < vars {
        size /= 2;
        let mut j = 0;
        while j < size {
            let a = values[2 * j];
            values[j] = a + z * (values[2 * j + 1] - a);
            j += 1;
        }
        z = z * z;
        layer += 1;
    }
    values[0]
}

#[allow(clippy::too_many_arguments)]
fn whir_final_cosets<F: Field, E: AbstractExtensionField<F>>(
    blocks: &[Vec<E>],
    indices: &[usize],
    bits: usize,
    k: usize,
    omega: F,
    alphas: &[E],
    poly: &[E],
    vars: usize,
) -> bool {
    let folded_bits = bits - k;
    let folded_omega = pow_u64(omega, 1u64 << k);
    let mut pos = 0;
    let mut valid = true;
    while pos < indices.len() && valid {
        let idx = indices[pos];
        let actual = fold_block_ext(&blocks[pos], idx, bits, omega, alphas);
        let z = E::from_base(pow_u64(
            folded_omega,
            bit_reverse_index(idx, folded_bits) as u64,
        ));
        valid = actual == whir_tail_cube(poly, z, vars);
        pos += 1;
    }
    valid
}

// Contract a power-table contribution directly against the terminal
// polynomial. Multilinearity lets us evaluate the remaining coordinates
// here, avoiding a second weight table for every query.
fn whir_power_term<E: Field>(
    alphas: &[E],
    mut offset: usize,
    poly: &[E],
    vars: usize,
    mut z: E,
    mut factor: E,
) -> E {
    while offset < alphas.len() {
        factor = factor * eq_term(z, alphas[offset]);
        z = z * z;
        offset += 1;
    }
    factor * whir_tail_cube(poly, z, vars)
}

fn whir_contraction<E: Field>(
    state: &WhirState<E>,
    poly: &[E],
    vars: usize,
    weights: &[E],
) -> E {
    let mut lhs = E::zero();
    let mut j = 0;
    while j < poly.len() {
        lhs = lhs + poly[j] * weights[j];
        j += 1;
    }
    let mut i = 0;
    while i < state.constraints.len() {
        let c = &state.constraints[i];
        debug_assert_eq!(state.alphas.len() - c.var_offset, c.m_i - vars);
        let mut power = c.gamma;
        let mut t = 0;
        while t < c.points.len() {
            lhs = lhs + whir_power_term(&state.alphas, c.var_offset, poly, vars, c.points[t], power);
            power = power * c.gamma;
            t += 1;
        }
        i += 1;
    }
    lhs
}

fn whir_plain_total<E: Field>(
    state: &WhirState<E>,
    poly: &[E],
    vars: usize,
    weights: &[E],
) -> bool {
    if weights.len() != poly.len() {
        return false;
    }
    whir_contraction(state, poly, vars, weights) == state.sigma
}

#[allow(clippy::too_many_arguments)]
fn whir_lift_total<E: Field>(
    state: &WhirState<E>,
    poly: &[E],
    vars: usize,
    weights: &[E],
    alpha: E,
    gamma: E,
    beta: E,
    delta: E,
    extra: usize,
    extra_alphas: &[E],
    extra_gammas: &[E],
) -> bool {
    if weights.len() != poly.len() {
        return false;
    }
    let mut lhs = whir_contraction(state, poly, vars, weights);
    lhs = lhs + whir_power_term(&state.alphas, 0, poly, vars, alpha, gamma);
    lhs = lhs + whir_power_term(&state.alphas, 0, poly, vars, beta, delta);
    let mut i = 0;
    while i < extra {
        lhs = lhs + whir_power_term(&state.alphas, 0, poly, vars, extra_alphas[i], extra_gammas[i]);
        i += 1;
    }
    lhs == state.sigma
}

fn whir_additional<E: Copy + core::ops::Add<Output = E> + core::ops::Mul<Output = E>>(
    state: &WhirState<E>,
    gamma: E,
    beep_zs: &[E],
    beep_ys: &[E],
    mut points: Vec<E>,
    mut power: E,
    mut sigma: E,
) -> (Vec<E>, E, E) {
    let mut i = 1;
    while i < beep_zs.len() && i < beep_ys.len() {
        power = power * gamma;
        sigma = sigma + power * beep_ys[i];
        points.push(beep_zs[i]);
        i += 1;
    }
    let mut j = 0;
    while j < state.post.len() {
        power = power * gamma;
        sigma = sigma + power * state.post[j].1;
        points.push(state.post[j].0);
        j += 1;
    }
    (points, power, sigma)
}

// With a zero first folding factor the authenticated blocks have one
// base element per physical row, including in partially filled tables.
fn unit_response<F: Field, E: AbstractExtensionField<F>>(
    columns: &[Vec<Vec<F>>],
    weights: &[E],
    position: usize,
) -> E {
    let mut sum = E::zero();
    let mut row = 0;
    let mut table = 0;
    while table < columns.len() {
        let cells = &columns[table][position];
        let mut i = 0;
        while i < cells.len() {
            sum = sum + weights[row] * cells[i];
            row += 1;
            i += 1;
        }
        table += 1;
    }
    sum
}

// One output per authenticated unique query. The ordered ranks are
// applied later by whir_shift, including every repeated draw.
#[allow(clippy::too_many_arguments)]
fn whir_replies<F: Field, E: AbstractExtensionField<F>, O: Sync, M>(
    round: usize,
    tables: &RoundTables<'_, F, O>,
    mask: &Option<M>,
    weights: &[E],
    indices: &[usize],
    opening: &Option<LiftExtMultiOpening<E, O>>,
    domain_bits: usize,
    omega: F,
    previous: &[E],
    other_first: impl FnOnce() -> Vec<E>,
) -> Vec<E> {
    if round == 1 {
        if mask.is_some() || !previous.is_empty() {
            return other_first();
        }
        return (0..indices.len())
            .into_par_iter()
            .map(|i| unit_response(tables.columns, weights, i))
            .collect();
    }

    let opening = opening.as_ref().expect("checked WHIR extension opening");
    indices
        .par_iter()
        .enumerate()
        .map(|(i, &idx)| {
            fold_block_ext(&opening.blocks[i], idx, domain_bits, omega, previous)
        })
        .collect()
}

// Add the OOD term, any auxiliary BEEP terms and the coset replies in
// the *sampled* order. Ranks may repeat even though each leaf was opened once.
#[allow(clippy::too_many_arguments)]
fn whir_shift<F: Field, E: AbstractExtensionField<F>>(
    state: &WhirState<E>,
    z: E,
    y: E,
    gamma: E,
    queries: &[usize],
    ranks: &[usize],
    values: &[E],
    omega: F,
    k: usize,
    bits: usize,
    vars: usize,
    remaining: usize,
    beep_samples: usize,
    beep_zs: &[E],
    beep_ys: &[E],
) -> (E, ShiftConstraint<E>) {
    let mut points = Vec::with_capacity(
        1 + beep_samples.saturating_sub(1) + state.post.len() + queries.len(),
    );
    points.push(z);
    let mut power = gamma;
    let mut sigma = state.sigma + power * y;
    if beep_samples > 0 {
        (points, power, sigma) =
            whir_additional(state, gamma, beep_zs, beep_ys, points, power, sigma);
    }
    let folded_omega = pow_u64(omega, 1u64 << k);
    let mut i = 0;
    while i < queries.len() {
        power = power * gamma;
        sigma = sigma + power * values[ranks[i]];
        let exp = bit_reverse_index(queries[i], bits);
        points.push(E::from_base(pow_u64(folded_omega, exp as u64)));
        i += 1;
    }
    let constraint = ShiftConstraint {
        var_offset: vars - remaining,
        m_i: remaining,
        points,
        gamma,
    };
    (sigma, constraint)
}

// Batch the shared claims in commitment order. Keep the mask coefficient
// separate since the same power multiplies the optional opening mask.
fn shared_claim<F, E: Field, O>(
    claims: &[E],
    eta: E,
    mask: &Option<SharedZkMaskOpening<F, E, O>>,
    otp: Option<E>,
) -> (Vec<E>, E, E) {
    let mut powers = Vec::with_capacity(claims.len());
    let mut power = E::one();
    let mut sigma = E::zero();
    let mut i = 0;
    while i < claims.len() {
        powers.push(power);
        sigma = sigma + power * claims[i];
        power = power * eta;
        i += 1;
    }
    if let Some(zm) = mask {
        sigma = sigma + power * zm.mask_claim;
    }
    if let Some(s) = otp {
        sigma = sigma - s;
    }
    (powers, power, sigma)
}

#[allow(clippy::too_many_arguments)]
fn verify_shared_multi_root_inner<F, E, H, W>(
    params: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    claims: &[E],
    proof: &SharedMultiRootProof<F, E, H::Output>,
    expect_zk_mask: bool,
    blinded_sigma_otp: Option<E>,
    eval_w0_on_final_cube: W,
) -> Result<E, Error>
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
    if proof.tree_roots.len() != num_roots
        || proof.group_indices.len() != num_roots
        || proof.group_sizes.len() != num_roots
        || proof.base_blocks.len() != num_roots
    {
        return Err(Error("unexpected shared multi-root base opening table count"));
    }
    let groups = resolve_lift_groups(&proof.tree_roots, &proof.group_indices, &proof.group_sizes)?;
    if proof.base_multiproofs.len() != groups.len() {
        return Err(Error("unexpected shared multi-root group multiproof count"));
    }
    let roots = verify_table_roots::<H>(
        false,
        &context,
        commitments,
        &proof.tree_roots,
        &proof.group_indices,
        &proof.group_sizes,
        Error("shared multi-root commitment binding mismatch"),
    )?;
    transcript.append_message(
        b"WHIR shared multi-root instance v2",
        &(
            context,
            &roots,
            &proof.tree_roots,
            &proof.group_indices,
            &proof.group_sizes,
            claims,
        ),
    );

    let zk_mask = if expect_zk_mask {
        let zm = proof
            .zk_mask
            .as_ref()
            .ok_or(Error("missing shared multi-root ZK opening mask"))?;
        transcript.append_message(
            b"WHIR shared ZK mask v1",
            &(zm.mask_tree_root, zm.mask_claim),
        );
        Some(zm)
    } else {
        if proof.zk_mask.is_some() {
            return Err(Error("unexpected shared multi-root ZK mask in non-ZK mode"));
        }
        None
    };

    let eta: E = transcript.get_challenge(b"WHIR shared multi-root eta v1");
    let (eta_pows, eta_mask, initial) = shared_claim(claims, eta, &proof.zk_mask, blinded_sigma_otp);
    if let Some(s_otp) = blinded_sigma_otp {
        transcript.append_message(b"WHIR shared ZK blinded sigma_otp v1", &s_otp);
    }

    let k0 = params.folding_factors[0];
    let batch = verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, initial, k0, 0)?;
    let start = whir_start(batch, params.num_vars, num_rounds);

    let verify_round0_mask = |unique_indices: &[usize],
                                prev_folded_bits: usize,
                                prev_block_size: usize|
     -> Result<(), Error> {
        if let Some(zm) = zk_mask {
            let ext_deg = E::D;
            let expected_flat = ext_deg * prev_block_size;
            if zm.mask_blocks.len() != unique_indices.len() {
                return Err(Error("unexpected shared multi-root ZK mask block count"));
            }
            let mut leaf_hashes = Vec::with_capacity(unique_indices.len());
            for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
                let flat = &zm.mask_blocks[u_pos];
                if flat.len() != expected_flat {
                    return Err(Error("unexpected shared multi-root ZK mask block size"));
                }
                let blocks: Vec<&[F]> = (0..ext_deg)
                    .map(|d| &flat[d * prev_block_size..(d + 1) * prev_block_size])
                    .collect();
                leaf_hashes.push(hash_plain_group_leaf::<F, H>(&context, block_idx, &blocks));
            }
            if !MerkleTree::<H>::check_multi(
                &zm.mask_tree_root,
                prev_folded_bits,
                unique_indices,
                &leaf_hashes,
                &zm.mask_multiproof,
            ) {
                return Err(Error("invalid shared multi-root ZK mask Merkle multiproof"));
            }
        }
        Ok(())
    };

    let round_tables = RoundTables {
        extension_context: &context,
        context: &context,
        groups: &groups,
        columns: &proof.base_blocks,
        paths: &proof.base_multiproofs,
        heights: &[],
        lifted: false,
    };
    let mut verify_round = |round: usize,
                        rp: &LiftRoundProof<E, H::Output>,
                        k_i: usize,
                        beep_samples: usize,
                        rounds: &[LiftRoundProof<E, H::Output>],
                        params: &Parameters<F, E>,
                        input: &(&RoundTables<'_, F, H::Output>, &Option<SharedZkMaskOpening<F, E, H::Output>>, &[E]),
                        state: WhirState<E>| {
        let tables = input.0;
        let m_i = params.round_vars(round);

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");

        let expected_extra = beep_samples.saturating_sub(1);
        if rp.beep_extra_ood_evals.len() != expected_extra {
            return Err(Error("unexpected BEEP extra OOD eval count"));
        }
        let mut beep_zs = Vec::new();
        let mut beep_ys = Vec::new();
        if beep_samples >= 2 {
            beep_zs.reserve(beep_samples);
            beep_ys.reserve(beep_samples);
            beep_zs.push(z_ood);
            for _ in 1..beep_samples {
                beep_zs.push(sample_ext_challenge::<F, E>(
                    transcript,
                    b"BEEP extra ood point v1",
                ));
            }
            beep_ys.push(rp.ood_eval);
            beep_ys.extend_from_slice(&rp.beep_extra_ood_evals);
            transcript.append_message(
                b"WHIR BEEP ood evals v2",
                &(round as u64, rp.ood_eval, &rp.beep_extra_ood_evals),
            );
        } else {
            transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));
        }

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

        let (unique_indices, ranks) = ranked_queries(&query_indices);
        if round == 1 {
            if rp.ext_opening.is_some() {
                return Err(Error("unexpected extension openings in round 1"));
            }
            verify_table_paths::<F, H>(tables, &unique_indices, prev_folded_bits, prev_block_size)?;
            if input.1.is_some() {
                verify_round0_mask(&unique_indices, prev_folded_bits, prev_block_size)?;
            }
        } else {
            verify_ext_opening::<E, H>(
                tables.extension_context,
                round - 1,
                &rounds[round - 2].root,
                prev_folded_bits,
                prev_block_size,
                &unique_indices,
                &rp.ext_opening,
                (
                    Error("missing deduplicated extension opening"),
                    Error("unexpected deduplicated extension block count"),
                    Error("unexpected extension block size"),
                    Error("invalid intermediate extension Merkle multiproof"),
                ),
            )?;
        }

        let folded_unique = whir_replies(
            round,
            tables,
            input.1,
            input.2,
            &unique_indices,
            &rp.ext_opening,
            prev_domain_bits,
            prev_omega,
            &state.previous,
            || {
                unique_indices
                    .par_iter()
                    .enumerate()
                    .map(|(u_pos, &block_idx)| {
                        let mut combined = E::zero();
                        for r in 0..num_roots {
                            let folded = fold_block_base(
                                &proof.base_blocks[r][u_pos],
                                block_idx,
                                prev_domain_bits,
                                prev_omega,
                                &state.previous,
                            );
                            combined += eta_pows[r] * folded;
                        }
                        if let Some(zm) = zk_mask {
                            let flat = &zm.mask_blocks[u_pos];
                            let mut m_folded = E::zero();
                            for d in 0..E::D {
                                let blk = &flat[d * prev_block_size..(d + 1) * prev_block_size];
                                let fd = fold_block_base(
                                    blk,
                                    block_idx,
                                    prev_domain_bits,
                                    prev_omega,
                                    &state.previous,
                                );
                                m_folded += E::monomial(d) * fd;
                            }
                            combined += eta_mask * m_folded;
                        }
                        combined
                    })
                    .collect()
            },
        );

        let (shifted, constraint) = whir_shift(
            &state,
            z_ood,
            rp.ood_eval,
            gamma_i,
            &query_indices,
            &ranks,
            &folded_unique,
            prev_omega,
            prev_k,
            prev_folded_bits,
            params.num_vars,
            m_i,
            beep_samples,
            &beep_zs,
            &beep_ys,
        );
        let next = verify_sumcheck_rounds_beep(
            transcript,
            &rp.sumcheck,
            &rp.beep_fold_halves,
            shifted,
            k_i,
            round,
            beep_samples,
            &beep_zs,
            &beep_ys,
        )?;
        let state = whir_next(state, constraint, next);
        if round + 1 == num_rounds && !state.post.is_empty() {
            for &(fz, fb) in &state.post {
                if eval_multilinear_at_pow(&proof.final_poly, fz, params.final_vars) != fb {
                    return Err(Error("BEEP final DEEP fold consistency check failed"));
                }
            }
        }
        Ok(state)
    };
    let result = visit_whir_rounds(
        &proof.rounds,
        &params.folding_factors,
        params.beep_samples,
        params,
        &(&round_tables, &proof.zk_mask, eta_pows.as_slice()),
        &mut verify_round,
        start,
        Error("unexpected shared multi-root WHIR round count"),
    )?;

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
    let (unique_indices, _) = ranked_queries(&final_indices);

    if num_rounds == 1 {
        if proof.final_ext_opening.is_some() {
            return Err(Error("unexpected final extension openings"));
        }
        verify_table_paths::<F, H>(
            &round_tables,
            &unique_indices,
            last_folded_bits,
            last_block_size,
        )?;
        verify_round0_mask(&unique_indices, last_folded_bits, last_block_size)?;
        for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
            let mut combined = E::zero();
            for r in 0..num_roots {
                let folded = fold_block_base(
                    &proof.base_blocks[r][u_pos],
                    block_idx,
                    last_domain_bits,
                    last_omega,
                    &result.previous,
                );
                combined += eta_pows[r] * folded;
            }
            if let Some(zm) = zk_mask {
                let flat = &zm.mask_blocks[u_pos];
                let mut m_folded = E::zero();
                for d in 0..E::D {
                    let blk = &flat[d * last_block_size..(d + 1) * last_block_size];
                    let fd = fold_block_base(
                        blk,
                        block_idx,
                        last_domain_bits,
                        last_omega,
                        &result.previous,
                    );
                    m_folded += E::monomial(d) * fd;
                }
                combined += eta_mask * m_folded;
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
        let ext_op = verify_ext_opening::<E, H>(
            &context,
            last_round,
            &proof.rounds[last_round - 1].root,
            last_folded_bits,
            last_block_size,
            &unique_indices,
            &proof.final_ext_opening,
            (
                Error("missing deduplicated final extension opening"),
                Error("unexpected final extension block count"),
                Error("unexpected final extension block size"),
                Error("invalid final extension Merkle multiproof"),
            ),
        )?;
        if !whir_final_cosets(
            &ext_op.blocks,
            &unique_indices,
            last_domain_bits,
            last_k,
            last_omega,
            &result.previous,
            &proof.final_poly,
            params.final_vars,
        ) {
            return Err(Error("shared multi-root final coset consistency check failed"));
        }
    }

    let w_final = eval_w0_on_final_cube(&result.alphas)?;
    if w_final.len() != proof.final_poly.len() {
        return Err(Error("final weight cube length mismatch"));
    }
    if !whir_plain_total(
        &result,
        &proof.final_poly,
        params.final_vars,
        &w_final,
    ) {
        return Err(Error("shared multi-root final WHIR sumcheck check failed"));
    }
    Ok(eta)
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
        verify_sumcheck_in_place(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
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

        let alphas_i = verify_sumcheck_in_place(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);
    verify_pow::<H, E>(transcript, params.pow_bits, proof.pow_nonce)?;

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
    /// Final-round PoW grinding nonce (`0` when `pow_bits == 0`).
    pub pow_nonce: u64,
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
            canonical_codeword(fft_bit_reversed_ntt(&coeffs, domain_len, params.domain_root))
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
        let leaves_i = hash_ext_blocks_8x::<E, H>(&context, round, &codeword_i, block_size_i);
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
        pow_nonce,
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
        verify_sumcheck_in_place(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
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

        let alphas_i = verify_sumcheck_in_place(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
        all_alphas.extend_from_slice(&alphas_i);
        prev_alphas = alphas_i;
        prev_root = rp.root;
    }

    transcript.append_message(b"WHIR final poly v1", &proof.final_poly);
    verify_pow::<H, E>(transcript, params.pow_bits, proof.pow_nonce)?;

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

const WHIR_POW_DOMAIN_TAG: &[u8; 11] = b"WHIR-POW-v2";

fn grind_pow_chunk<H: Hash>(seed: &[u8; 32], start_nonce: u64, batches_of_8: usize, pow_bits: usize) -> Option<u64> {
    let mut bufs = [[0u8; 51]; 8];
    for buf in &mut bufs {
        buf[..11].copy_from_slice(WHIR_POW_DOMAIN_TAG);
        buf[11..43].copy_from_slice(seed);
    }
    for b in 0..batches_of_8 {
        let base = start_nonce.wrapping_add((b * 8) as u64);
        for lane in 0..8 {
            bufs[lane][43..51].copy_from_slice(&base.wrapping_add(lane as u64).to_le_bytes());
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
        if nonce != 0 {
            return Err(Error("non-zero WHIR PoW nonce when pow_bits == 0"));
        }
        return Ok(());
    }
    let mut seed = [0u8; 32];
    transcript.get_challenge_bytes(b"WHIR PoW seed v1", &mut seed);
    let mut hasher = H::new();
    hasher.update_hash_value(WHIR_POW_DOMAIN_TAG);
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
    /// Original logical variable count `m_0` (`evals.len() == 2^{m_0}`).
    pub logical_vars: usize,
    /// Underlying Shamir-safe padded WHIR state (`[f_evals || random_suffix]`).
    pub inner: State<F, H>,
}

impl<F, H: Hash + Send + Sync> ZkState<F, H> {
    /// Public hiding Merkle commitment root.
    pub fn commitment(&self) -> Commitment<H::Output> {
        self.inner.commitment()
    }
}

/// Zero-knowledge WHIR opening proof: Shamir-safe padded commitment opened via
/// `SharedMultiRootProof` with an `E`-valued joint-tree opening mask, deduplicated
/// Merkle multiproofs on every round, and full per-round PoW grinding.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkProof<F, E, O> {
    /// Original logical variable count `m_0` (`<= params_zk.num_vars - 1`).
    pub logical_vars: u32,
    /// Single deduplicated, PoW-enforced, `E`-masked WHIR proof on `f_zk + eta * mask_E`.
    pub whir_proof: SharedMultiRootProof<F, E, O>,
}

/// Commit a `2^{m_0}` witness polynomial with Shamir-safe uniform random base-field suffix
/// into a padded WHIR commitment (`R = 2^{params_zk.num_vars} - 2^{m_0} >= t_0 * 2^{k_0} + 32`).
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
    if params_zk.num_vars == 0 || evals.is_empty() || !evals.len().is_power_of_two() {
        return Err(Error("ZK WHIR requires power-of-two witness length"));
    }
    let full_len = 1usize << params_zk.num_vars;
    let logical_len = evals.len();
    if logical_len >= full_len {
        return Err(Error("ZK witness length must be strictly smaller than padded domain"));
    }
    let rand_suffix = full_len - logical_len;
    let revealed_max = params_zk.queries[0] * (1usize << params_zk.folding_factors[0]);
    if rand_suffix < revealed_max + 32 {
        return Err(Error(
            "ZK WHIR random suffix violates Shamir q-query hiding threshold (use Parameters::new_zk)",
        ));
    }
    let logical_vars = logical_len.ilog2() as usize;
    let mut padded = Vec::with_capacity(full_len);
    padded.extend_from_slice(evals);
    for _ in 0..rand_suffix {
        padded.push(F::random(rng));
    }
    let (comm, inner) = commit::<F, E, H>(params_zk, padded)?;
    Ok((comm, ZkState { logical_vars, inner }))
}

/// Prove `<f, weight_table> = claim` with Shamir-safe RS codeword hiding, `E`-valued
/// joint-tree opening mask, deduplicated Merkle multiproofs, and per-round PoW grinding.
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
    let logical_len = 1usize << state.logical_vars;
    if weight_table.len() != logical_len {
        return Err(Error("ZK weight length mismatch"));
    }
    let mut padded_w = vec![E::zero(); full_len];
    padded_w[..logical_len].copy_from_slice(weight_table);

    transcript.append_message(
        b"WHIR ZK instance v3",
        &(params_zk.context::<H>(), state.logical_vars as u64, claim),
    );
    let whir_proof = prove_shared_multi_root_zk::<F, E, H, R>(
        params_zk,
        transcript,
        &[&state.inner],
        padded_w,
        &[claim],
        rng,
    )?;
    Ok(ZkProof {
        logical_vars: state.logical_vars as u32,
        whir_proof,
    })
}

/// Verify a `ZkProof` given the trusted `expected_logical_vars` (`m_0`) and a callback
/// `eval_w(z_prefix)` evaluating the original `m_0`-variable weight polynomial at `z_prefix` (length `m_0`).
pub fn verify_zk<F, E, H, W>(
    params_zk: &Parameters<F, E>,
    transcript: &mut Transcript<E>,
    commitment: &Commitment<H::Output>,
    expected_logical_vars: usize,
    claim: E,
    proof: &ZkProof<F, E, H::Output>,
    mut eval_w: W,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnMut(&[E]) -> Result<E, Error>,
{
    let m0 = proof.logical_vars as usize;
    if m0 != expected_logical_vars || m0 >= params_zk.num_vars {
        return Err(Error("invalid ZK logical_vars"));
    }
    let full_len = 1usize << params_zk.num_vars;
    let logical_len = 1usize << m0;
    let revealed_max = params_zk.queries[0] * (1usize << params_zk.folding_factors[0]);
    if full_len - logical_len < revealed_max + 32 {
        return Err(Error("ZK WHIR parameters violate Shamir q-query hiding threshold"));
    }
    transcript.append_message(
        b"WHIR ZK instance v3",
        &(params_zk.context::<H>(), m0 as u64, claim),
    );
    let final_vars = params_zk.final_vars;
    let padded_vars = params_zk.num_vars;
    verify_shared_multi_root_zk::<F, E, H, _>(
        params_zk,
        transcript,
        &[commitment.clone()],
        &[claim],
        &proof.whir_proof,
        |all_alphas| {
            let final_len = 1usize << final_vars;
            let mut w_cube = vec![E::zero(); final_len];
            let mut full_pt = vec![E::zero(); padded_vars];
            let prefix_len = all_alphas.len();
            full_pt[..prefix_len].copy_from_slice(all_alphas);
            for b in 0..final_len {
                for bit in 0..final_vars {
                    full_pt[prefix_len + bit] = if (b >> bit) & 1 == 1 {
                        E::one()
                    } else {
                        E::zero()
                    };
                }
                // High-bit selector: prod_{j = m0..padded_vars} (1 - full_pt[j]).
                let mut high_sel = E::one();
                for &coord in &full_pt[m0..padded_vars] {
                    high_sel *= E::one() - coord;
                }
                if !high_sel.is_zero() {
                    w_cube[b] = high_sel * eval_w(&full_pt[..m0])?;
                }
            }
            Ok(w_cube)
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
    /// compact round-0 block size `k_0 = 2` (`4` elements/row -> halving `column_values`
    /// and VEIL `zk_tail_len` vs `k_0 = 3`).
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
            1,
            4,
            6,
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
    /// with `deg(R_i) < zk_tail_len`) inside the existing RS codeword domain, enforcing the
    /// Shamir `q`-query hiding threshold `q >= t_0 * 2^{k_0} + 16`.
    pub fn with_zk_tail(mut self, zk_tail_len: usize) -> Result<Self, Error> {
        let row_len = 1usize << self.inner.num_vars;
        let domain_len = self.inner.domain_len(0);
        if row_len + zk_tail_len > domain_len {
            return Err(Error("LiftWHIR zk_tail_len exceeds RS domain"));
        }
        if zk_tail_len > 0 {
            let ood_dof = (self.inner.beep_samples.max(2) * E::D).max(16);
            let min_q = self.inner.queries[0] * (1usize << self.inner.folding_factors[0]) + ood_dof;
            if zk_tail_len < min_q {
                return Err(Error("LiftWHIR zk_tail_len below Shamir q-query hiding threshold"));
            }
        }
        self.zk_tail_len = zk_tail_len;
        Ok(self)
    }

    /// Switch Round-0 leaf block size from `2^1 = 2` (`k_0 = 1`) to `2^0 = 1` (`k_0 = 0`),
    /// halving `LiftMultiRootProof.column_values` while keeping identical intermediate rates
    /// and query counts (`[0, 4, 4, 4]`, `domain_shifts = [0, 2, 2, 2]`).
    pub fn with_unit_columns(mut self) -> Result<Self, Error> {
        if self.zk_tail_len > 0 {
            return Err(Error("unit-column LiftWHIR is for non-hiding profiles"));
        }
        let row_vars = self.total_vars - self.lift_vars;
        let pow_bits = self.inner.pow_bits;
        let beep_samples = self.inner.beep_samples;
        let inner = Parameters::<F, E>::with_first_folding(
            row_vars,
            self.inner.blowup,
            self.inner.queries[0],
            0,
            4,
            6,
        )?
        .with_pow_bits(pow_bits)?
        .with_beep_samples(beep_samples)?;
        self.inner = inner;
        Ok(self)
    }

    /// Enable BEEP (`refs/2026-2930.pdf`) `m`-sample unbatched DEEP folding (`0` disables,
    /// `>= 2` enables `m` simultaneous DEEP samples per LiftWHIR round, e.g. `m = 5` for `E_3`/`E_5`).
    /// Compatible with VEIL/CFW26 `zk_tail_len > 0`: automatically ensures `zk_tail_len` covers
    /// all `m * E::D` OOD degrees of freedom for exact `z_IP = 0` HVZK!
    pub fn with_beep_samples(mut self, beep_samples: usize) -> Result<Self, Error> {
        self.inner = self.inner.with_beep_samples(beep_samples)?;
        if self.zk_tail_len > 0 {
            let ood_dof = (beep_samples.max(2) * E::D).max(16);
            let min_q = self.inner.queries[0] * (1usize << self.inner.folding_factors[0]) + ood_dof;
            if self.zk_tail_len < min_q {
                self = self.with_zk_tail(min_q)?;
            }
        }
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

/// Public deterministic LiftWHIR row-storage template for a `2^{lift_vars}`-row table.
/// Known statically from the public circuit geometry (never trusted from the prover):
/// only the unique non-zero physical rows `0..phys_rows` are NTT-encoded, Merkle-hashed,
/// and opened; `None` entries are structurally zero and repeated `Some(p)` entries share
/// physical row `p`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiftRowLayout {
    /// Number of unique physical rows stored and committed (`1 <= phys_rows <= row_map.len()`).
    pub phys_rows: usize,
    /// Mapping from each logical row `0..2^{lift_vars}` to `Some(phys_row)` or `None` (zero).
    pub row_map: Vec<Option<usize>>,
}

pub(crate) enum LiftMapIssue {
    Dimensions,
    Index,
    Unused,
}

impl LiftMapIssue {
    pub(crate) fn error(self) -> Error {
        match self {
            Self::Dimensions => Error("invalid LiftWHIR row layout dimensions"),
            Self::Index => Error("LiftWHIR row layout index out of range"),
            Self::Unused => Error("LiftWHIR row layout has unused physical row"),
        }
    }
}

fn mark_lift_rows(map: &[Option<usize>], n: usize) -> Option<Vec<bool>> {
    let mut seen = vec![false; n];
    let mut i = 0;
    while i < map.len() {
        let entry = map[i];
        if let Some(p) = entry {
            if p >= n {
                return None;
            }
            seen[p] = true;
        }
        i += 1;
    }
    Some(seen)
}

fn all_lift_rows_seen(seen: &[bool]) -> bool {
    let mut i = 0;
    while i < seen.len() {
        if !seen[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn lift_map_issue(layout: &LiftRowLayout) -> Option<LiftMapIssue> {
    let n = layout.phys_rows;
    if n == 0 || n > layout.row_map.len() {
        return Some(LiftMapIssue::Dimensions);
    }
    let Some(seen) = mark_lift_rows(&layout.row_map, n) else {
        return Some(LiftMapIssue::Index);
    };
    if !all_lift_rows_seen(&seen) {
        return Some(LiftMapIssue::Unused);
    }
    None
}

pub(crate) fn lift_maps_issue(layouts: &[LiftRowLayout]) -> Option<LiftMapIssue> {
    let mut i = 0;
    while i < layouts.len() {
        if let Some(issue) = lift_map_issue(&layouts[i]) {
            return Some(issue);
        }
        i += 1;
    }
    None
}

#[inline]
pub(crate) fn lift_read<T>(src: &[T], row: usize, width: usize) -> &[T] {
    &src[row * width..(row + 1) * width]
}

#[inline]
fn lift_write<T: Copy>(dst: &mut Vec<T>, row: usize, width: usize, src: &[T]) {
    dst[row * width..(row + 1) * width].copy_from_slice(src);
}

fn lift_expand<T: Copy>(
    layout: &LiftRowLayout,
    phys: &[T],
    width: usize,
    zero: T,
) -> Option<Vec<T>> {
    let Some(size) = layout.phys_rows.checked_mul(width) else {
        return None;
    };
    if phys.len() != size {
        return None;
    }
    let Some(len) = layout.row_map.len().checked_mul(width) else {
        return None;
    };
    let mut out = vec![zero; len];
    let mut i = 0;
    while i < layout.row_map.len() {
        let entry = layout.row_map[i];
        if let Some(p) = entry {
            if p >= layout.phys_rows {
                return None;
            }
            lift_write(&mut out, i, width, lift_read(phys, p, width));
        }
        i += 1;
    }
    Some(out)
}

#[inline]
pub(crate) fn lift_zero_row<F: Field>(row: &[F]) -> bool {
    let mut i = 0;
    while i < row.len() {
        if !row[i].is_zero() {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
pub(crate) fn lift_equal_rows<F: Field>(left: &[F], right: &[F]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !(left[i] == right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) enum LiftExtractError {
    Length,
    Zero,
    Duplicate,
}

impl LiftExtractError {
    pub(crate) fn error(self) -> Error {
        match self {
            LiftExtractError::Length => Error("LiftWHIR layout full table length mismatch"),
            LiftExtractError::Zero => Error("LiftWHIR layout expected zero logical row"),
            LiftExtractError::Duplicate => Error("LiftWHIR layout duplicated logical row mismatch"),
        }
    }
}

pub(crate) fn lift_extract<T: Copy, Z: Fn(&[T]) -> bool, E: Fn(&[T], &[T]) -> bool>(
    layout: &LiftRowLayout,
    full: &[T],
    width: usize,
    zero: T,
    is_zero: &Z,
    equal: &E,
) -> Result<Vec<T>, LiftExtractError> {
    let Some(len) = layout.row_map.len().checked_mul(width) else {
        return Err(LiftExtractError::Length);
    };
    if full.len() != len {
        return Err(LiftExtractError::Length);
    }
    let Some(size) = layout.phys_rows.checked_mul(width) else {
        return Err(LiftExtractError::Length);
    };
    let mut phys = vec![zero; size];
    let mut written = vec![false; layout.phys_rows];
    let mut i = 0;
    loop {
        if i == layout.row_map.len() {
            return Ok(phys);
        }
        let src = lift_read(full, i, width);
        let entry = layout.row_map[i];
        match entry {
            None => {
                if !is_zero(src) {
                    return Err(LiftExtractError::Zero);
                }
            }
            Some(p) => {
                if p >= layout.phys_rows {
                    return Err(LiftExtractError::Length);
                }
                if !written[p] {
                    lift_write(&mut phys, p, width, src);
                    written[p] = true;
                } else if !equal(lift_read(&phys, p, width), src) {
                    return Err(LiftExtractError::Duplicate);
                }
            }
        }
        i += 1;
    }
}

impl LiftRowLayout {
    /// Dense layout storing all `num_rows` logical rows physically (`0..num_rows`).
    pub fn dense(num_rows: usize) -> Self {
        Self {
            phys_rows: num_rows,
            row_map: (0..num_rows).map(Some).collect(),
        }
    }

    /// Deterministic `(full_padded, half_dup)` LiftWHIR layouts for a two-half `[pad(a), pad(b)]`
    /// PBS table with `lwe` active rounds inside `lwe.next_power_of_two()` padded rounds and
    /// `num_rows` total logical rows (`num_rows >= 2`, power of two):
    /// - `full_padded`: stores `2 * active_half` physical rows (`0..active_half` and
    ///   `half..half+active_half`), treating trailing zero-padding rows in each half as `None`.
    /// - `half_dup`: stores `active_half` physical rows (`0..active_half`), aliasing the second
    ///   half `half..half+active_half` directly onto the same `0..active_half` physical rows.
    pub fn pbs_padded_pair(lwe: usize, num_rows: usize) -> (Self, Self) {
        if num_rows < 2 || !num_rows.is_power_of_two() || lwe == 0 {
            let d = Self::dense(num_rows.max(1));
            return (d.clone(), d);
        }
        let half_rows = num_rows / 2;
        let padded_rounds = lwe.next_power_of_two();
        let active_half = (lwe * half_rows).div_ceil(padded_rounds).clamp(1, half_rows);
        let mut full_map = vec![None; num_rows];
        let mut dup_map = vec![None; num_rows];
        for r in 0..active_half {
            full_map[r] = Some(r);
            full_map[half_rows + r] = Some(active_half + r);
            dup_map[r] = Some(r);
            dup_map[half_rows + r] = Some(r);
        }
        (
            Self {
                phys_rows: 2 * active_half,
                row_map: full_map,
            },
            Self {
                phys_rows: active_half,
                row_map: dup_map,
            },
        )
    }

    /// Validated custom layout mapping `row_map.len()` logical rows onto `phys_rows` physical rows.
    pub fn new(phys_rows: usize, row_map: Vec<Option<usize>>) -> Result<Self, Error> {
        let layout = Self { phys_rows, row_map };
        if let Some(issue) = lift_map_issue(&layout) {
            return Err(issue.error());
        }
        Ok(layout)
    }

    /// Number of logical rows `2^{lift_vars}`.
    #[inline]
    pub fn logical_rows(&self) -> usize {
        self.row_map.len()
    }

    /// Extract the `phys_rows * row_len` physical rows from a full logical table, checking
    /// that every `None` row is identically zero and every duplicated `Some(p)` row matches!
    pub fn extract_physical_rows<F: Field>(
        &self,
        full_evals: &[F],
        row_len: usize,
    ) -> Result<Vec<F>, Error> {
        lift_extract(
            self,
            full_evals,
            row_len,
            F::zero(),
            &lift_zero_row,
            &lift_equal_rows,
        )
        .map_err(LiftExtractError::error)
    }

    /// Expand `phys_rows` width-`w` physical row evaluations into the full `logical_rows * w`
    /// flattened vector for top-level `lift_vars` evaluation (`None` rows expand to `0`).
    pub fn expand_row_evals<F: Field>(&self, phys_flat: &[F], w: usize) -> Result<Vec<F>, Error> {
        lift_expand(self, phys_flat, w, F::zero())
            .ok_or(Error("LiftWHIR layout physical row eval count mismatch"))
    }
}

/// Borrowed compact physical-row input for zero-expansion LiftWHIR group commit.
pub enum LiftCompactRowRef<'a, F> {
    /// Dense physical rows (`len == phys_rows * row_len`).
    Field(&'a [F]),
    /// Compact `u8` active prefix (`data.len() <= phys_rows * row_len`; trailing zeros implicit).
    U8 {
        /// Packed active `u8` (`0..255`) evaluations.
        data: &'a [u8],
        /// Number of physical rows in this LiftWHIR table.
        phys_rows: usize,
    },
    /// Split two-half field table (`lo` in rows `0..half_phys_rows`, `hi` in `half_phys_rows..2*half_phys_rows`).
    SplitField {
        /// Active prefix of the lower half (`0..half_phys_rows * row_len`).
        lo: &'a [F],
        /// Active prefix of the upper half (`0..half_phys_rows * row_len`).
        hi: &'a [F],
        /// Number of physical rows per half.
        half_phys_rows: usize,
    },
}

/// Owned compact restoration buffer moved into a suspended `LiftState` before opening.
pub enum LiftCompactRestore<F> {
    /// Dense physical-row base-field evaluations (`phys_rows * row_len`).
    Field(Vec<F>),
    /// Compact `u8` active prefix (`len <= phys_rows * row_len`, zero-padded implicitly).
    U8(Vec<u8>),
}

/// Build the 256-entry `u8 -> F` lookup table for compact LiftWHIR storage.
#[inline]
pub(crate) fn make_u8_lut<F: Field>() -> [F; 256] {
    let mut lut = [F::zero(); 256];
    let mut cur = F::zero();
    for slot in &mut lut {
        *slot = cur;
        cur += F::one();
    }
    lut
}

/// Prover-side retained state for a LiftWHIR-committed polynomial.
pub struct LiftState<F, E, H: Hash + Send + Sync> {
    /// Number of unique physical rows stored (`1 <= phys_rows <= params.num_rows`).
    pub phys_rows: usize,
    /// Compact physical Boolean hypercube evaluations (`phys_rows * 2^{row_vars}`).
    pub evals: Vec<F>,
    /// Optional compact `u8` (`0..255`) storage for active prefix of physical rows
    /// (`evals_u8.len() <= phys_rows * row_len`, trailing zeros implicit). When non-empty
    /// and `evals.is_empty()`, eliminates 8x `Vec<F>` expansion (`-24 GiB` at K=256, `-48 GiB` at K=512!).
    pub evals_u8: Vec<u8>,
    /// Per-row bit-reversed RS codewords (`phys_rows` vectors of length `N_row = 2^{row_vars} * blowup`).
    pub row_codewords: Vec<Vec<F>>,
    /// Single column-major Merkle tree over `N_row / 2^{k_0}` interleaved coset leaves
    /// (shared across all tables in a joint-tree group when `group_size > 1`).
    pub tree: Arc<MerkleTree<H>>,
    /// Index of this table inside its joint-tree group (`0` for standalone tables).
    pub group_index: u32,
    /// Number of tables sharing `tree` (`1` for standalone tables).
    pub group_size: u32,
    /// Public bound commitment root binding `(context, tree.root, group slot)`.
    pub bound_root: H::Output,
    /// Parameter digest bound at commit time.
    pub context: H::Output,
    /// Per-row random blinding tail coefficients `R_i[0..zk_tail_len]` (empty when non-ZK).
    pub zk_tails: Vec<Vec<F>>,
    /// Marker tying the state to the extension field `E`.
    pub(crate) _ext: PhantomData<E>,
}

impl<F, E, H: Hash + Send + Sync> LiftState<F, E, H> {
    /// Public bound commitment binding `(context, tree.root, group slot)`.
    pub fn commitment(&self) -> Commitment<H::Output> {
        Commitment {
            root: self.bound_root,
        }
    }
}

impl<F: Field, E: AbstractExtensionField<F>, H: Hash + Send + Sync> LiftState<F, E, H> {
    #[inline]
    pub(crate) fn is_u8(&self) -> bool {
        self.evals.is_empty() && !self.evals_u8.is_empty()
    }

    #[inline]
    pub(crate) fn has_evals(&self, row_len: usize) -> bool {
        self.evals.len() == self.phys_rows * row_len
            || (!self.evals_u8.is_empty() && self.evals_u8.len() <= self.phys_rows * row_len)
    }

    #[inline]
    pub(crate) fn row_u8_slice(&self, r: usize, row_len: usize) -> &[u8] {
        let start = (r * row_len).min(self.evals_u8.len());
        let end = ((r + 1) * row_len).min(self.evals_u8.len());
        &self.evals_u8[start..end]
    }

    #[inline]
    pub(crate) fn copy_tile_to_field(
        &self,
        r: usize,
        row_len: usize,
        start: usize,
        dst: &mut [F],
        u8_lut: &[F; 256],
    ) {
        if !self.is_u8() {
            let base = r * row_len + start;
            dst.copy_from_slice(&self.evals[base..base + dst.len()]);
            return;
        }
        let g_start = r * row_len + start;
        let len = dst.len();
        if g_start >= self.evals_u8.len() {
            dst.fill(F::zero());
            return;
        }
        let avail = (self.evals_u8.len() - g_start).min(len);
        let src = &self.evals_u8[g_start..g_start + avail];
        for (d, &b) in dst[..avail].iter_mut().zip(src.iter()) {
            *d = u8_lut[b as usize];
        }
        if avail < len {
            dst[avail..len].fill(F::zero());
        }
    }

    pub(crate) fn row_as_cow<'a>(
        &'a self,
        r: usize,
        row_len: usize,
        u8_lut: &[F; 256],
    ) -> std::borrow::Cow<'a, [F]> {
        if !self.is_u8() {
            std::borrow::Cow::Borrowed(&self.evals[r * row_len..(r + 1) * row_len])
        } else {
            let mut out = vec![F::zero(); row_len];
            let src = self.row_u8_slice(r, row_len);
            for (d, &b) in out[..src.len()].iter_mut().zip(src.iter()) {
                *d = u8_lut[b as usize];
            }
            std::borrow::Cow::Owned(out)
        }
    }

    pub(crate) fn dot_base_f_row(&self, r: usize, row_len: usize, w: &[F], u8_lut: &[F; 256]) -> F {
        if !self.is_u8() {
            return F::wide_dot_slice(&self.evals[r * row_len..(r + 1) * row_len], w);
        }
        let src = self.row_u8_slice(r, row_len);
        let mut acc = F::zero();
        let mut buf = [F::zero(); 1024];
        let mut off = 0usize;
        while off < src.len() {
            let chunk = (src.len() - off).min(1024);
            for (d, &b) in buf[..chunk].iter_mut().zip(&src[off..off + chunk]) {
                *d = u8_lut[b as usize];
            }
            acc += F::wide_dot_slice(&buf[..chunk], &w[off..off + chunk]);
            off += chunk;
        }
        acc
    }

    pub(crate) fn dot_base_row(&self, r: usize, row_len: usize, eq: &[E], u8_lut: &[F; 256]) -> E {
        if !self.is_u8() {
            return E::dot_base(eq, &self.evals[r * row_len..(r + 1) * row_len]);
        }
        let src = self.row_u8_slice(r, row_len);
        let mut acc = E::zero();
        let mut buf = [F::zero(); 1024];
        let mut off = 0usize;
        while off < src.len() {
            let chunk = (src.len() - off).min(1024);
            for (d, &b) in buf[..chunk].iter_mut().zip(&src[off..off + chunk]) {
                *d = u8_lut[b as usize];
            }
            acc += E::dot_base(&eq[off..off + chunk], &buf[..chunk]);
            off += chunk;
        }
        acc
    }

    pub(crate) fn dot_base_multi_row(
        &self,
        r: usize,
        row_len: usize,
        eqs: &[&[E]],
        u8_lut: &[F; 256],
    ) -> Vec<E> {
        if !self.is_u8() {
            return E::dot_base_multi(eqs, &self.evals[r * row_len..(r + 1) * row_len]);
        }
        let src = self.row_u8_slice(r, row_len);
        let mut acc = vec![E::zero(); eqs.len()];
        let mut buf = [F::zero(); 1024];
        let mut sub_eqs: Vec<&[E]> = Vec::with_capacity(eqs.len());
        let mut off = 0usize;
        while off < src.len() {
            let chunk = (src.len() - off).min(1024);
            for (d, &b) in buf[..chunk].iter_mut().zip(&src[off..off + chunk]) {
                *d = u8_lut[b as usize];
            }
            sub_eqs.clear();
            for &eq in eqs {
                sub_eqs.push(&eq[off..off + chunk]);
            }
            let part = E::dot_base_multi(&sub_eqs, &buf[..chunk]);
            for (a, p) in acc.iter_mut().zip(part) {
                *a += p;
            }
            off += chunk;
        }
        acc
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

// One coset block from a row of fixed-width little-endian field words.
#[inline]
fn lift_column_block(row: &[u8], index: usize, block_bytes: usize) -> &[u8] {
    let start = index * block_bytes;
    &row[start..start + block_bytes]
}

#[inline]
fn write_lift_bytes(buf: &mut [u8], pos: usize, bytes: &[u8]) {
    buf[pos..pos + bytes.len()].copy_from_slice(bytes);
}

// The last two u64 words of the header are the column index and element count.
#[inline]
fn set_lift_index(buf: &mut [u8], header_len: usize, index: usize) {
    write_lift_bytes(buf, header_len - 16, &(index as u64).to_le_bytes());
}

/// Hash `num_blocks` contiguous column-major LiftWHIR coset leaves starting at global index
/// `block_offset` using 8-way AVX-512 hashing and L2-blocked transpose tiles.
fn hash_lift_column_leaves_offset_8x<F: NTTField + Serialize, H: Hash + Send + Sync>(
    context: &H::Output,
    codewords: &[Vec<F>],
    block_size: usize,
    num_blocks: usize,
    block_offset: usize,
) -> Vec<H::Output> {
    let total_rows = codewords.len();
    let flat_elems = total_rows * block_size;
    if num_blocks >= 8 && num_blocks % 8 == 0 {
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        if let Some(wire_bytes) = F::FIXED_LE_BYTES {
            let elem_bytes = std::mem::size_of::<F>();
            let block_bytes = block_size * elem_bytes;
            let header_template = bincode::serde::encode_to_vec(
                &(b"LWH1", context, 0u64, flat_elems as u64),
                cfg,
            )
            .expect("LiftWHIR leaf header serialization");
            let header_len = header_template.len();
            let total_bytes = header_len + flat_elems * elem_bytes;
            let mut out = vec![H::Output::default(); num_blocks];
            const TILE_BLOCKS: usize = 32;
            // Use L1d-resident 8-leaf tile when `total_bytes >= 1536` (`total_rows >= 192`, e.g. K>=64):
            // 8 * 3.7 KiB = 29.6 KiB fits in L1d instead of thrashing 118 KiB across 32 buffers!
            if total_bytes < 1536 && num_blocks >= TILE_BLOCKS && num_blocks % TILE_BLOCKS == 0 {
                out.par_chunks_exact_mut(TILE_BLOCKS)
                    .enumerate()
                    .for_each_init(
                        || {
                            (0..TILE_BLOCKS)
                                .map(|_| {
                                    let mut v = vec![0u8; total_bytes];
                                    v[..header_len].copy_from_slice(&header_template);
                                    v
                                })
                                .collect::<Vec<Vec<u8>>>()
                        },
                        |bufs, (tile_idx, dst)| {
                            let tile_block_base = block_offset + tile_idx * TILE_BLOCKS;
                            for t in 0..TILE_BLOCKS {
                                let block_idx = tile_block_base + t;
                                set_lift_index(&mut bufs[t], header_len, block_idx);
                            }
                            let mut pos = header_len;
                            for cw in codewords {
                                let row_slice = lift_column_block(
                                    wire_bytes(cw), tile_idx, TILE_BLOCKS * block_bytes,
                                );
                                for t in 0..TILE_BLOCKS {
                                    let src = lift_column_block(row_slice, t, block_bytes);
                                    write_lift_bytes(&mut bufs[t], pos, src);
                                }
                                pos += block_bytes;
                            }
                            for g in 0..(TILE_BLOCKS / 8) {
                                let base = g * 8;
                                let refs: [&[u8]; 8] = std::array::from_fn(|lane| {
                                    &bufs[base + lane][..total_bytes]
                                });
                                let digests = H::hash_8x(refs);
                                dst[base..base + 8].copy_from_slice(&digests);
                            }
                        },
                    );
                return out;
            }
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
                            let block_idx = block_offset + group_idx * 8 + lane;
                            set_lift_index(&mut bufs[lane], header_len, block_idx);
                        }
                        let mut pos = header_len;
                        let group_base = group_idx * 8;
                        if block_bytes == 8 {
                            for cw in codewords {
                                let row_bytes = wire_bytes(cw);
                                let base_off = group_base * 8;
                                let src = &row_bytes[base_off..base_off + 64];
                                for lane in 0..8 {
                                    write_lift_bytes(
                                        &mut bufs[lane],
                                        pos,
                                        &src[lane * 8..(lane + 1) * 8],
                                    );
                                }
                                pos += 8;
                            }
                        } else {
                            for cw in codewords {
                                let row_bytes = wire_bytes(cw);
                                for lane in 0..8 {
                                    let src = lift_column_block(
                                        row_bytes,
                                        group_base + lane,
                                        block_bytes,
                                    );
                                    write_lift_bytes(&mut bufs[lane], pos, src);
                                }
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
                        let local_idx = group_idx * 8 + lane;
                        let block_idx = block_offset + local_idx;
                        let start = local_idx * block_size;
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
                |flat, local_idx| {
                    let start = local_idx * block_size;
                    flat.clear();
                    for cw in codewords {
                        flat.extend_from_slice(&cw[start..start + block_size]);
                    }
                    hash_lift_column_leaf::<F, H>(context, block_offset + local_idx, flat)
                },
            )
            .collect()
    }
}

/// Hash all `num_blocks` column-major LiftWHIR coset leaves in parallel using 8-way
/// AVX-512 hashing and zero-copy direct byte serialization.
fn hash_lift_column_leaves_8x<F: NTTField + Serialize, H: Hash + Send + Sync>(
    context: &H::Output,
    codewords: &[Vec<F>],
    block_size: usize,
    num_blocks: usize,
) -> Vec<H::Output> {
    hash_lift_column_leaves_offset_8x::<F, H>(context, codewords, block_size, num_blocks, 0)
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

// Keep the exact tuple passed to the fixed-width serializer visible to extraction.
fn bind_lift_root<T, S, G>(
    context: &T,
    tree_root: &T,
    group_index: u32,
    group_size: u32,
    single: S,
    group: G,
) -> T
where
    S: Fn((&[u8], &T, &T)) -> T,
    G: Fn((&[u8], &T, &T, u32, u32)) -> T,
{
    if group_size == 1 && group_index == 0 {
        single((
            b"HasteBoots LiftWHIR bound root v2".as_slice(),
            context,
            tree_root,
        ))
    } else {
        group((
            b"HasteBoots LiftWHIR group bound root v2".as_slice(),
            context,
            tree_root,
            group_index,
            group_size,
        ))
    }
}

fn compute_lift_bound_root<H: Hash>(
    context: &H::Output,
    tree_root: &H::Output,
) -> H::Output {
    compute_lift_bound_root_for::<H>(context, tree_root, 0, 1)
}

fn compute_lift_bound_root_for<H: Hash>(
    context: &H::Output,
    tree_root: &H::Output,
    group_index: u32,
    group_size: u32,
) -> H::Output {
    bind_lift_root(
        context,
        tree_root,
        group_index,
        group_size,
        |fields| hash_value_fixed::<H, _>(&fields),
        |fields| hash_value_fixed::<H, _>(&fields),
    )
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
    let (commitment, (_, state)) =
        lift_commit_one_retaining::<F, E, H, R, _>(params, ((), evals), rng)?;
    Ok((commitment, state))
}

// The root callback and retained state use the same checked group coordinates.
#[inline]
fn finish_lift_slot<F, E, H: Hash + Send + Sync, T, B: Fn(u32, u32) -> H::Output>(
    input: (T, Vec<F>),
    shape: (usize, usize),
    group: (usize, usize),
    tree: Arc<MerkleTree<H>>,
    context: H::Output,
    zk_tails: Vec<Vec<F>>,
    bind: B,
) -> Option<(Commitment<H::Output>, (T, LiftState<F, E, H>))> {
    let (owner, evals) = input;
    let (phys_rows, row_len) = shape;
    let (index, count) = group;
    if index >= count || count > u32::MAX as usize {
        return None;
    }
    if phys_rows == 0 || row_len == 0 {
        return None;
    }
    let Some(words) = phys_rows.checked_mul(row_len) else {
        return None;
    };
    if !evals.is_empty() && words != evals.len() {
        return None;
    }
    let group_index = index as u32;
    let group_size = count as u32;
    let bound_root = bind(group_index, group_size);
    let state = LiftState {
        phys_rows,
        evals,
        evals_u8: Vec::new(),
        row_codewords: Vec::new(),
        tree,
        group_index,
        group_size,
        bound_root,
        context,
        zk_tails,
        _ext: PhantomData,
    };
    Some((Commitment { root: bound_root }, (owner, state)))
}

fn lift_commit_one_retaining<F, E, H, R, T>(
    params: &LiftParameters<F, E>,
    input: (T, Vec<F>),
    rng: Option<&mut R>,
) -> Result<(Commitment<H::Output>, (T, LiftState<F, E, H>)), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    let (owner, evals) = input;
    let row_len = 1usize << params.inner.num_vars;
    if evals.is_empty() || evals.len() % row_len != 0 {
        return Err(Error("LiftWHIR evaluation length mismatch"));
    }
    let phys_rows = evals.len() / row_len;
    if phys_rows == 0 || phys_rows > params.num_rows {
        return Err(Error("LiftWHIR physical row count out of range"));
    }
    let context = params.context::<H>();
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;
    let q = params.zk_tail_len;
    let row_seeds = if q > 0 {
        let rng = rng.ok_or(Error("LiftWHIR zk_tail_len > 0 requires cryptographic RNG"))?;
        Some(mask_row_seeds(rng, phys_rows))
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
            let tail = if let Some(seeds) = &row_seeds {
                let mut row_rng = rand::rngs::StdRng::from_seed(seeds[row_idx]);
                draw_lift_tail(&mut coeffs, q, &mut || F::random(&mut row_rng))
            } else {
                Vec::new()
            };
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
    // Drop full RS codewords immediately before allocating the Merkle tree to cut peak RAM;
    // the <= t_0 queried coset blocks are recomputed on the fly during `lift_prove*`.
    drop(row_codewords);

    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    drop(leaves);
    let tree_root = tree.root;
    finish_lift_slot::<F, E, H, _, _>(
        (owner, evals),
        (phys_rows, row_len),
        (0, 1),
        Arc::new(tree),
        context,
        zk_tails,
        |index, size| compute_lift_bound_root_for::<H>(&context, &tree_root, index, size),
    )
    .ok_or(Error("invalid LiftWHIR slot"))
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
    let inputs = evals_list.into_iter().map(|evals| ((), evals)).collect();
    let (comms, states) = lift_commit_group_retaining::<F, E, H, R, _>(params, inputs, rng)?;
    Ok((comms, states.into_iter().map(|(_, state)| state).collect()))
}

// Keep the flattened offset alongside the row count for the later mask move.
fn append_lift_rows(
    row_map: &mut Vec<(usize, usize)>,
    group: usize,
    rows: usize,
) -> (usize, usize) {
    let start = row_map.len();
    let mut row = 0;
    while row < rows {
        row_map.push((group, row));
        row += 1;
    }
    (start, rows)
}

#[derive(Debug, PartialEq, Eq)]
enum LiftGroupError {
    Length,
    Count,
}

// Both consumers use this order: the encoder indexes row_map, and the
// opening states take their masks from the matching ranges.
fn plan_lift_group<F, T>(
    inputs: &[(T, Vec<F>)],
    width: usize,
    limit: usize,
) -> Result<(Vec<(usize, usize)>, Vec<(usize, usize)>), LiftGroupError> {
    if width == 0 {
        return Err(LiftGroupError::Length);
    }
    let mut ranges = Vec::with_capacity(inputs.len());
    let mut row_map = Vec::new();
    let mut g = 0;
    while g < inputs.len() {
        let words = inputs[g].1.len();
        if words == 0 || words % width != 0 {
            return Err(LiftGroupError::Length);
        }
        let rows = words / width;
        if rows > limit || rows > usize::MAX - row_map.len() {
            return Err(LiftGroupError::Count);
        }
        ranges.push(append_lift_rows(&mut row_map, g, rows));
        g += 1;
    }
    Ok((ranges, row_map))
}

// Draw in physical row order before entering Rayon. Each worker receives a
// fresh seed instead of a row-index modification of a common key.
fn draw_mask_values<T, D: FnMut() -> T>(count: usize, draw: &mut D) -> Vec<T> {
    let mut values = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        values.push(draw());
        i += 1;
    }
    values
}

fn mask_row_seeds<R: RngCore + CryptoRng + ?Sized>(rng: &mut R, count: usize) -> Vec<[u8; 32]> {
    draw_mask_values(count, &mut || {
        let mut seed = [0u8; 32];
        rng.fill_bytes(&mut seed);
        seed
    })
}

fn draw_lift_tail<F: Copy, D: FnMut() -> F>(
    coeffs: &mut Vec<F>,
    q: usize,
    draw: &mut D,
) -> Vec<F> {
    let mut tail = Vec::with_capacity(q);
    let mut i = 0;
    while i < q {
        let value = draw();
        tail.push(value);
        coeffs.push(value);
        i += 1;
    }
    tail
}

const LIFT_ROW_BATCH: usize = 16;

fn lift_batch_count(total: usize) -> usize {
    if total == 0 {
        return 0;
    }
    (total - 1) / LIFT_ROW_BATCH + 1
}

// The backend supplies an index below lift_batch_count(total). Check
// the remaining span before adding so the last endpoint always fits.
fn lift_batch_range(total: usize, index: usize) -> (usize, usize) {
    let start = index * LIFT_ROW_BATCH;
    let end = if total - start < LIFT_ROW_BATCH {
        total
    } else {
        start + LIFT_ROW_BATCH
    };
    (start, end)
}

// Move a masked batch into its global row interval. The same operation
// handles a single full batch when streaming is unavailable.
fn place_lift_batch<F>(
    mut encoded: Vec<(Vec<F>, Vec<F>)>,
    flat: &mut Vec<Vec<F>>,
    start: usize,
) -> Vec<Vec<F>> {
    let mut codewords = Vec::with_capacity(encoded.len());
    let mut i = 0;
    while i < encoded.len() {
        let (cw, tail) = std::mem::replace(&mut encoded[i], (Vec::new(), Vec::new()));
        codewords.push(cw);
        flat[start + i] = tail;
        i += 1;
    }
    codewords
}

// Move one table's masks in the same flattened order used by encode_row.
fn take_lift_tails<F>(
    flat: &mut Vec<Vec<F>>,
    start: usize,
    rows: usize,
    q: usize,
) -> Option<Vec<Vec<F>>> {
    if q == 0 {
        return if flat.len() == 0 { Some(Vec::new()) } else { None };
    }
    if start > flat.len() || rows > flat.len() - start {
        return None;
    }
    let mut tails = Vec::with_capacity(rows);
    let mut i = 0;
    while i < rows {
        let tail = std::mem::replace(&mut flat[start + i], Vec::new());
        if tail.len() != q {
            return None;
        }
        tails.push(tail);
        i += 1;
    }
    Some(tails)
}

#[derive(Debug, PartialEq, Eq)]
enum LiftAssemblyError {
    Masks,
    Slot,
}

// Consume each input once, pairing its own mask block with both outputs.
fn assemble_lift_group<I, F, C, S, B>(
    inputs: Vec<I>,
    plan: &[(usize, usize)],
    mut flat: Vec<Vec<F>>,
    q: usize,
    finish: B,
) -> Result<(Vec<C>, Vec<S>), LiftAssemblyError>
where
    B: Fn(I, usize, usize, usize, Vec<Vec<F>>) -> Option<(C, S)>,
{
    let size = inputs.len();
    if plan.len() != size {
        return Err(LiftAssemblyError::Slot);
    }
    let mut comms = Vec::with_capacity(size);
    let mut states = Vec::with_capacity(size);
    let mut i = 0;
    let mut iter = inputs.into_iter();
    loop {
        let Some(input) = iter.next() else {
            break Ok((comms, states));
        };
        let (start, rows) = plan[i];
        let Some(tails) = take_lift_tails(&mut flat, start, rows, q) else {
            break Err(LiftAssemblyError::Masks);
        };
        let Some((commitment, state)) = finish(input, rows, i, size, tails) else {
            break Err(LiftAssemblyError::Slot);
        };
        comms.push(commitment);
        states.push(state);
        i += 1;
    }
}

/// Keep each owner attached to its evaluation buffer across parallel encoding,
/// tree construction and the final move into the prover state.
pub(crate) fn lift_commit_group_retaining<F, E, H, R, T: Sync + Send>(
    params: &LiftParameters<F, E>,
    evals_list: Vec<(T, Vec<F>)>,
    rng: Option<&mut R>,
) -> Result<(Vec<Commitment<H::Output>>, Vec<(T, LiftState<F, E, H>)>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    lift_commit_group_retaining_ex(params, evals_list, rng, true)
}

/// Same as `lift_commit_group_retaining`, with `keep_evals = false` skipping the post-commit
/// inverse Möbius restoration (`monomial_coeffs_to_evals_serial`) and dropping `evals` BEFORE
/// Merkle tree generation when the caller will reconstruct `evals` on demand for opening.
pub(crate) fn lift_commit_group_retaining_ex<F, E, H, R, T: Sync + Send>(
    params: &LiftParameters<F, E>,
    mut evals_list: Vec<(T, Vec<F>)>,
    rng: Option<&mut R>,
    keep_evals: bool,
) -> Result<(Vec<Commitment<H::Output>>, Vec<(T, LiftState<F, E, H>)>), Error>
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
        let input = evals_list.into_iter().next().unwrap();
        let (c, retained) = lift_commit_one_retaining::<F, E, H, R, _>(params, input, rng)?;
        return Ok((vec![c], vec![retained]));
    }
    if group_size > u32::MAX as usize {
        return Err(Error("LiftWHIR group size exceeds commitment format"));
    }
    let context = params.context::<H>();
    let row_len = 1usize << params.inner.num_vars;
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;
    let (table_phys_rows, row_map) = plan_lift_group(&evals_list, row_len, params.num_rows)
        .map_err(|e| match e {
            LiftGroupError::Length => Error("LiftWHIR group evaluation length mismatch"),
            LiftGroupError::Count => Error("LiftWHIR group physical row count out of range"),
        })?;
    let total_rows = row_map.len();
    let q = params.zk_tail_len;
    let row_seeds = if q > 0 {
        let rng = rng.ok_or(Error("LiftWHIR group zk_tail_len > 0 requires cryptographic RNG"))?;
        Some(mask_row_seeds(rng, total_rows))
    } else {
        None
    };

    let k0 = params.inner.folding_factors[0];
    let block_size = 1usize << k0;
    let num_blocks = row_domain_len / block_size;
    if row_domain_len >= 64 {
        let max_log = row_domain_len.ilog2().min(28);
        for log in 5..max_log {
            let _ = F::init_ntt_table(log);
        }
    }

    // Row-batched low-RAM streaming commit: encodes `LIFT_ROW_BATCH` (16) rows at a time (~128 MiB)
    // and streams them into compact 8-way AVX-512 hashers (~84 MiB), cutting peak RAM from
    // ~768 MiB -> ~212 MiB (-556 MiB!) while preserving bit-for-bit identical Merkle roots!
    let encode_row = |idx: usize| -> (Vec<F>, Vec<F>) {
        let (g, r) = row_map[idx];
        let src = &evals_list[g].1[r * row_len..(r + 1) * row_len];
        if let Some(seeds) = &row_seeds {
            let mut coeffs = Vec::with_capacity(row_len + q);
            coeffs.extend_from_slice(src);
            evals_to_monomial_coeffs_serial(&mut coeffs);
            let mut row_rng = rand::rngs::StdRng::from_seed(seeds[idx]);
            let tail = draw_lift_tail(&mut coeffs, q, &mut || F::random(&mut row_rng));
            let cw = fft_bit_reversed_ntt_serial_from_coeffs(&coeffs, row_domain_len, row_root);
            (cw, tail)
        } else {
            let mut cw = vec![F::zero(); row_domain_len];
            cw[..row_len].copy_from_slice(src);
            evals_to_monomial_coeffs_serial(&mut cw[..row_len]);
            fft_bit_reversed_ntt_zero_padded_inplace(&mut cw, row_len, row_root);
            (cw, Vec::new())
        }
    };

    let mut flat_tails: Vec<Vec<F>> = if q > 0 {
        vec![Vec::new(); total_rows]
    } else {
        Vec::new()
    };
    // In cache mode the full batch is hashed once, then moved into the
    // corresponding states in the same table-major order as row_map.
    let cache = cfg!(feature = "lift-codeword-cache");
    let mut cached = Vec::new();
    let coset_stream = if !cache {
        choose_lift_coset_count(
            total_rows,
            row_len,
            row_domain_len,
            block_size,
            std::mem::size_of::<F>(),
            !keep_evals,
        )
    } else {
        None
    };

    let leaves: Vec<H::Output> = if let Some(num_cosets) = coset_stream {
        // Streaming coset-chunked RS LDE + Merkle leaf hashing:
        // Works for EVERY hash suite (BLAKE3, SHAKE256, SHA-512) with ZERO streaming hasher
        // state vector and <= 0.5-1 GiB peak coset buffer. When `q == 0`, transforms `evals_list`
        // IN-PLACE via Möbius + exact inverse Möbius, eliminating the `all_coeffs` copy
        // (`-7.5 GiB` at K=64, `-15.0 GiB` at K=128!).
        let coset_len = row_domain_len / num_cosets;
        let coset_blocks = num_blocks / num_cosets;
        let mut coset_bufs: Vec<Vec<F>> = (0..total_rows)
            .into_par_iter()
            .map(|_| vec![F::zero(); coset_len])
            .collect();
        let mut all_leaves = vec![H::Output::default(); num_blocks];
        if q == 0 {
            evals_list.par_iter_mut().for_each(|(_, evals)| {
                evals.par_chunks_exact_mut(row_len).for_each(|row| {
                    evals_to_monomial_coeffs_serial(row);
                });
            });
            for coset_idx in 0..num_cosets {
                coset_bufs
                    .par_iter_mut()
                    .enumerate()
                    .for_each(|(idx, buf)| {
                        let (g, r) = row_map[idx];
                        let coeffs = &evals_list[g].1[r * row_len..(r + 1) * row_len];
                        eval_coset_bit_reversed_ntt_from_coeffs_into(
                            coeffs,
                            row_domain_len,
                            row_root,
                            coset_idx,
                            num_cosets,
                            buf,
                        );
                    });
                let block_off = coset_idx * coset_blocks;
                let part = hash_lift_column_leaves_offset_8x::<F, H>(
                    &context,
                    &coset_bufs,
                    block_size,
                    coset_blocks,
                    block_off,
                );
                all_leaves[block_off..block_off + coset_blocks].copy_from_slice(&part);
            }
            drop(coset_bufs);
            if keep_evals {
                evals_list.par_iter_mut().for_each(|(_, evals)| {
                    evals.par_chunks_exact_mut(row_len).for_each(|row| {
                        monomial_coeffs_to_evals_serial(row);
                    });
                });
            } else {
                for (_, evals) in &mut evals_list {
                    *evals = Vec::new();
                }
            }
            all_leaves
        } else {
            // Wave-10 zero-copy ZK LiftWHIR commit: transform `evals_list` IN-PLACE via Möbius,
            // generate ONLY the tiny `q`-element `flat_tails` (`32 KiB/row`), evaluate each coset
            // via `eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into` (`-15 GiB` RAM at K=128
            // + 4 GiB coset budget!), then restore or drop `evals_list` identically to `q == 0`!
            evals_list.par_iter_mut().for_each(|(_, evals)| {
                evals.par_chunks_exact_mut(row_len).for_each(|row| {
                    evals_to_monomial_coeffs_serial(row);
                });
            });
            flat_tails = (0..total_rows)
                .into_par_iter()
                .map(|idx| {
                    if let Some(seeds) = &row_seeds {
                        let mut row_rng = rand::rngs::StdRng::from_seed(seeds[idx]);
                        (0..q).map(|_| F::random(&mut row_rng)).collect()
                    } else {
                        Vec::new()
                    }
                })
                .collect();
            for coset_idx in 0..num_cosets {
                coset_bufs
                    .par_iter_mut()
                    .enumerate()
                    .for_each(|(idx, buf)| {
                        let (g, r) = row_map[idx];
                        let base_coeffs = &evals_list[g].1[r * row_len..(r + 1) * row_len];
                        let tail_coeffs = &flat_tails[idx];
                        eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into(
                            base_coeffs,
                            tail_coeffs,
                            row_domain_len,
                            row_root,
                            coset_idx,
                            num_cosets,
                            buf,
                        );
                    });
                let block_off = coset_idx * coset_blocks;
                let part = hash_lift_column_leaves_offset_8x::<F, H>(
                    &context,
                    &coset_bufs,
                    block_size,
                    coset_blocks,
                    block_off,
                );
                all_leaves[block_off..block_off + coset_blocks].copy_from_slice(&part);
            }
            drop(coset_bufs);
            if keep_evals {
                evals_list.par_iter_mut().for_each(|(_, evals)| {
                    evals.par_chunks_exact_mut(row_len).for_each(|row| {
                        monomial_coeffs_to_evals_serial(row);
                    });
                });
            } else {
                for (_, evals) in &mut evals_list {
                    *evals = Vec::new();
                }
            }
            all_leaves
        }
    } else {
        let streamed_leaves: Option<Vec<H::Output>> =
            if let Some(wire_bytes) = F::FIXED_LE_BYTES.filter(|_| {
                !cache
                    && total_rows > LIFT_ROW_BATCH
                    && num_blocks >= 8
                    && num_blocks % 8 == 0
                    && num_blocks <= 8_388_608
            }) {
                let cfg = bincode::config::standard().with_fixed_int_encoding();
                let elem_bytes = std::mem::size_of::<F>();
                let block_bytes = block_size * elem_bytes;
                let flat_elems = total_rows * block_size;
                let header_template = bincode::serde::encode_to_vec(
                    &(b"LWH1", &context, 0u64, flat_elems as u64),
                    cfg,
                )
                .expect("LiftWHIR leaf header serialization");
                let header_len = header_template.len();
                let max_leaf_bytes = header_len + total_rows * block_bytes;
                let num_groups = num_blocks / 8;
                let num_batches = lift_batch_count(total_rows);
                let tails_ref = &mut flat_tails;
                H::stream_hash_8x_batched(
                    num_groups,
                    num_batches,
                    max_leaf_bytes,
                    |batch_idx| {
                        let (row_start, row_end) = lift_batch_range(total_rows, batch_idx);
                        let enc: Vec<(Vec<F>, Vec<F>)> =
                            (row_start..row_end).into_par_iter().map(&encode_row).collect();
                        if q > 0 {
                            place_lift_batch(enc, tails_ref, row_start)
                        } else {
                            enc.into_iter().map(|(cw, _)| cw).collect()
                        }
                    },
                    |group_idx, update| {
                        let mut hdrs = [[0u8; 128]; 8];
                        debug_assert!(header_len <= 128);
                        for lane in 0..8 {
                            let block_idx = group_idx * 8 + lane;
                            hdrs[lane][..header_len].copy_from_slice(&header_template);
                            set_lift_index(&mut hdrs[lane], header_len, block_idx);
                        }
                        let refs: [&[u8]; 8] =
                            std::array::from_fn(|lane| &hdrs[lane][..header_len]);
                        update(refs);
                    },
                    |batch_cws, group_idx, update| {
                        let batch_bytes = batch_cws.len() * block_bytes;
                        let mut bufs = [[0u8; 1024]; 8];
                        if batch_bytes <= 1024 {
                            let mut pos = 0usize;
                            for cw in batch_cws {
                                for lane in 0..8 {
                                    let raw = lift_column_block(wire_bytes(cw), group_idx * 8 + lane, block_bytes);
                                    write_lift_bytes(&mut bufs[lane], pos, raw);
                                }
                                pos += block_bytes;
                            }
                            let refs: [&[u8]; 8] =
                                std::array::from_fn(|lane| &bufs[lane][..batch_bytes]);
                            update(refs);
                        } else {
                            for cw in batch_cws {
                                let refs: [&[u8]; 8] = std::array::from_fn(|lane| {
                                    lift_column_block(wire_bytes(cw), group_idx * 8 + lane, block_bytes)
                                });
                                update(refs);
                            }
                        }
                    },
                )
            } else {
                None
            };

        if let Some(l) = streamed_leaves {
            l
        } else {
            // Fallback: encode all `sum_g phys_rows[g]` unique physical rows in parallel.
            let encoded: Vec<(Vec<F>, Vec<F>)> =
                (0..total_rows).into_par_iter().map(encode_row).collect();
            let flat_codewords: Vec<Vec<F>> = if q > 0 {
                place_lift_batch(encoded, &mut flat_tails, 0)
            } else {
                encoded.into_iter().map(|(cw, _)| cw).collect()
            };
            let l =
                hash_lift_column_leaves_8x::<F, H>(&context, &flat_codewords, block_size, num_blocks);
            if cache {
                cached = flat_codewords;
            }
            l
        }
    };

    let mut tree = MerkleTree::<H>::new();
    if !keep_evals && q == 0 {
        for (_, evals) in &mut evals_list {
            *evals = Vec::new();
        }
    }
    tree.generate(&leaves);
    drop(leaves);
    let tree_root = tree.root;
    let shared_tree = Arc::new(tree);

    let (comms, mut states) = assemble_lift_group(
        evals_list,
        &table_phys_rows,
        flat_tails,
        q,
        |input, pr, g, size, tails| {
            finish_lift_slot::<F, E, H, _, _>(
                input,
                (pr, row_len),
                (g, size),
                Arc::clone(&shared_tree),
                context,
                tails,
                |index, size| compute_lift_bound_root_for::<H>(&context, &tree_root, index, size),
            )
        })
    .map_err(|e| match e {
        LiftAssemblyError::Masks => Error("invalid LiftWHIR group masking tails"),
        LiftAssemblyError::Slot => Error("invalid LiftWHIR group slot"),
    })?;
    if cache {
        let mut words = cached.into_iter();
        for (_, state) in &mut states {
            state.row_codewords = words.by_ref().take(state.phys_rows).collect();
            debug_assert_eq!(state.row_codewords.len(), state.phys_rows);
        }
        debug_assert_eq!(words.len(), 0);
    }
    Ok((comms, states))
}

/// Zero-expansion Wave-11 compact LiftWHIR group commit (`keep_evals = false`):
/// borrows `u8` digit/borrow buffers and split `sum_prod` buffers directly, computes `i32`
/// integer Möbius per row, and streams cosets through 8-way AVX-512 hashers (`~2 GiB` transient
/// working RAM even at `K = 256 / 512`, eliminating the `30–60 GiB` `evals_per_table` spike!).
pub(crate) fn lift_commit_group_compact_suspended<F, E, H, R, T: Sync + Send>(
    params: &LiftParameters<F, E>,
    owners: Vec<T>,
    sources: &[LiftCompactRowRef<'_, F>],
    rng: Option<&mut R>,
) -> Result<(Vec<Commitment<H::Output>>, Vec<(T, LiftState<F, E, H>)>), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    let group_size = sources.len();
    if group_size == 0 || owners.len() != group_size {
        return Err(Error("compact LiftWHIR group input mismatch"));
    }
    if group_size > u32::MAX as usize {
        return Err(Error("LiftWHIR group size exceeds commitment format"));
    }
    let context = params.context::<H>();
    let row_len = 1usize << params.inner.num_vars;
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;

    let mut table_ranges = Vec::with_capacity(group_size);
    let mut row_map: Vec<(usize, usize)> = Vec::new();
    for (g, src) in sources.iter().enumerate() {
        let pr = match src {
            LiftCompactRowRef::Field(s) => {
                if s.is_empty() || s.len() % row_len != 0 {
                    return Err(Error("compact LiftWHIR field length mismatch"));
                }
                s.len() / row_len
            }
            LiftCompactRowRef::U8 { data, phys_rows } => {
                if *phys_rows == 0 || data.len() > (*phys_rows).saturating_mul(row_len) {
                    return Err(Error("compact LiftWHIR u8 row count mismatch"));
                }
                *phys_rows
            }
            LiftCompactRowRef::SplitField {
                lo,
                hi,
                half_phys_rows,
            } => {
                let half_cap = (*half_phys_rows).saturating_mul(row_len);
                if *half_phys_rows == 0 || lo.len() > half_cap || hi.len() > half_cap {
                    return Err(Error("compact LiftWHIR split field length mismatch"));
                }
                2 * (*half_phys_rows)
            }
        };
        if pr == 0 || pr > params.num_rows {
            return Err(Error("compact LiftWHIR physical row count out of range"));
        }
        table_ranges.push(append_lift_rows(&mut row_map, g, pr));
    }
    let total_rows = row_map.len();
    let q = params.zk_tail_len;
    let flat_tails: Vec<Vec<F>> = if q > 0 {
        let rng = rng.ok_or(Error("LiftWHIR group zk_tail_len > 0 requires cryptographic RNG"))?;
        let seeds = mask_row_seeds(rng, total_rows);
        (0..total_rows)
            .into_par_iter()
            .map(|idx| {
                let mut row_rng = rand::rngs::StdRng::from_seed(seeds[idx]);
                (0..q).map(|_| F::random(&mut row_rng)).collect()
            })
            .collect()
    } else {
        Vec::new()
    };

    let k0 = params.inner.folding_factors[0];
    let block_size = 1usize << k0;
    let num_blocks = row_domain_len / block_size;
    if row_domain_len >= 64 {
        let max_log = row_domain_len.ilog2().min(28);
        for log in 5..max_log {
            let _ = F::init_ntt_table(log);
        }
    }

    let elem_bytes = std::mem::size_of::<F>();
    let total_lde_bytes = total_rows
        .saturating_mul(row_domain_len)
        .saturating_mul(elem_bytes);
    let max_cosets = if num_blocks >= 8 && num_blocks % 8 == 0 {
        1usize << (num_blocks / 8).ilog2()
    } else {
        1
    };

    // Wave-13 Zero-Cache Super-Coset Incremental Streaming (BLAKE3-256 / BLAKE3-512 / SHAKE256):
    // When the hash backend provides `stream_hash_8x_batched` AND holding `cached_coeffs` for all
    // rows would exceed `24 GiB` (e.g., `K >= 512`, where `cached_coeffs` exceeds the LogUp peak
    // RSS and would otherwise OOM 62 GiB hosts), stream rows in `16`-row batches across
    // `super_cosets` (capped at `16M` leaves/pass -> `<= 4.5 GiB` with `Blake3Stream8x<6>`).
    // For `K <= 256` (`est_cached_bytes <= 24 GiB`), keep the 1-pass `cached_coeffs` path so
    // `prep` stays at peak `1x`-Möbius speed (`171s` at `K=256`).
    let est_cached_bytes = total_rows.saturating_mul(row_len).saturating_mul(4);
    let mut leaves: Option<Vec<H::Output>> = None;
    if let Some(wire_bytes) = F::FIXED_LE_BYTES.filter(|_| {
        est_cached_bytes > 24 * 1024 * 1024 * 1024
            && num_blocks >= 8
            && num_blocks % 8 == 0
    }) {
        // Keep streaming hasher state <= ~4.5 GiB (`<= 16M` leaves per super-coset at `290 B/leaf`),
        // minimizing redundant Möbius passes (`1` pass for <= 16M leaves, `2` passes for 32M leaves!).
        const MAX_BLOCKS_PER_SUPER: usize = 16_777_216;
        let min_super = num_blocks
            .div_ceil(MAX_BLOCKS_PER_SUPER)
            .next_power_of_two()
            .max(1);
        let super_cosets = min_super.min(max_cosets);
        let coset_len = row_domain_len / super_cosets;
        let coset_blocks = num_blocks / super_cosets;
        let num_groups = coset_blocks / 8;
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        let block_bytes = block_size * elem_bytes;
        let flat_elems = total_rows * block_size;
        let header_template = bincode::serde::encode_to_vec(
            &(b"LWH1", &context, 0u64, flat_elems as u64),
            cfg,
        )
        .expect("LiftWHIR leaf header serialization");
        let header_len = header_template.len();
        let max_leaf_bytes = header_len + total_rows * block_bytes;
        let num_batches = lift_batch_count(total_rows);

        let mut all_leaves = vec![H::Output::default(); num_blocks];
        let mut streamed_ok = true;
        for sc_idx in 0..super_cosets {
            let block_off = sc_idx * coset_blocks;
            let part_opt = H::stream_hash_8x_batched(
                num_groups,
                num_batches,
                max_leaf_bytes,
                |batch_idx| {
                    let (row_start, row_end) = lift_batch_range(total_rows, batch_idx);
                    (row_start..row_end)
                        .into_par_iter()
                        .map(|idx| {
                            let (g, r) = row_map[idx];
                            let mut out = vec![F::zero(); coset_len];
                            match &sources[g] {
                                LiftCompactRowRef::Field(s) => {
                                    let mut coeffs = s[r * row_len..(r + 1) * row_len].to_vec();
                                    evals_to_monomial_coeffs_serial(&mut coeffs);
                                    if q > 0 {
                                        eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into(
                                            &coeffs,
                                            &flat_tails[idx],
                                            row_domain_len,
                                            row_root,
                                            sc_idx,
                                            super_cosets,
                                            &mut out,
                                        );
                                    } else {
                                        eval_coset_bit_reversed_ntt_from_coeffs_into(
                                            &coeffs,
                                            row_domain_len,
                                            row_root,
                                            sc_idx,
                                            super_cosets,
                                            &mut out,
                                        );
                                    }
                                }
                                LiftCompactRowRef::U8 { data, .. } => {
                                    let start = (r * row_len).min(data.len());
                                    let end = ((r + 1) * row_len).min(data.len());
                                    if row_len <= (1usize << 24) {
                                        let coeffs =
                                            evals_u8_to_monomial_coeffs_i32(&data[start..end], row_len);
                                        if q > 0 {
                                            eval_coset_bit_reversed_ntt_from_i32_coeffs_with_tail_into(
                                                &coeffs,
                                                &flat_tails[idx],
                                                row_domain_len,
                                                row_root,
                                                sc_idx,
                                                super_cosets,
                                                &mut out,
                                            );
                                        } else {
                                            eval_coset_bit_reversed_ntt_from_i32_coeffs_into(
                                                &coeffs,
                                                row_domain_len,
                                                row_root,
                                                sc_idx,
                                                super_cosets,
                                                &mut out,
                                            );
                                        }
                                    } else {
                                        let mut coeffs = vec![F::zero(); row_len];
                                        let mut dummy = Vec::new();
                                        evals_u8_to_monomial_coeffs_fast(
                                            &data[start..end],
                                            &mut coeffs,
                                            &mut dummy,
                                        );
                                        if q > 0 {
                                            eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into(
                                                &coeffs,
                                                &flat_tails[idx],
                                                row_domain_len,
                                                row_root,
                                                sc_idx,
                                                super_cosets,
                                                &mut out,
                                            );
                                        } else {
                                            eval_coset_bit_reversed_ntt_from_coeffs_into(
                                                &coeffs,
                                                row_domain_len,
                                                row_root,
                                                sc_idx,
                                                super_cosets,
                                                &mut out,
                                            );
                                        }
                                    }
                                }
                                LiftCompactRowRef::SplitField {
                                    lo,
                                    hi,
                                    half_phys_rows,
                                } => {
                                    let (src_half, local_r) = if r < *half_phys_rows {
                                        (*lo, r)
                                    } else {
                                        (*hi, r - *half_phys_rows)
                                    };
                                    let start = (local_r * row_len).min(src_half.len());
                                    let end = ((local_r + 1) * row_len).min(src_half.len());
                                    let avail = end - start;
                                    let mut coeffs = vec![F::zero(); row_len];
                                    for (d, &v) in
                                        coeffs[..avail].iter_mut().zip(&src_half[start..end])
                                    {
                                        *d = v.canonicalized();
                                    }
                                    evals_to_monomial_coeffs_serial(&mut coeffs);
                                    if q > 0 {
                                        eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into(
                                            &coeffs,
                                            &flat_tails[idx],
                                            row_domain_len,
                                            row_root,
                                            sc_idx,
                                            super_cosets,
                                            &mut out,
                                        );
                                    } else {
                                        eval_coset_bit_reversed_ntt_from_coeffs_into(
                                            &coeffs,
                                            row_domain_len,
                                            row_root,
                                            sc_idx,
                                            super_cosets,
                                            &mut out,
                                        );
                                    }
                                }
                            }
                            algebra::canonicalize_chunk(&mut out);
                            out
                        })
                        .collect::<Vec<Vec<F>>>()
                },
                |group_idx, update| {
                    let mut hdrs = [[0u8; 128]; 8];
                    debug_assert!(header_len <= 128);
                    for lane in 0..8 {
                        let block_idx = block_off + group_idx * 8 + lane;
                        hdrs[lane][..header_len].copy_from_slice(&header_template);
                        set_lift_index(&mut hdrs[lane], header_len, block_idx);
                    }
                    let refs: [&[u8]; 8] =
                        std::array::from_fn(|lane| &hdrs[lane][..header_len]);
                    update(refs);
                },
                |batch_cws, group_idx, update| {
                    let batch_bytes = batch_cws.len() * block_bytes;
                    let mut bufs = [[0u8; 1024]; 8];
                    if batch_bytes <= 1024 {
                        let mut pos = 0usize;
                        for cw in batch_cws {
                            for lane in 0..8 {
                                let raw = lift_column_block(
                                    wire_bytes(cw),
                                    group_idx * 8 + lane,
                                    block_bytes,
                                );
                                write_lift_bytes(&mut bufs[lane], pos, raw);
                            }
                            pos += block_bytes;
                        }
                        let refs: [&[u8]; 8] =
                            std::array::from_fn(|lane| &bufs[lane][..batch_bytes]);
                        update(refs);
                    } else {
                        for cw in batch_cws {
                            let refs: [&[u8]; 8] = std::array::from_fn(|lane| {
                                lift_column_block(
                                    wire_bytes(cw),
                                    group_idx * 8 + lane,
                                    block_bytes,
                                )
                            });
                            update(refs);
                        }
                    }
                },
            );
            if let Some(part) = part_opt {
                all_leaves[block_off..block_off + coset_blocks].copy_from_slice(&part);
            } else {
                streamed_ok = false;
                break;
            }
        }
        if streamed_ok {
            leaves = Some(all_leaves);
        }
    }

    let leaves = if let Some(l) = leaves {
        l
    } else {
        enum CachedRowCoeffs<F> {
            I32(Vec<i32>),
            Field(Vec<F>),
        }

        // Compute Möbius transform EXACTLY ONCE per physical row (`4 bytes/elem` `i32` for all 18
        // `u8` tables when `row_len <= 2^24`, halving RAM vs `Vec<F>` while avoiding any redundant
        // per-coset Möbius work!).
        let cached_coeffs: Vec<CachedRowCoeffs<F>> = (0..total_rows)
            .into_par_iter()
            .map(|idx| {
                let (g, r) = row_map[idx];
                match &sources[g] {
                    LiftCompactRowRef::Field(s) => {
                        let mut coeffs = s[r * row_len..(r + 1) * row_len].to_vec();
                        evals_to_monomial_coeffs_serial(&mut coeffs);
                        CachedRowCoeffs::Field(coeffs)
                    }
                    LiftCompactRowRef::U8 { data, .. } => {
                        let start = (r * row_len).min(data.len());
                        let end = ((r + 1) * row_len).min(data.len());
                        if row_len <= (1usize << 24) {
                            CachedRowCoeffs::I32(evals_u8_to_monomial_coeffs_i32(
                                &data[start..end],
                                row_len,
                            ))
                        } else {
                            let mut coeffs = vec![F::zero(); row_len];
                            let mut dummy = Vec::new();
                            evals_u8_to_monomial_coeffs_fast(
                                &data[start..end],
                                &mut coeffs,
                                &mut dummy,
                            );
                            CachedRowCoeffs::Field(coeffs)
                        }
                    }
                    LiftCompactRowRef::SplitField {
                        lo,
                        hi,
                        half_phys_rows,
                    } => {
                        let (src_half, local_r) = if r < *half_phys_rows {
                            (*lo, r)
                        } else {
                            (*hi, r - *half_phys_rows)
                        };
                        let start = (local_r * row_len).min(src_half.len());
                        let end = ((local_r + 1) * row_len).min(src_half.len());
                        let avail = end - start;
                        let mut coeffs = vec![F::zero(); row_len];
                        for (d, &v) in coeffs[..avail].iter_mut().zip(&src_half[start..end]) {
                            *d = v.canonicalized();
                        }
                        evals_to_monomial_coeffs_serial(&mut coeffs);
                        CachedRowCoeffs::Field(coeffs)
                    }
                }
            })
            .collect();

        let coset_budget_bytes: usize = if total_lde_bytes >= 64 * 1024 * 1024 * 1024 {
            2 * 1024 * 1024 * 1024
        } else {
            4 * 1024 * 1024 * 1024
        };
        let target_cosets = total_lde_bytes
            .div_ceil(coset_budget_bytes)
            .next_power_of_two()
            .max(1);
        let num_cosets = target_cosets.min(max_cosets);
        let coset_len = row_domain_len / num_cosets;
        let coset_blocks = num_blocks / num_cosets;

        let mut coset_bufs: Vec<Vec<F>> = (0..total_rows)
            .into_par_iter()
            .map(|_| vec![F::zero(); coset_len])
            .collect();
        let mut fallback_leaves = vec![H::Output::default(); num_blocks];
        for coset_idx in 0..num_cosets {
            coset_bufs
                .par_iter_mut()
                .enumerate()
                .for_each(|(idx, buf)| match &cached_coeffs[idx] {
                    CachedRowCoeffs::I32(v) => {
                        if q > 0 {
                            eval_coset_bit_reversed_ntt_from_i32_coeffs_with_tail_into(
                                v,
                                &flat_tails[idx],
                                row_domain_len,
                                row_root,
                                coset_idx,
                                num_cosets,
                                buf,
                            );
                        } else {
                            eval_coset_bit_reversed_ntt_from_i32_coeffs_into(
                                v,
                                row_domain_len,
                                row_root,
                                coset_idx,
                                num_cosets,
                                buf,
                            );
                        }
                    }
                    CachedRowCoeffs::Field(v) => {
                        if q > 0 {
                            eval_coset_bit_reversed_ntt_from_coeffs_with_tail_into(
                                v,
                                &flat_tails[idx],
                                row_domain_len,
                                row_root,
                                coset_idx,
                                num_cosets,
                                buf,
                            );
                        } else {
                            eval_coset_bit_reversed_ntt_from_coeffs_into(
                                v,
                                row_domain_len,
                                row_root,
                                coset_idx,
                                num_cosets,
                                buf,
                            );
                        }
                    }
                });
            let block_off = coset_idx * coset_blocks;
            let part = hash_lift_column_leaves_offset_8x::<F, H>(
                &context,
                &coset_bufs,
                block_size,
                coset_blocks,
                block_off,
            );
            fallback_leaves[block_off..block_off + coset_blocks].copy_from_slice(&part);
        }
        drop(coset_bufs);
        drop(cached_coeffs);
        fallback_leaves
    };

    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    drop(leaves);
    let tree_root = tree.root;
    let shared_tree = Arc::new(tree);

    let empty_evals: Vec<(T, Vec<F>)> = owners.into_iter().map(|o| (o, Vec::new())).collect();
    let (comms, states) = assemble_lift_group(
        empty_evals,
        &table_ranges,
        flat_tails,
        q,
        |input, pr, g, size, tails| {
            finish_lift_slot::<F, E, H, _, _>(
                input,
                (pr, row_len),
                (g, size),
                Arc::clone(&shared_tree),
                context,
                tails,
                |index, size| compute_lift_bound_root_for::<H>(&context, &tree_root, index, size),
            )
        },
    )
    .map_err(|e| match e {
        LiftAssemblyError::Masks => Error("invalid LiftWHIR group masking tails"),
        LiftAssemblyError::Slot => Error("invalid LiftWHIR group slot"),
    })?;
    Ok((comms, states))
}

/// Extract coset blocks at `indices` across all physical rows of a single `LiftState`,
/// recomputing each row's RS codeword in a transient worker buffer when `row_codewords` was dropped.
fn extract_single_lift_columns<F, E, H>(
    params: &LiftParameters<F, E>,
    state: &LiftState<F, E, H>,
    indices: &[usize],
    block_size: usize,
) -> Vec<Vec<F>>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let pr = state.phys_rows;
    if !state.row_codewords.is_empty() {
        return indices
            .iter()
            .map(|&block_idx| {
                let start = block_idx * block_size;
                let mut flat = Vec::with_capacity(pr * block_size);
                for cw in &state.row_codewords {
                    flat.extend_from_slice(&cw[start..start + block_size]);
                }
                flat
            })
            .collect();
    }
    let row_len = 1usize << params.inner.num_vars;
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;
    let q = params.zk_tail_len;
    // Compute each physical row's requested blocks in parallel, dropping each 8 MiB codeword immediately.
    let per_row: Vec<Vec<F>> = (0..pr)
        .into_par_iter()
        .map(|r| {
            let mut coeffs = Vec::with_capacity(row_len + q);
            coeffs.extend_from_slice(&state.evals[r * row_len..(r + 1) * row_len]);
            evals_to_monomial_coeffs_serial(&mut coeffs);
            if q > 0 {
                coeffs.extend_from_slice(&state.zk_tails[r]);
            }
            let cw = fft_bit_reversed_ntt_serial_from_coeffs(&coeffs, row_domain_len, row_root);
            let mut out = Vec::with_capacity(indices.len() * block_size);
            for &block_idx in indices {
                let start = block_idx * block_size;
                out.extend_from_slice(&cw[start..start + block_size]);
            }
            out
        })
        .collect();
    (0..indices.len())
        .map(|pos| {
            let mut flat = Vec::with_capacity(pr * block_size);
            for r in 0..pr {
                flat.extend_from_slice(&per_row[r][pos * block_size..(pos + 1) * block_size]);
            }
            flat
        })
        .collect()
}

/// Extract coset blocks at `unique_indices` across all `states` in parallel, recomputing each
/// physical row's RS codeword in a transient worker buffer when `row_codewords` was dropped.
fn extract_multi_lift_columns<F, E, H>(
    params: &LiftParameters<F, E>,
    states: &[&LiftState<F, E, H>],
    unique_indices: &[usize],
    block_size: usize,
) -> Vec<Vec<Vec<F>>>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let row_len = 1usize << params.inner.num_vars;
    let row_domain_len = params.inner.domain_len(0);
    let row_root = params.inner.domain_root;
    let q = params.zk_tail_len;
    let mut row_map: Vec<(usize, usize)> = Vec::new();
    let mut offsets: Vec<usize> = Vec::with_capacity(states.len());
    for (t, st) in states.iter().enumerate() {
        offsets.push(row_map.len());
        for r in 0..st.phys_rows {
            row_map.push((t, r));
        }
    }
    let need_recompute = states.iter().any(|st| st.row_codewords.is_empty());
    let blowup = (row_domain_len / row_len).max(1);
    let blowup_bits = blowup.ilog2() as usize;
    let use_pruned = need_recompute
        && (unique_indices.len() <= 8
            || (unique_indices.len().saturating_mul(block_size) <= 2048
                && row_domain_len >= 65536));
    let use_coset_extract = need_recompute
        && !use_pruned
        && blowup >= 2
        && blowup.is_power_of_two()
        && row_len >= block_size
        && row_domain_len * std::mem::size_of::<F>() >= 64 * 1024 * 1024;
    let coset_groups: Vec<(usize, Vec<(usize, usize)>)> = if use_coset_extract {
        let coset_blocks = row_len / block_size;
        let mut by_coset: Vec<Vec<(usize, usize)>> = vec![Vec::new(); blowup];
        for (pos, &block_idx) in unique_indices.iter().enumerate() {
            let c = block_idx / coset_blocks;
            let local_b = block_idx % coset_blocks;
            by_coset[c].push((pos, local_b));
        }
        by_coset
            .into_iter()
            .enumerate()
            .filter(|(_, v)| !v.is_empty())
            .collect()
    } else {
        Vec::new()
    };
    let twiddles = if use_pruned {
        precompute_dif_twiddles(row_domain_len, row_root)
    } else {
        Vec::new()
    };
    let scratch_len = if use_pruned {
        (blowup_bits + 3) * (row_len + q) + 64
    } else if use_coset_extract {
        row_len
    } else {
        row_domain_len
    };
    let per_row: Vec<Vec<F>> = row_map
        .par_iter()
        .map_init(
            || {
                if need_recompute {
                    (
                        vec![F::zero(); row_len + q],
                        vec![F::zero(); scratch_len],
                        Vec::<i32>::new(),
                    )
                } else {
                    (Vec::new(), Vec::new(), Vec::new())
                }
            },
            |(coeffs_buf, scratch, i32_buf), &(t, r)| {
                let st = states[t];
                if !st.row_codewords.is_empty() {
                    let cw = &st.row_codewords[r];
                    let mut out = Vec::with_capacity(unique_indices.len() * block_size);
                    for &block_idx in unique_indices {
                        let start = block_idx * block_size;
                        out.extend_from_slice(&cw[start..start + block_size]);
                    }
                    return out;
                }
                if st.is_u8() {
                    evals_u8_to_monomial_coeffs_fast(
                        st.row_u8_slice(r, row_len),
                        &mut coeffs_buf[..row_len],
                        i32_buf,
                    );
                } else {
                    coeffs_buf[..row_len].copy_from_slice(&st.evals[r * row_len..(r + 1) * row_len]);
                    evals_to_monomial_coeffs_serial(&mut coeffs_buf[..row_len]);
                }
                if q > 0 {
                    coeffs_buf[row_len..row_len + q].copy_from_slice(&st.zk_tails[r]);
                }
                if use_pruned {
                    let mut out = Vec::with_capacity(unique_indices.len() * block_size);
                    fft_bit_reversed_pruned_rec(
                        &coeffs_buf[..row_len + q],
                        row_domain_len,
                        1,
                        0,
                        unique_indices,
                        block_size,
                        row_root,
                        &twiddles,
                        scratch,
                        &mut out,
                    );
                    out
                } else if use_coset_extract {
                    // Low-RAM zero-fold coset extraction: `row_len` scratch per thread (4-8x smaller!),
                    // evaluating ONLY the touched `blowup`-cosets with L3-friendly `row_len` NTTs!
                    let mut out = vec![F::zero(); unique_indices.len() * block_size];
                    for (coset_idx, items) in &coset_groups {
                        eval_coset_bit_reversed_ntt_from_coeffs_into(
                            &coeffs_buf[..row_len + q],
                            row_domain_len,
                            row_root,
                            *coset_idx,
                            blowup,
                            scratch,
                        );
                        for &(pos, local_b) in items {
                            let src_start = local_b * block_size;
                            let dst_start = pos * block_size;
                            out[dst_start..dst_start + block_size]
                                .copy_from_slice(&scratch[src_start..src_start + block_size]);
                        }
                    }
                    out
                } else {
                    let mut out = Vec::with_capacity(unique_indices.len() * block_size);
                    fft_bit_reversed_ntt_serial_from_coeffs_into(
                        &coeffs_buf[..row_len + q],
                        scratch,
                        row_root,
                    );
                    for &block_idx in unique_indices {
                        let start = block_idx * block_size;
                        out.extend_from_slice(&scratch[start..start + block_size]);
                    }
                    out
                }
            },
        )
        .collect();
    states
        .iter()
        .enumerate()
        .map(|(t, st)| {
            let base = offsets[t];
            let pr = st.phys_rows;
            (0..unique_indices.len())
                .map(|pos| {
                    let mut flat = Vec::with_capacity(pr * block_size);
                    for r in 0..pr {
                        flat.extend_from_slice(
                            &per_row[base + r][pos * block_size..(pos + 1) * block_size],
                        );
                    }
                    flat
                })
                .collect()
        })
        .collect()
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
        b"HasteBoots LiftWHIR instance v2",
        &(context, state.bound_root, state.tree.root, row_eval_claims),
    );
    let deep_alpha = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR DEEP alpha v2");
    let deep_eq = build_pow_eq_table::<E>(deep_alpha, params.inner.num_vars);
    let deep_evals: Vec<E> = state
        .evals
        .par_chunks_exact(row_len)
        .map(|row| E::dot_base(&deep_eq, row))
        .collect();
    transcript.append_message(b"LiftWHIR DEEP evals v2", &deep_evals);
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
    add_pow_eq_table(&mut row_weights, deep_alpha, params.inner.num_vars, deep_gamma);
    let mut y_eval = E::zero();
    let mut y_deep = E::zero();
    for i in 0..params.num_rows {
        y_eval += row_challenges[i] * row_eval_claims[i];
        y_deep += row_challenges[i] * deep_evals[i];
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
            let cols = extract_single_lift_columns(params, state, &query_indices, prev_block_size);
            column_openings.reserve(t_prev);
            for (&block_idx, flat_values) in query_indices.iter().zip(cols) {
                let mut combined = vec![E::zero(); prev_block_size];
                for i in 0..params.num_rows {
                    let slice = &flat_values[i * prev_block_size..(i + 1) * prev_block_size];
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
        let cols = extract_single_lift_columns(params, state, &final_indices, last_block_size);
        column_openings.reserve(t_last);
        for (&block_idx, flat_values) in final_indices.iter().zip(cols) {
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
        deep_evals,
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
    let expected_bound_root = compute_lift_bound_root::<H>(&context, &proof.tree_root);
    if expected_bound_root != commitment.root {
        return Err(Error("LiftWHIR commitment root binding mismatch"));
    }

    transcript.append_message(
        b"HasteBoots LiftWHIR instance v2",
        &(context, commitment.root, proof.tree_root, row_eval_claims),
    );
    let deep_alpha = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR DEEP alpha v2");
    transcript.append_message(b"LiftWHIR DEEP evals v2", &proof.deep_evals);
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
        verify_sumcheck_in_place(transcript, &proof.initial_sumcheck, &mut sigma, k0, 0)?;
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

        let alphas_i = verify_sumcheck_in_place(transcript, &rp.sumcheck, &mut sigma, k_i, round)?;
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
/// Deduplicated Merkle multiproof opening for extension-field coset blocks (rounds >= 1).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftExtMultiOpening<E, O> {
    /// Opened extension-field coset blocks for each strictly increasing unique query index.
    pub blocks: Vec<Vec<E>>,
    /// Deduplicated Merkle multiproof against the round root.
    pub multiproof: MerkleMultiProof<O>,
}

/// Each distinct query consumes one block, in the same order as the Merkle check.
/// The returned reference is the one authenticated here and used for folding.
#[allow(clippy::too_many_arguments)]
fn verify_ext_opening<'a, E: Serialize, H: Hash + Send + Sync>(
    context: &H::Output,
    round: usize,
    root: &H::Output,
    depth: usize,
    block_size: usize,
    indices: &[usize],
    submitted: &'a Option<LiftExtMultiOpening<E, H::Output>>,
    errors: (Error, Error, Error, Error),
) -> Result<&'a LiftExtMultiOpening<E, H::Output>, Error> {
    let Some(opening) = submitted else {
        return Err(errors.0);
    };
    if opening.blocks.len() != indices.len() {
        return Err(errors.1);
    }
    let mut leaves = Vec::with_capacity(indices.len());
    let mut i = 0;
    while i < indices.len() {
        let block = &opening.blocks[i];
        if block.len() != block_size {
            break;
        }
        leaves.push(hash_ext_block::<E, H>(context, round, indices[i], block));
        i += 1;
    }
    if i != indices.len() {
        return Err(errors.2);
    }
    if !MerkleTree::<H>::check_multi(root, depth, indices, &leaves, &opening.multiproof) {
        return Err(errors.3);
    }
    Ok(opening)
}

/// One intermediate WHIR round inside `LiftMultiRootProof` using deduplicated Merkle multiproofs.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftRoundProof<E, O> {
    /// Merkle root of `f_i` over `L_i`.
    pub root: O,
    /// Out-of-domain evaluation `y_{i,0} = f_i(pow(z_{i,0}, m_i))`.
    pub ood_eval: E,
    /// Extra BEEP OOD evaluations `y_{i,1..m-1}` (empty when `beep_samples == 0`).
    pub beep_extra_ood_evals: Vec<E>,
    /// Per-fold-step BEEP even-half evaluations (`k_i` vectors of length `m`; empty when disabled).
    pub beep_fold_halves: Vec<Vec<E>>,
    /// Deduplicated extension-field coset openings from `f_{i-1}` (`None` at round 1).
    pub ext_opening: Option<LiftExtMultiOpening<E, O>>,
    /// `k_i`-round sumcheck polynomials for round `i`.
    pub sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-round PoW grinding nonce (`0` when `pow_bits == 0`).
    pub pow_nonce: u64,
}

/// VEIL (`refs/2026-683.pdf` Sec. 1.2) + CFW26 (`refs/2026-391.pdf` Lemma 3.29) full-extension
/// opening mask (`E::D` independent base-field mask rows folded with `E::monomial(d)`, blinding
/// ALL coordinates of `E`) plus `refs/2026-448.pdf` Construction 4.4 linear-time batch tail check.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftZkOpening<F, E, O> {
    /// Merkle root of the fresh `E::D`-row random VEIL mask (`sum_d e_d (M_d + X^{row_len} R_d)`).
    pub mask_tree_root: O,
    /// Linear claim `<M_mask, row_weights>` bound before `row_challenges`.
    pub mask_eval_claim: E,
    /// Blinded Round-1 DEEP evaluation `M_mask(alpha_1) + alpha_1^{row_len} * R_mask(alpha_1)`.
    pub mask_deep_eval: E,
    /// Blinded Round-2 DEEP evaluation `M_mask(alpha_2) + alpha_2^{row_len} * R_mask(alpha_2)` (`2026-3053`).
    pub mask_deep_eval_2: E,
    /// Additional blinded BEEP Round-0 DEEP mask evaluations (`m - 2` when `beep_samples > 2`; empty otherwise).
    pub mask_extra_deep_evals: Vec<E>,
    /// Blinded combined tail `R_mask + sum_{t,i} r_{t,i} * R_{t,i}` (degree `< zk_tail_len`, all `E::D` coords masked).
    pub combined_tail: Vec<E>,
    /// Opened `E::D`-row mask coset blocks at Round-0 `unique_indices` (`E::D * 2^{k_0}` elements each).
    pub mask_column_values: Vec<Vec<F>>,
    /// Merkle multiproof for `mask_column_values` against `mask_tree_root`.
    pub mask_multiproof: MerkleMultiProof<O>,
    /// Claimed evaluations `combined_tail(x)` at all `unique_indices.len() * 2^{k_0}` opened domain points.
    pub tail_evals: Vec<E>,
    /// `refs/2026-448.pdf` Construction 4.4 batch quotient `Q(X) = sum (P(X) - b_x)/(X - x)` (length `q - 1`).
    pub tail_batch_quotient: Vec<E>,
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
    /// Per-table evaluations of every physical row at the Round-1 batch DEEP point (`2026-3053`).
    pub batch_deep_evals: Vec<Vec<E>>,
    /// Per-table evaluations of every physical row at the Round-2 batch DEEP point (`2026-3053`, drawn after Round-1 replies).
    pub batch_deep_evals_2: Vec<Vec<E>>,
    /// Additional sequential BEEP Round-0 DEEP evaluations (`m - 2` rounds when `beep_samples > 2`; empty otherwise).
    pub beep_extra_deep_evals: Vec<Vec<Vec<E>>>,
    /// Round-0 sumcheck polynomials (`k_0` quadratic polynomials).
    pub initial_sumcheck: Vec<SumcheckPoly<E>>,
    /// Per-table column values for each unique sorted round-0 query block index.
    pub column_values: Vec<Vec<Vec<F>>>,
    /// One deduplicated Merkle multiproof per unique shared Merkle tree group.
    pub column_multiproofs: Vec<MerkleMultiProof<O>>,
    /// Shared intermediate WHIR rounds `1..num_rounds` with deduplicated Merkle multiproofs.
    pub rounds: Vec<LiftRoundProof<E, O>>,
    /// Shared final multilinear polynomial on `{0,1}^{final_vars}`.
    pub final_poly: Vec<E>,
    /// Shared final deduplicated extension-field STIR opening (`None` when `num_rounds == 1`).
    pub final_ext_opening: Option<LiftExtMultiOpening<E, O>>,
    /// Proof-of-work nonce binding the final round.
    pub pow_nonce: u64,
    /// Optional VEIL/CFW26 zero-overhead ZK opening mask (`Some` iff `params.zk_tail_len > 0`).
    pub zk_opening: Option<LiftZkOpening<F, E, O>>,
}

// Kept separate for extraction by check-hasteboots-lift-slots.
fn reserve_lift_slots(remaining_slots: usize, gsize: usize) -> Option<usize> {
    remaining_slots.checked_sub(gsize)
}

fn lift_group_index<O: PartialEq>(
    groups: &[(O, Vec<usize>)],
    root: &O,
    size: usize,
) -> usize {
    let mut i = 0;
    if size == 1 {
        return groups.len();
    }
    while i < groups.len() {
        if groups[i].1.len() > 1 && groups[i].0 == *root {
            break;
        }
        i += 1;
    }
    i
}

fn insert_lift_table<O: Copy + PartialEq>(
    groups: &mut Vec<(O, Vec<usize>)>,
    root: &O,
    gsize: usize,
    gidx: usize,
    table: usize,
    n: usize,
    remaining: usize,
) -> Result<usize, Error> {
    if gidx >= gsize {
        return Err(Error("invalid LiftWHIR group slot"));
    }
    let i = lift_group_index(groups, root, gsize);
    let mut left = remaining;
    if i == groups.len() {
        left = match reserve_lift_slots(remaining, gsize) {
            Some(value) => value,
            None => return Err(Error("LiftWHIR group slots exceed table count")),
        };
        groups.push((*root, vec![n; gsize]));
    }
    let slots = &mut groups[i].1;
    if slots.len() != gsize || slots[gidx] != n {
        return Err(Error("inconsistent or duplicate LiftWHIR group slot"));
    }
    slots[gidx] = table;
    Ok(left)
}

/// Group tables by shared `(tree_root, group_size)` in deterministic first-seen order,
/// verifying every group of size `G` contains all slots `0..G` exactly once.
pub(crate) fn resolve_lift_groups<O: Copy + PartialEq>(
    tree_roots: &[O],
    group_indices: &[u32],
    group_sizes: &[u32],
) -> Result<Vec<(O, Vec<usize>)>, Error> {
    let n = tree_roots.len();
    if group_indices.len() != n || group_sizes.len() != n {
        return Err(Error("LiftWHIR group metadata length mismatch"));
    }
    let mut groups: Vec<(O, Vec<usize>)> = Vec::new();
    // Every slot holds a table index in 0..n. Use n as the unoccupied
    // value, and charge the whole vector before allocating it.
    let mut remaining_slots = n;
    let mut t = 0;
    while t < n {
        let gsize = group_sizes[t] as usize;
        let gidx = group_indices[t] as usize;
        remaining_slots = insert_lift_table(
            &mut groups,
            &tree_roots[t],
            gsize,
            gidx,
            t,
            n,
            remaining_slots,
        )?;
        t += 1;
    }
    // There are n distinct assignments into at most n allocated slots.
    Ok(groups)
}

/// Prove per-row weighted linear constraints `<U_{t,i}, row_weights> = row_eval_claims[t][i]`
/// across `R` committed LiftWHIR tables sharing one `row_weights` vector, using a single
/// batched LiftWHIR folding chain over all `R * m` rows and deduplicated Merkle multiproofs.
pub fn lift_prove_multi_root<F, E, H>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&LiftState<F, E, H>],
    row_weights: Vec<E>,
    row_eval_claims: &[Vec<E>],
) -> Result<LiftMultiRootProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    lift_prove_multi_root_inner(params, transcript, states, row_weights, row_eval_claims, None)
        .map(|(p, _, _)| p)
}

/// OTP-blinded HVZK (`z_IP = 0`) variant of `lift_prove_multi_root`: absorbs
/// `masked_row_eval_claims` (`row_eval_claims + row_eval_otps`), blinds `mask_eval_claim`
/// with `mask_eval_otp`, and returns `(proof, row_challenges, y_eval_otp)` where
/// `y_eval_otp = mask_eval_otp + sum_i row_challenges[i] * row_eval_otps[i]`.
#[allow(clippy::too_many_arguments)]
pub fn lift_prove_multi_root_blinded<F, E, H>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&LiftState<F, E, H>],
    row_weights: Vec<E>,
    row_eval_claims: &[Vec<E>],
    masked_row_eval_claims: &[Vec<E>],
    row_eval_otps: &[Vec<E>],
    mask_eval_otp: E,
) -> Result<(LiftMultiRootProof<F, E, H::Output>, Vec<E>, E), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    if params.zk_tail_len == 0 {
        return Err(Error("lift_prove_multi_root_blinded requires zk_tail_len > 0"));
    }
    if masked_row_eval_claims.len() != row_eval_claims.len()
        || row_eval_otps.len() != row_eval_claims.len()
    {
        return Err(Error("blinded LiftWHIR row OTP count mismatch"));
    }
    lift_prove_multi_root_inner(
        params,
        transcript,
        states,
        row_weights,
        row_eval_claims,
        Some((masked_row_eval_claims, row_eval_otps, mask_eval_otp)),
    )
}

#[allow(clippy::too_many_arguments)]
fn lift_prove_multi_root_inner<F, E, H>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    states: &[&LiftState<F, E, H>],
    mut row_weights: Vec<E>,
    row_eval_claims: &[Vec<E>],
    blinded: Option<(&[Vec<E>], &[Vec<E>], E)>,
) -> Result<(LiftMultiRootProof<F, E, H::Output>, Vec<E>, E), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let num_tables = states.len();
    let row_len = 1usize << params.inner.num_vars;
    if num_tables == 0 || row_eval_claims.len() != num_tables || row_weights.len() != row_len {
        return Err(Error("LiftWHIR multi-root prover input shape mismatch"));
    }
    let context = params.context::<H>();
    let mut table_phys_rows = Vec::with_capacity(num_tables);
    let mut row_offsets = Vec::with_capacity(num_tables);
    let mut flat_row_map: Vec<(usize, usize)> = Vec::new();
    for t in 0..num_tables {
        let st = states[t];
        if st.context != context {
            return Err(Error("LiftWHIR state parameter context mismatch"));
        }
        let pr = st.phys_rows;
        if pr == 0
            || pr > params.num_rows
            || row_eval_claims[t].len() != pr
            || !st.has_evals(row_len)
            || (!st.row_codewords.is_empty() && st.row_codewords.len() != pr)
        {
            return Err(Error("LiftWHIR multi-root physical row count mismatch"));
        }
        row_offsets.push(flat_row_map.len());
        table_phys_rows.push(pr);
        for i in 0..pr {
            flat_row_map.push((t, i));
        }
    }
    let total_phys_rows = flat_row_map.len();

    let bound_roots: Vec<H::Output> = states.iter().map(|s| s.bound_root).collect();
    let tree_roots: Vec<H::Output> = states.iter().map(|s| s.tree.root).collect();
    let group_indices: Vec<u32> = states.iter().map(|s| s.group_index).collect();
    let group_sizes: Vec<u32> = states.iter().map(|s| s.group_size).collect();
    let groups = resolve_lift_groups(&tree_roots, &group_indices, &group_sizes)?;

    let claims_for_transcript = blinded.map_or(row_eval_claims, |(mc, _, _)| mc);
    transcript.append_message(
        b"HasteBoots LiftWHIR multi-root v3",
        &(
            context,
            &bound_roots,
            &tree_roots,
            &group_indices,
            &group_sizes,
            claims_for_transcript,
        ),
    );
    let q = params.zk_tail_len;
    let extra_deep_rounds = params.inner.beep_samples.saturating_sub(2);
    let (
        batch_deep_alpha,
        batch_alpha_row_pow,
        batch_deep_eq,
        batch_deep_evals,
        batch_deep_alpha_2,
        batch_alpha_row_pow_2,
        batch_deep_eq_2,
        batch_deep_evals_2,
        beep_extra_deep_alphas,
        beep_extra_alpha_row_pows,
        beep_extra_deep_eqs,
        beep_extra_deep_evals,
    ) = if params.inner.beep_samples >= 2 {
        // BEEP simultaneous Round-0 DEEP sampling (`BEEP.Scalar.Setup.main_thm`, Z = F^m):
        // draw ALL `m` points first, then compute all `m` inner products in ONE L1-cache-hot pass!
        let m_deep = params.inner.beep_samples;
        let alpha_0 = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha");
        let alpha_1 = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha round 2");
        let mut extra_alphas = Vec::with_capacity(extra_deep_rounds);
        for _ in 0..extra_deep_rounds {
            extra_alphas.push(sample_ext_challenge::<F, E>(
                transcript,
                b"LiftWHIR BEEP extra DEEP alpha v1",
            ));
        }
        let mut all_alphas = Vec::with_capacity(m_deep);
        all_alphas.push(alpha_0);
        all_alphas.push(alpha_1);
        all_alphas.extend_from_slice(&extra_alphas);

        let all_alpha_row_pows: Vec<E> = if q > 0 {
            all_alphas
                .iter()
                .map(|&a| pow_ext::<F, E>(a, row_len))
                .collect()
        } else {
            vec![E::zero(); m_deep]
        };

        let all_eqs: Vec<Vec<E>> = all_alphas
            .par_iter()
            .map(|&a| build_pow_eq_table::<E>(a, params.inner.num_vars))
            .collect();
        let eq_slices: Vec<&[E]> = all_eqs.iter().map(Vec::as_slice).collect();

        let u8_lut = make_u8_lut::<F>();
        // ONE single cache-hot RAM scan over all physical rows for all `m` DEEP samples!
        let flat_all: Vec<Vec<E>> = (0..total_phys_rows)
            .into_par_iter()
            .map(|idx| {
                let (t, i) = flat_row_map[idx];
                let mut res = states[t].dot_base_multi_row(i, row_len, &eq_slices, &u8_lut);
                if q > 0 {
                    for s in 0..m_deep {
                        res[s] += all_alpha_row_pows[s]
                            * eval_poly_base_at_ext::<F, E>(&states[t].zk_tails[i], all_alphas[s]);
                    }
                }
                for v in &mut res {
                    *v = v.canonicalized();
                }
                res
            })
            .collect();

        let mut per_sample: Vec<Vec<Vec<E>>> = (0..m_deep)
            .map(|s| {
                (0..num_tables)
                    .map(|t| {
                        let off = row_offsets[t];
                        (0..table_phys_rows[t])
                            .map(|i| flat_all[off + i][s])
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let mut eq_iter = all_eqs.into_iter();
        let eq_0 = eq_iter.next().unwrap();
        let eq_1 = eq_iter.next().unwrap();
        let extra_eqs: Vec<Vec<E>> = eq_iter.collect();
        let mut eval_iter = per_sample.drain(..);
        let evals_0 = eval_iter.next().unwrap();
        let evals_1 = eval_iter.next().unwrap();
        let extra_evals: Vec<Vec<Vec<E>>> = eval_iter.collect();
        transcript.append_message(
            b"LiftWHIR BEEP batch DEEP evals v2",
            &(&evals_0, &evals_1, &extra_evals),
        );
        (
            alpha_0,
            all_alpha_row_pows[0],
            eq_0,
            evals_0,
            alpha_1,
            all_alpha_row_pows[1],
            eq_1,
            evals_1,
            extra_alphas,
            all_alpha_row_pows[2..].to_vec(),
            extra_eqs,
            extra_evals,
        )
    } else {
        // Two-round DEEP-OOD (`refs/2026-3053.pdf`, Theorem 1.1 & 3.1):
        // Round 1 OOD sample -> prover replies -> absorbed BEFORE drawing Round 2 OOD sample!
        let batch_deep_alpha = sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha");
        let batch_alpha_row_pow = if q > 0 {
            pow_ext::<F, E>(batch_deep_alpha, row_len)
        } else {
            E::zero()
        };
        let batch_deep_eq = build_pow_eq_table::<E>(batch_deep_alpha, params.inner.num_vars);
        let u8_lut = make_u8_lut::<F>();
        let flat_deep: Vec<E> = (0..total_phys_rows)
            .into_par_iter()
            .map(|idx| {
                let (t, i) = flat_row_map[idx];
                let mut v = states[t].dot_base_row(i, row_len, &batch_deep_eq, &u8_lut);
                if q > 0 {
                    v += batch_alpha_row_pow
                        * eval_poly_base_at_ext::<F, E>(&states[t].zk_tails[i], batch_deep_alpha);
                }
                v
            })
            .collect();
        let batch_deep_evals: Vec<Vec<E>> = (0..num_tables)
            .map(|t| flat_deep[row_offsets[t]..row_offsets[t] + table_phys_rows[t]].to_vec())
            .collect();
        transcript.append_message(b"LiftWHIR batch DEEP evals", &batch_deep_evals);

        let batch_deep_alpha_2 =
            sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha round 2");
        let batch_alpha_row_pow_2 = if q > 0 {
            pow_ext::<F, E>(batch_deep_alpha_2, row_len)
        } else {
            E::zero()
        };
        let batch_deep_eq_2 = build_pow_eq_table::<E>(batch_deep_alpha_2, params.inner.num_vars);
        let flat_deep_2: Vec<E> = (0..total_phys_rows)
            .into_par_iter()
            .map(|idx| {
                let (t, i) = flat_row_map[idx];
                let mut v = states[t].dot_base_row(i, row_len, &batch_deep_eq_2, &u8_lut);
                if q > 0 {
                    v += batch_alpha_row_pow_2
                        * eval_poly_base_at_ext::<F, E>(&states[t].zk_tails[i], batch_deep_alpha_2);
                }
                v
            })
            .collect();
        let batch_deep_evals_2: Vec<Vec<E>> = (0..num_tables)
            .map(|t| flat_deep_2[row_offsets[t]..row_offsets[t] + table_phys_rows[t]].to_vec())
            .collect();
        transcript.append_message(b"LiftWHIR batch DEEP evals round 2", &batch_deep_evals_2);
        (
            batch_deep_alpha,
            batch_alpha_row_pow,
            batch_deep_eq,
            batch_deep_evals,
            batch_deep_alpha_2,
            batch_alpha_row_pow_2,
            batch_deep_eq_2,
            batch_deep_evals_2,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )
    };

    // Optional VEIL/CFW26 full-extension random mask (`E::D` independent base-field rows
    // folded with `E::monomial(d)`) committed BEFORE `row_challenges` so EVERY coordinate
    // of the combined polynomial `f_evals` and `combined_tail` is 100% uniform in `E`.
    let zk_mask_state = if q > 0 {
        if states.iter().enumerate().any(|(t, s)| s.zk_tails.len() != table_phys_rows[t]) {
            return Err(Error("LiftWHIR state missing zk_tails"));
        }
        let ext_deg = E::D;
        let row_domain_len = params.inner.domain_len(0);
        let row_root = params.inner.domain_root;
        let mut seed_rng = rand::rng();
        let mask_rows: Vec<(Vec<F>, Vec<F>, Vec<F>)> = mask_row_seeds(&mut seed_rng, ext_deg)
            .into_par_iter()
            .map(|s| {
                let mut r = rand::rngs::StdRng::from_seed(s);
                let msg = draw_mask_values(row_len, &mut || F::random(&mut r));
                let mut coeffs = Vec::with_capacity(row_len + q);
                coeffs.extend_from_slice(&msg);
                evals_to_monomial_coeffs_serial(&mut coeffs);
                let tail = draw_lift_tail(&mut coeffs, q, &mut || F::random(&mut r));
                let cw = fft_bit_reversed_ntt_serial_from_coeffs(&coeffs, row_domain_len, row_root);
                (msg, tail, cw)
            })
            .collect();
        let mut mask_msgs = Vec::with_capacity(ext_deg);
        let mut mask_tails = Vec::with_capacity(ext_deg);
        let mut mask_cws = Vec::with_capacity(ext_deg);
        for (m, t, cw) in mask_rows {
            mask_msgs.push(m);
            mask_tails.push(t);
            mask_cws.push(cw);
        }
        let k0 = params.inner.folding_factors[0];
        let block_size = 1usize << k0;
        let num_blocks = row_domain_len / block_size;
        let mask_leaves =
            hash_lift_column_leaves_8x::<F, H>(&context, &mask_cws, block_size, num_blocks);
        let mut mask_tree = MerkleTree::<H>::new();
        mask_tree.generate(&mask_leaves);

        let mut mask_eval_claim = E::zero();
        let mut mask_deep_eval = E::zero();
        let mut mask_deep_eval_2 = E::zero();
        let mut mask_extra_deep_evals = vec![E::zero(); extra_deep_rounds];
        for d in 0..ext_deg {
            let basis = E::monomial(d);
            let eval_d = E::dot_base(&row_weights, &mask_msgs[d]);
            let deep_d = E::dot_base(&batch_deep_eq, &mask_msgs[d])
                + batch_alpha_row_pow
                    * eval_poly_base_at_ext::<F, E>(&mask_tails[d], batch_deep_alpha);
            let deep_d_2 = E::dot_base(&batch_deep_eq_2, &mask_msgs[d])
                + batch_alpha_row_pow_2
                    * eval_poly_base_at_ext::<F, E>(&mask_tails[d], batch_deep_alpha_2);
            mask_eval_claim += basis * eval_d;
            mask_deep_eval += basis * deep_d;
            mask_deep_eval_2 += basis * deep_d_2;
            for k in 0..extra_deep_rounds {
                let extra_d = E::dot_base(&beep_extra_deep_eqs[k], &mask_msgs[d])
                    + beep_extra_alpha_row_pows[k]
                        * eval_poly_base_at_ext::<F, E>(&mask_tails[d], beep_extra_deep_alphas[k]);
                mask_extra_deep_evals[k] += basis * extra_d;
            }
        }
        let wire_mask_eval_claim = match blinded {
            Some((_, _, mask_otp)) => mask_eval_claim + mask_otp,
            None => mask_eval_claim,
        };
        transcript.append_message(
            b"LiftWHIR VEIL ZK mask commit v3",
            &(
                mask_tree.root,
                wire_mask_eval_claim,
                mask_deep_eval,
                mask_deep_eval_2,
            ),
        );
        if !mask_extra_deep_evals.is_empty() {
            transcript.append_message(
                b"LiftWHIR VEIL ZK BEEP extra mask deep evals v1",
                &mask_extra_deep_evals,
            );
        }
        Some((
            mask_msgs,
            mask_tails,
            mask_cws,
            mask_tree,
            mask_eval_claim,
            mask_deep_eval,
            mask_deep_eval_2,
            mask_extra_deep_evals,
        ))
    } else {
        None
    };

    let row_challenges: Vec<E> = (0..total_phys_rows)
        .map(|_| transcript.get_challenge(b"LiftWHIR multi-root row fold r"))
        .collect();
    let y_eval_otp = if let Some((_, row_otps, mask_otp)) = blinded {
        let mut s = mask_otp;
        for t in 0..num_tables {
            let base_off = row_offsets[t];
            for i in 0..table_phys_rows[t] {
                s += row_challenges[base_off + i] * row_otps[t][i];
            }
        }
        transcript.append_message(b"LiftWHIR VEIL ZK blinded y_eval_otp v1", &s);
        s
    } else {
        E::zero()
    };

    let ext_basis: Vec<E> = (0..E::D).map(E::monomial).collect();
    // Compute and absorb `combined_tail` BEFORE squeezing `deep_gamma` and `deep_gamma_2`
    // so the VEIL tail terms shifting `y_deep` and `y_deep_2` are strictly Fiat-Shamir bound!
    let combined_tail: Vec<E> = if let Some((_, mask_tails, _, _, _, _, _, _)) = &zk_mask_state {
        let tail: Vec<E> = (0..q)
            .into_par_iter()
            .map(|k| {
                let mut acc = E::zero();
                for (d, mt) in mask_tails.iter().enumerate() {
                    acc += ext_basis[d] * mt[k];
                }
                for (t, st) in states.iter().enumerate() {
                    let base_off = row_offsets[t];
                    for i in 0..table_phys_rows[t] {
                        acc += row_challenges[base_off + i] * st.zk_tails[i][k];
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

    let deep_gamma: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma");
    let deep_gamma_2: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma round 2");
    let beep_extra_deep_gammas: Vec<E> = (0..extra_deep_rounds)
        .map(|_| transcript.get_challenge(b"LiftWHIR BEEP extra DEEP gamma v1"))
        .collect();
    let _ = &beep_extra_deep_alphas;

    // Cache-friendly lazy-160-bit tiled folding of all physical base-field rows (+ full-`E` VEIL mask rows),
    // expanding compact `u8` rows on the fly in L1-resident tiles (`0` full-table expansion!).
    let mut f_evals = vec![E::zero(); row_len];
    let tile = 256usize.min(row_len).max(1);
    let any_u8 = states.iter().any(|st| st.is_u8());
    let total_src_rows =
        total_phys_rows + zk_mask_state.as_ref().map_or(0, |s| s.0.len());
    let mut all_row_coeffs: Vec<E> = Vec::with_capacity(total_src_rows);
    if !any_u8 {
        let mut all_row_slices: Vec<&[F]> = Vec::with_capacity(total_src_rows);
        if let Some((mask_msgs, _, _, _, _, _, _, _)) = &zk_mask_state {
            for (d, m) in mask_msgs.iter().enumerate() {
                all_row_coeffs.push(ext_basis[d]);
                all_row_slices.push(m.as_slice());
            }
        }
        for (t, st) in states.iter().enumerate() {
            let base_off = row_offsets[t];
            for i in 0..table_phys_rows[t] {
                all_row_coeffs.push(row_challenges[base_off + i]);
                all_row_slices.push(&st.evals[i * row_len..(i + 1) * row_len]);
            }
        }
        f_evals
            .par_chunks_mut(tile)
            .enumerate()
            .for_each_init(
                || Vec::<&[F]>::with_capacity(total_src_rows),
                |tile_rows, (tile_idx, out)| {
                    let j_start = tile_idx * tile;
                    let j_end = j_start + out.len();
                    tile_rows.clear();
                    for &r in &all_row_slices {
                        tile_rows.push(&r[j_start..j_end]);
                    }
                    E::combine_base_rows(out, &all_row_coeffs, tile_rows);
                },
            );
    } else {
        let u8_lut = make_u8_lut::<F>();
        enum RowSrc<'a, F> {
            Field(&'a [F]),
            U8(&'a [u8]),
        }
        let mut all_srcs: Vec<RowSrc<'_, F>> = Vec::with_capacity(total_src_rows);
        if let Some((mask_msgs, _, _, _, _, _, _, _)) = &zk_mask_state {
            for (d, m) in mask_msgs.iter().enumerate() {
                all_row_coeffs.push(ext_basis[d]);
                all_srcs.push(RowSrc::Field(m.as_slice()));
            }
        }
        for (t, st) in states.iter().enumerate() {
            let base_off = row_offsets[t];
            for i in 0..table_phys_rows[t] {
                all_row_coeffs.push(row_challenges[base_off + i]);
                if st.is_u8() {
                    all_srcs.push(RowSrc::U8(st.row_u8_slice(i, row_len)));
                } else {
                    all_srcs.push(RowSrc::Field(&st.evals[i * row_len..(i + 1) * row_len]));
                }
            }
        }
        f_evals
            .par_chunks_mut(tile)
            .enumerate()
            .for_each_init(
                || vec![F::zero(); total_src_rows * tile],
                |scratch, (tile_idx, out)| {
                    let j_start = tile_idx * tile;
                    let tlen = out.len();
                    let j_end = j_start + tlen;
                    for (idx, src) in all_srcs.iter().enumerate() {
                        if let RowSrc::U8(u8_row) = src {
                            let dst = &mut scratch[idx * tile..idx * tile + tlen];
                            if j_start >= u8_row.len() {
                                dst.fill(F::zero());
                            } else {
                                let avail = (u8_row.len() - j_start).min(tlen);
                                for (d, &b) in dst[..avail].iter_mut().zip(&u8_row[j_start..j_start + avail]) {
                                    *d = u8_lut[b as usize];
                                }
                                if avail < tlen {
                                    dst[avail..tlen].fill(F::zero());
                                }
                            }
                        }
                    }
                    let mut tile_rows: Vec<&[F]> = Vec::with_capacity(total_src_rows);
                    for (idx, src) in all_srcs.iter().enumerate() {
                        match src {
                            RowSrc::Field(f_row) => tile_rows.push(&f_row[j_start..j_end]),
                            RowSrc::U8(_) => tile_rows.push(&scratch[idx * tile..idx * tile + tlen]),
                        }
                    }
                    E::combine_base_rows(out, &all_row_coeffs, &tile_rows);
                },
            );
    }

    row_weights
        .par_iter_mut()
        .zip(batch_deep_eq.par_iter())
        .zip(batch_deep_eq_2.par_iter())
        .for_each(|((dst, &eq1), &eq2)| {
            *dst += deep_gamma * eq1 + deep_gamma_2 * eq2;
        });
    for (eq_k, &gamma_k) in beep_extra_deep_eqs.iter().zip(&beep_extra_deep_gammas) {
        row_weights
            .par_iter_mut()
            .zip(eq_k.par_iter())
            .for_each(|(dst, &eqv)| {
                *dst += gamma_k * eqv;
            });
    }
    let mut y_eval = zk_mask_state.as_ref().map_or(E::zero(), |s| s.4);
    let mut y_deep = zk_mask_state.as_ref().map_or(E::zero(), |s| s.5);
    let mut y_deep_2 = zk_mask_state.as_ref().map_or(E::zero(), |s| s.6);
    for t in 0..num_tables {
        let base_off = row_offsets[t];
        for i in 0..table_phys_rows[t] {
            let r = row_challenges[base_off + i];
            y_eval += r * row_eval_claims[t][i];
            y_deep += r * batch_deep_evals[t][i];
            y_deep_2 += r * batch_deep_evals_2[t][i];
        }
    }
    if q > 0 {
        y_deep -=
            batch_alpha_row_pow * eval_poly_ext_at_ext::<F, E>(&combined_tail, batch_deep_alpha);
        y_deep_2 -= batch_alpha_row_pow_2
            * eval_poly_ext_at_ext::<F, E>(&combined_tail, batch_deep_alpha_2);
    }
    let mut sigma = y_eval + deep_gamma * y_deep + deep_gamma_2 * y_deep_2;
    for (k, (evals_k, &gamma_k)) in beep_extra_deep_evals
        .iter()
        .zip(&beep_extra_deep_gammas)
        .enumerate()
    {
        let mut y_k = zk_mask_state.as_ref().map_or(E::zero(), |s| s.7[k]);
        for t in 0..num_tables {
            let base_off = row_offsets[t];
            for i in 0..table_phys_rows[t] {
                y_k += row_challenges[base_off + i] * evals_k[t][i];
            }
        }
        if q > 0 {
            y_k -= beep_extra_alpha_row_pows[k]
                * eval_poly_ext_at_ext::<F, E>(&combined_tail, beep_extra_deep_alphas[k]);
        }
        sigma += gamma_k * y_k;
    }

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
    let mut zk_tail_evals: Vec<E> = Vec::new();
    let mut zk_tail_batch_quotient: Vec<E> = Vec::new();
    let mut rounds = Vec::with_capacity(num_rounds.saturating_sub(1));
    let mut prev_ext_codeword: Option<Vec<E>> = None;
    let mut prev_ext_tree: Option<MerkleTree<H>> = None;
    let mut prev_beep_post: Vec<(E, E)> = Vec::new();

    for round in 1..num_rounds {
        let m_i = inner.round_vars(round);
        let domain_len_i = inner.domain_len(round);
        let omega_i = inner.domain_generator(round);
        let k_i = inner.folding_factors[round];
        let block_size_i = 1usize << k_i;

        let mut coeffs_i = f_evals.clone();
        evals_to_monomial_coeffs(&mut coeffs_i);
        let codeword_i = fft_bit_reversed_ext::<F, E>(&coeffs_i, domain_len_i, omega_i);
        let leaves_i = hash_ext_blocks_8x::<E, H>(&inner_context, round, &codeword_i, block_size_i);
        let mut tree_i = MerkleTree::<H>::new();
        tree_i.generate(&leaves_i);
        let root_i = tree_i.root;

        transcript.append_message(b"WHIR round root v1", &(round as u64, root_i));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");
        let mut beep_zs = Vec::new();
        let mut beep_ys = Vec::new();
        let mut beep_extra_ood_evals = Vec::new();
        let y_ood = if inner.beep_samples >= 2 {
            beep_zs.reserve(inner.beep_samples);
            beep_zs.push(z_ood);
            for _ in 1..inner.beep_samples {
                beep_zs.push(sample_ext_challenge::<F, E>(
                    transcript,
                    b"BEEP extra ood point v1",
                ));
            }
            beep_ys = beep_zs
                .par_iter()
                .map(|&zs| eval_multilinear_at_pow(&f_evals, zs, m_i).canonicalized())
                .collect();
            let y0 = beep_ys[0];
            beep_extra_ood_evals.extend_from_slice(&beep_ys[1..]);
            transcript.append_message(
                b"WHIR BEEP ood evals v2",
                &(round as u64, y0, &beep_extra_ood_evals),
            );
            y0
        } else {
            let y0 = eval_multilinear_at_pow(&f_evals, z_ood, m_i);
            transcript.append_message(b"WHIR ood eval v1", &(round as u64, y0));
            y0
        };

        let round_pow_nonce = grind_pow::<H, E>(transcript, inner.pow_bits);

        let prev_k = inner.folding_factors[round - 1];
        let prev_domain_bits = inner.domain_bits(round - 1);
        let prev_num_blocks = 1usize << (prev_domain_bits - prev_k);
        let t_prev = inner.queries[round - 1];
        let query_indices = sample_indices(transcript, prev_num_blocks, t_prev);
        let gamma_i = sample_ext_challenge::<F, E>(transcript, b"WHIR shift gamma v1");

        let prev_omega = inner.domain_generator(round - 1);
        let prev_block_size = 1usize << prev_k;
        let (unique_indices, ranks) = ranked_queries(&query_indices);
        let folded_unique: Vec<E>;
        let mut ext_opening: Option<LiftExtMultiOpening<E, H::Output>> = None;

        if round == 1 {
            column_values =
                extract_multi_lift_columns(params, states, &unique_indices, prev_block_size);
            column_multiproofs = groups
                .par_iter()
                .map(|(_, members)| states[members[0]].tree.query_multi(&unique_indices))
                .collect();
            if let Some((_, _, mask_cws, mask_tree, _, _, _, _)) = &zk_mask_state {
                let ext_deg = E::D;
                zk_mask_col_values = unique_indices
                    .iter()
                    .map(|&block_idx| {
                        let start = block_idx * prev_block_size;
                        let mut flat = Vec::with_capacity(ext_deg * prev_block_size);
                        for cw in mask_cws {
                            flat.extend_from_slice(&cw[start..start + prev_block_size]);
                        }
                        flat
                    })
                    .collect();
                zk_mask_multiproof = Some(mask_tree.query_multi(&unique_indices));
            }
            let prev_domain_mask = (1usize << prev_domain_bits) - 1;
            if q > 0 {
                let mut tail_points = Vec::with_capacity(unique_indices.len() * prev_block_size);
                for &block_idx in &unique_indices {
                    for j in 0..prev_block_size {
                        let global_idx = (block_idx << prev_k) | j;
                        let exp = bit_reverse_index(global_idx, prev_domain_bits);
                        tail_points.push(pow_u64(prev_omega, exp as u64));
                    }
                }
                let (evals, quotient) = prove_batch_tail_eval::<F, E>(&combined_tail, &tail_points);
                transcript.append_message(
                    b"LiftWHIR VEIL 2026-448 batch tail v1",
                    &(&evals, &quotient),
                );
                let _z_tail =
                    sample_ext_challenge::<F, E>(transcript, b"LiftWHIR VEIL 2026-448 batch z");
                zk_tail_evals = evals;
                zk_tail_batch_quotient = quotient;
            }
            folded_unique = unique_indices
                .par_iter()
                .enumerate()
                .map(|(u_pos, &block_idx)| {
                    let mut combined = vec![E::zero(); prev_block_size];
                    if q > 0 {
                        let flat_mask = &zk_mask_col_values[u_pos];
                        for d in 0..E::D {
                            let b = ext_basis[d];
                            let slice = &flat_mask[d * prev_block_size..(d + 1) * prev_block_size];
                            for (dst, &mv) in combined.iter_mut().zip(slice) {
                                *dst += b * mv;
                            }
                        }
                    }
                    for t in 0..num_tables {
                        let flat = &column_values[t][u_pos];
                        let base_off = row_offsets[t];
                        for i in 0..table_phys_rows[t] {
                            let r = row_challenges[base_off + i];
                            let slice = &flat[i * prev_block_size..(i + 1) * prev_block_size];
                            for (dst, &val) in combined.iter_mut().zip(slice) {
                                *dst += r * val;
                            }
                        }
                    }
                    if q > 0 {
                        let base_off = u_pos * prev_block_size;
                        for j in 0..prev_block_size {
                            let global_idx = (block_idx << prev_k) | j;
                            let exp = bit_reverse_index(global_idx, prev_domain_bits);
                            let x_pow = pow_u64(
                                prev_omega,
                                ((exp * row_len) & prev_domain_mask) as u64,
                            );
                            combined[j] -= zk_tail_evals[base_off + j] * x_pow;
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
        } else {
            let prev_cw = prev_ext_codeword.as_ref().expect("prev codeword");
            let prev_t = prev_ext_tree.as_ref().expect("prev tree");
            let blocks: Vec<Vec<E>> = unique_indices
                .iter()
                .map(|&block_idx| {
                    let start = block_idx * prev_block_size;
                    prev_cw[start..start + prev_block_size].to_vec()
                })
                .collect();
            let multiproof = prev_t.query_multi(&unique_indices);
            folded_unique = unique_indices
                .par_iter()
                .zip(blocks.par_iter())
                .map(|(&block_idx, block)| {
                    fold_block_ext(block, block_idx, prev_domain_bits, prev_omega, &prev_alphas)
                })
                .collect();
            ext_opening = Some(LiftExtMultiOpening { blocks, multiproof });
        }

        let mut gamma_pow = gamma_i;
        sigma += gamma_pow * y_ood;
        add_pow_eq_table(&mut row_weights, z_ood, m_i, gamma_pow);
        for (&zs, &ys) in beep_zs.iter().skip(1).zip(beep_ys.iter().skip(1)) {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * ys;
            add_pow_eq_table(&mut row_weights, zs, m_i, gamma_pow);
        }
        for &(pz, pb) in &prev_beep_post {
            gamma_pow *= gamma_i;
            sigma += gamma_pow * pb;
            add_pow_eq_table(&mut row_weights, pz, m_i, gamma_pow);
        }

        let mut base_pts_and_scales = Vec::with_capacity(t_prev);
        let prev_folded_omega = pow_u64(prev_omega, 1u64 << prev_k);
        let prev_folded_bits = prev_domain_bits - prev_k;
        for (&block_idx, rank) in query_indices.iter().zip(ranks) {
            let folded_val = folded_unique[rank];
            gamma_pow *= gamma_i;
            sigma += gamma_pow * folded_val;
            let z_j = pow_u64(
                prev_folded_omega,
                bit_reverse_index(block_idx, prev_folded_bits) as u64,
            );
            base_pts_and_scales.push((z_j, gamma_pow));
        }
        add_many_pow_eq_tables_base::<F, E>(&mut row_weights, &base_pts_and_scales, m_i);

        let (sumcheck_i, alphas_i, beep_fold_halves, post_zs, post_bs) =
            prove_sumcheck_rounds_beep(
                transcript,
                &mut f_evals,
                &mut row_weights,
                &mut sigma,
                k_i,
                round,
                &beep_zs,
                &beep_ys,
            );
        prev_beep_post = post_zs.into_iter().zip(post_bs).collect();

        rounds.push(LiftRoundProof {
            root: root_i,
            ood_eval: y_ood,
            beep_extra_ood_evals,
            beep_fold_halves,
            ext_opening,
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

    let mut final_ext_opening: Option<LiftExtMultiOpening<E, H::Output>> = None;
    if num_rounds == 1 {
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        column_values =
            extract_multi_lift_columns(params, states, &unique_indices, last_block_size);
        column_multiproofs = groups
            .par_iter()
            .map(|(_, members)| states[members[0]].tree.query_multi(&unique_indices))
            .collect();
        if let Some((_, _, mask_cws, mask_tree, _, _, _, _)) = &zk_mask_state {
            let ext_deg = E::D;
            zk_mask_col_values = unique_indices
                .iter()
                .map(|&block_idx| {
                    let start = block_idx * last_block_size;
                    let mut flat = Vec::with_capacity(ext_deg * last_block_size);
                    for cw in mask_cws {
                        flat.extend_from_slice(&cw[start..start + last_block_size]);
                    }
                    flat
                })
                .collect();
            zk_mask_multiproof = Some(mask_tree.query_multi(&unique_indices));
            let last_omega = inner.domain_generator(last_round);
            let mut tail_points = Vec::with_capacity(unique_indices.len() * last_block_size);
            for &block_idx in &unique_indices {
                for j in 0..last_block_size {
                    let global_idx = (block_idx << last_k) | j;
                    let exp = bit_reverse_index(global_idx, last_domain_bits);
                    tail_points.push(pow_u64(last_omega, exp as u64));
                }
            }
            let (evals, quotient) = prove_batch_tail_eval::<F, E>(&combined_tail, &tail_points);
            transcript.append_message(
                b"LiftWHIR VEIL 2026-448 batch tail v1",
                &(&evals, &quotient),
            );
            let _z_tail =
                sample_ext_challenge::<F, E>(transcript, b"LiftWHIR VEIL 2026-448 batch z");
            zk_tail_evals = evals;
            zk_tail_batch_quotient = quotient;
        }
    } else {
        let prev_cw = prev_ext_codeword.as_ref().expect("last codeword");
        let prev_t = prev_ext_tree.as_ref().expect("last tree");
        let mut unique_indices = final_indices.clone();
        unique_indices.sort_unstable();
        unique_indices.dedup();
        let blocks: Vec<Vec<E>> = unique_indices
            .iter()
            .map(|&block_idx| {
                let start = block_idx * last_block_size;
                prev_cw[start..start + last_block_size].to_vec()
            })
            .collect();
        let multiproof = prev_t.query_multi(&unique_indices);
        final_ext_opening = Some(LiftExtMultiOpening { blocks, multiproof });
    }

    let zk_opening = zk_mask_state.map(
        |(
            _,
            _,
            _,
            mask_tree,
            mask_eval_claim,
            mask_deep_eval,
            mask_deep_eval_2,
            mask_extra_deep_evals,
        )| LiftZkOpening {
            mask_tree_root: mask_tree.root,
            mask_eval_claim: match blinded {
                Some((_, _, mask_otp)) => mask_eval_claim + mask_otp,
                None => mask_eval_claim,
            },
            mask_deep_eval,
            mask_deep_eval_2,
            mask_extra_deep_evals,
            combined_tail,
            mask_column_values: zk_mask_col_values,
            mask_multiproof: zk_mask_multiproof.unwrap_or(MerkleMultiProof {
                aux_hashes: Vec::new(),
            }),
            tail_evals: zk_tail_evals,
            tail_batch_quotient: zk_tail_batch_quotient,
        },
    );

    Ok((
        LiftMultiRootProof {
            tree_roots,
            group_indices,
            group_sizes,
            batch_deep_evals,
            batch_deep_evals_2,
            beep_extra_deep_evals,
            initial_sumcheck,
            column_values,
            column_multiproofs,
            rounds,
            final_poly,
            final_ext_opening,
            pow_nonce,
            zk_opening,
        },
        row_challenges,
        y_eval_otp,
    ))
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
    lift_verify_multi_root_inner::<F, E, H, W>(
        params,
        transcript,
        commitments,
        row_eval_claims,
        proof,
        None,
        eval_row_w0_on_final_cube,
    )
    .map(|_| ())
}

/// Verify an OTP-blinded HVZK (`z_IP = 0`) multi-root LiftWHIR proof, returning the drawn
/// `row_challenges` so the caller can authenticate `y_eval_otp`.
#[allow(clippy::too_many_arguments)]
pub fn lift_verify_multi_root_blinded<F, E, H, W>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    masked_row_eval_claims: &[Vec<E>],
    y_eval_otp: E,
    proof: &LiftMultiRootProof<F, E, H::Output>,
    eval_row_w0_on_final_cube: W,
) -> Result<Vec<E>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    if params.zk_tail_len == 0 {
        return Err(Error("lift_verify_multi_root_blinded requires zk_tail_len > 0"));
    }
    lift_verify_multi_root_inner::<F, E, H, W>(
        params,
        transcript,
        commitments,
        masked_row_eval_claims,
        proof,
        Some(y_eval_otp),
        eval_row_w0_on_final_cube,
    )
}

fn lift_row_layout<E>(
    claims: &[Vec<E>],
    deep: &[Vec<E>],
    second: &[Vec<E>],
    cap: usize,
) -> Result<(Vec<usize>, Vec<usize>, usize), Error> {
    let mut heights = Vec::with_capacity(claims.len());
    let mut offsets = Vec::with_capacity(claims.len());
    let mut total = 0usize;
    let mut t = 0;
    while t < claims.len() {
        let h = claims[t].len();
        if h == 0 || h > cap || deep[t].len() != h || second[t].len() != h {
            return Err(Error("unexpected LiftWHIR multi-root physical row count"));
        }
        offsets.push(total);
        heights.push(h);
        total = match total.checked_add(h) {
            Some(next) => next,
            None => return Err(Error("LiftWHIR physical row count overflow")),
        };
        t += 1;
    }
    Ok((heights, offsets, total))
}

// The physical-row layout has already checked all three shapes. Walk
// the challenges in that same table-major order, including unequal heights.
fn lift_mix<E: Field>(
    claims: &[Vec<E>],
    first: &[Vec<E>],
    second: &[Vec<E>],
    coefficients: &[E],
    initial: (E, E, E),
) -> (E, E, E) {
    let (mut y, mut u, mut v) = initial;
    let mut pos = 0;
    let mut t = 0;
    while t < claims.len() {
        let mut i = 0;
        while i < claims[t].len() {
            let r = coefficients[pos];
            y = y + r * claims[t][i];
            u = u + r * first[t][i];
            v = v + r * second[t][i];
            i += 1;
            pos += 1;
        }
        t += 1;
    }
    (y, u, v)
}

#[allow(clippy::too_many_arguments)]
fn lift_claim<F, E: Field, O>(
    claims: &[Vec<E>],
    first: &[Vec<E>],
    second: &[Vec<E>],
    coefficients: &[E],
    gamma: E,
    delta: E,
    mask: &Option<LiftZkOpening<F, E, O>>,
    otp: Option<E>,
    extra: &[Vec<Vec<E>>],
    finish_masked_or_beep: impl FnOnce(E, E, E) -> E,
) -> E {
    let (mut y, u, v) = match mask {
        Some(m) => (m.mask_eval_claim, m.mask_deep_eval, m.mask_deep_eval_2),
        None => (E::zero(), E::zero(), E::zero()),
    };
    if let Some(h) = otp {
        y = y - h;
    }
    let (y, u, v) = lift_mix(claims, first, second, coefficients, (y, u, v));
    if mask.is_some() || !extra.is_empty() {
        finish_masked_or_beep(y, u, v)
    } else {
        y + gamma * u + delta * v
    }
}

fn draw_whir_rows<E: Field>(transcript: &mut Transcript<E>, count: usize) -> Vec<E> {
    let mut rows = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        rows.push(transcript.get_challenge(b"LiftWHIR multi-root row fold r"));
        i += 1;
    }
    rows
}

#[allow(clippy::too_many_arguments)]
fn lift_verify_multi_root_inner<F, E, H, W>(
    params: &LiftParameters<F, E>,
    transcript: &mut Transcript<E>,
    commitments: &[Commitment<H::Output>],
    row_eval_claims: &[Vec<E>],
    proof: &LiftMultiRootProof<F, E, H::Output>,
    blinded_y_eval_otp: Option<E>,
    eval_row_w0_on_final_cube: W,
) -> Result<Vec<E>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    W: FnOnce(&[E]) -> Result<Vec<E>, Error>,
{
    let inner = &params.inner;
    let num_rounds = inner.num_rounds();
    let num_tables = commitments.len();
    if num_tables == 0
        || row_eval_claims.len() != num_tables
        || proof.tree_roots.len() != num_tables
        || proof.group_indices.len() != num_tables
        || proof.group_sizes.len() != num_tables
        || proof.batch_deep_evals.len() != num_tables
        || proof.batch_deep_evals_2.len() != num_tables
        || proof.column_values.len() != num_tables
        || proof.rounds.len() + 1 != num_rounds
        || proof.final_poly.len() != (1usize << inner.final_vars)
    {
        return Err(Error("unexpected LiftWHIR multi-root proof shape"));
    }
    let extra_deep_rounds = inner.beep_samples.saturating_sub(2);
    if proof.beep_extra_deep_evals.len() != extra_deep_rounds {
        return Err(Error("unexpected LiftWHIR BEEP extra DEEP round count"));
    }
    let (table_phys_rows, row_offsets, total_phys_rows) = lift_row_layout(
        row_eval_claims,
        &proof.batch_deep_evals,
        &proof.batch_deep_evals_2,
        params.num_rows,
    )?;
    for evals_k in &proof.beep_extra_deep_evals {
        if evals_k.len() != num_tables {
            return Err(Error("unexpected LiftWHIR BEEP extra DEEP table count"));
        }
        for t in 0..num_tables {
            if evals_k[t].len() != table_phys_rows[t] {
                return Err(Error("unexpected LiftWHIR BEEP extra DEEP physical row count"));
            }
        }
    }

    let groups = resolve_lift_groups(&proof.tree_roots, &proof.group_indices, &proof.group_sizes)?;
    if proof.column_multiproofs.len() != groups.len() {
        return Err(Error("unexpected LiftWHIR multi-root group multiproof count"));
    }

    let context = params.context::<H>();
    let bound_roots = verify_table_roots::<H>(
        true,
        &context,
        commitments,
        &proof.tree_roots,
        &proof.group_indices,
        &proof.group_sizes,
        Error("LiftWHIR multi-root commitment binding mismatch"),
    )?;

    transcript.append_message(
        b"HasteBoots LiftWHIR multi-root v3",
        &(
            context,
            &bound_roots,
            &proof.tree_roots,
            &proof.group_indices,
            &proof.group_sizes,
            row_eval_claims,
        ),
    );
    let q = params.zk_tail_len;
    let batch_deep_alpha =
        sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha");
    if inner.beep_samples < 2 {
        transcript.append_message(b"LiftWHIR batch DEEP evals", &proof.batch_deep_evals);
    }
    let batch_deep_alpha_2 =
        sample_ext_challenge::<F, E>(transcript, b"LiftWHIR batch DEEP alpha round 2");
    let mut beep_extra_deep_alphas = Vec::with_capacity(extra_deep_rounds);
    if inner.beep_samples >= 2 {
        for _ in 0..extra_deep_rounds {
            beep_extra_deep_alphas.push(sample_ext_challenge::<F, E>(
                transcript,
                b"LiftWHIR BEEP extra DEEP alpha v1",
            ));
        }
        transcript.append_message(
            b"LiftWHIR BEEP batch DEEP evals v2",
            &(
                &proof.batch_deep_evals,
                &proof.batch_deep_evals_2,
                &proof.beep_extra_deep_evals,
            ),
        );
    } else {
        transcript.append_message(
            b"LiftWHIR batch DEEP evals round 2",
            &proof.batch_deep_evals_2,
        );
    }
    let row_len = 1usize << inner.num_vars;
    let zk_opt = if q > 0 {
        let zko = proof
            .zk_opening
            .as_ref()
            .ok_or(Error("missing LiftWHIR VEIL ZK opening"))?;
        if zko.combined_tail.len() != q {
            return Err(Error("unexpected LiftWHIR VEIL ZK combined_tail length"));
        }
        if zko.mask_extra_deep_evals.len() != extra_deep_rounds {
            return Err(Error("unexpected LiftWHIR VEIL ZK BEEP extra mask deep eval count"));
        }
        transcript.append_message(
            b"LiftWHIR VEIL ZK mask commit v3",
            &(
                zko.mask_tree_root,
                zko.mask_eval_claim,
                zko.mask_deep_eval,
                zko.mask_deep_eval_2,
            ),
        );
        if !zko.mask_extra_deep_evals.is_empty() {
            transcript.append_message(
                b"LiftWHIR VEIL ZK BEEP extra mask deep evals v1",
                &zko.mask_extra_deep_evals,
            );
        }
        Some(zko)
    } else {
        if proof.zk_opening.is_some() {
            return Err(Error("unexpected LiftWHIR VEIL ZK opening in non-ZK mode"));
        }
        None
    };

    let row_challenges = draw_whir_rows(transcript, total_phys_rows);
    if let Some(y_otp) = blinded_y_eval_otp {
        transcript.append_message(b"LiftWHIR VEIL ZK blinded y_eval_otp v1", &y_otp);
    }
    if let Some(zko) = &proof.zk_opening {
        transcript.append_message(b"LiftWHIR VEIL ZK combined tail v1", &zko.combined_tail);
    }
    let deep_gamma: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma");
    let deep_gamma_2: E = transcript.get_challenge(b"LiftWHIR DEEP batch gamma round 2");
    let mut beep_extra_deep_gammas = Vec::with_capacity(extra_deep_rounds);
    if extra_deep_rounds > 0 {
        for _ in 0..extra_deep_rounds {
            beep_extra_deep_gammas
                .push(transcript.get_challenge(b"LiftWHIR BEEP extra DEEP gamma v1"));
        }
    }

    let initial = lift_claim(
        row_eval_claims,
        &proof.batch_deep_evals,
        &proof.batch_deep_evals_2,
        &row_challenges,
        deep_gamma,
        deep_gamma_2,
        &proof.zk_opening,
        blinded_y_eval_otp,
        &proof.beep_extra_deep_evals,
        |y_eval, mut y_deep, mut y_deep_2| {
            if let Some(zko) = zk_opt {
                let alpha_row_pow = pow_ext::<F, E>(batch_deep_alpha, row_len);
                y_deep -=
                    alpha_row_pow * eval_poly_ext_at_ext::<F, E>(&zko.combined_tail, batch_deep_alpha);
                let alpha_row_pow_2 = pow_ext::<F, E>(batch_deep_alpha_2, row_len);
                y_deep_2 -= alpha_row_pow_2
                    * eval_poly_ext_at_ext::<F, E>(&zko.combined_tail, batch_deep_alpha_2);
            }
            let mut sigma = y_eval + deep_gamma * y_deep + deep_gamma_2 * y_deep_2;
            for (k, (evals_k, &gamma_k)) in proof
                .beep_extra_deep_evals
                .iter()
                .zip(&beep_extra_deep_gammas)
                .enumerate()
            {
                let mut y_k = zk_opt.map_or(E::zero(), |z| z.mask_extra_deep_evals[k]);
                for t in 0..num_tables {
                    let base_off = row_offsets[t];
                    for i in 0..table_phys_rows[t] {
                        y_k += row_challenges[base_off + i] * evals_k[t][i];
                    }
                }
                if let Some(zko) = zk_opt {
                    let alpha_row_pow_k = pow_ext::<F, E>(beep_extra_deep_alphas[k], row_len);
                    y_k -= alpha_row_pow_k
                        * eval_poly_ext_at_ext::<F, E>(&zko.combined_tail, beep_extra_deep_alphas[k]);
                }
                sigma += gamma_k * y_k;
            }
            sigma
        },
    );

    let inner_context = inner.context::<H>();
    let k0 = inner.folding_factors[0];
    let batch = verify_sumcheck_rounds(transcript, &proof.initial_sumcheck, initial, k0, 0)?;
    let start = whir_start(batch, inner.num_vars, num_rounds);

    let round_tables = RoundTables {
        extension_context: &inner_context,
        context: &context,
        groups: &groups,
        columns: &proof.column_values,
        paths: &proof.column_multiproofs,
        heights: &table_phys_rows,
        lifted: true,
    };
    let mut verify_round = |round: usize,
                        rp: &LiftRoundProof<E, H::Output>,
                        k_i: usize,
                        beep_samples: usize,
                        rounds: &[LiftRoundProof<E, H::Output>],
                        inner: &Parameters<F, E>,
                        input: &(&RoundTables<'_, F, H::Output>, &Option<LiftZkOpening<F, E, H::Output>>, &[E]),
                        state: WhirState<E>| {
        let tables = input.0;
        let m_i = inner.round_vars(round);

        transcript.append_message(b"WHIR round root v1", &(round as u64, rp.root));
        let z_ood = sample_ext_challenge::<F, E>(transcript, b"WHIR ood point v1");

        let expected_extra = beep_samples.saturating_sub(1);
        if rp.beep_extra_ood_evals.len() != expected_extra {
            return Err(Error("unexpected LiftWHIR BEEP extra OOD eval count"));
        }
        let mut beep_zs = Vec::new();
        let mut beep_ys = Vec::new();
        if beep_samples >= 2 {
            beep_zs.reserve(beep_samples);
            beep_ys.reserve(beep_samples);
            beep_zs.push(z_ood);
            for _ in 1..beep_samples {
                beep_zs.push(sample_ext_challenge::<F, E>(
                    transcript,
                    b"BEEP extra ood point v1",
                ));
            }
            beep_ys.push(rp.ood_eval);
            beep_ys.extend_from_slice(&rp.beep_extra_ood_evals);
            transcript.append_message(
                b"WHIR BEEP ood evals v2",
                &(round as u64, rp.ood_eval, &rp.beep_extra_ood_evals),
            );
        } else {
            transcript.append_message(b"WHIR ood eval v1", &(round as u64, rp.ood_eval));
        }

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

        let (unique_indices, ranks) = ranked_queries(&query_indices);
        if round == 1 {
            if rp.ext_opening.is_some() {
                return Err(Error("unexpected LiftWHIR multi-root ext openings at round 1"));
            }

            verify_table_paths::<F, H>(tables, &unique_indices, prev_folded_bits, prev_block_size)?;

            if let Some(zko) = input.1 {
                if zko.mask_column_values.len() != unique_indices.len() {
                    return Err(Error("unexpected LiftWHIR VEIL ZK mask column count"));
                }
                let expected_mask_len = E::D * prev_block_size;
                let mut mask_leaf_hashes = Vec::with_capacity(unique_indices.len());
                for (&block_idx, vals) in unique_indices.iter().zip(&zko.mask_column_values) {
                    if vals.len() != expected_mask_len {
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
                let mut tail_points = Vec::with_capacity(unique_indices.len() * prev_block_size);
                for &block_idx in &unique_indices {
                    for j in 0..prev_block_size {
                        let global_idx = (block_idx << prev_k) | j;
                        let exp = bit_reverse_index(global_idx, prev_domain_bits);
                        tail_points.push(pow_u64(prev_omega, exp as u64));
                    }
                }
                transcript.append_message(
                    b"LiftWHIR VEIL 2026-448 batch tail v1",
                    &(&zko.tail_evals, &zko.tail_batch_quotient),
                );
                let z_tail =
                    sample_ext_challenge::<F, E>(transcript, b"LiftWHIR VEIL 2026-448 batch z");
                verify_batch_tail_eval::<F, E>(
                    &zko.combined_tail,
                    &tail_points,
                    &zko.tail_evals,
                    &zko.tail_batch_quotient,
                    z_tail,
                )?;
            }
        } else {
            verify_ext_opening::<E, H>(
                tables.extension_context,
                round - 1,
                &rounds[round - 2].root,
                prev_folded_bits,
                prev_block_size,
                &unique_indices,
                &rp.ext_opening,
                (
                    Error("missing intermediate extension multiproof"),
                    Error("unexpected intermediate extension block count"),
                    Error("unexpected extension block size"),
                    Error("invalid intermediate extension Merkle multiproof"),
                ),
            )?;
        }

        let folded_unique = whir_replies(
            round,
            tables,
            input.1,
            input.2,
            &unique_indices,
            &rp.ext_opening,
            prev_domain_bits,
            prev_omega,
            &state.previous,
            || {
                let ext_basis: Vec<E> = (0..E::D).map(E::monomial).collect();
                let prev_domain_mask = (1usize << prev_domain_bits) - 1;
                unique_indices
                    .par_iter()
                    .enumerate()
                    .map(|(u_pos, &block_idx)| {
                        let mut combined = vec![E::zero(); prev_block_size];
                        if let Some(zko) = input.1 {
                            let flat_mask = &zko.mask_column_values[u_pos];
                            for d in 0..E::D {
                                let b = ext_basis[d];
                                let slice = &flat_mask[d * prev_block_size..(d + 1) * prev_block_size];
                                for (dst, &mv) in combined.iter_mut().zip(slice) {
                                    *dst += b * mv;
                                }
                            }
                        }
                        for t in 0..num_tables {
                            let flat = &proof.column_values[t][u_pos];
                            let base_off = row_offsets[t];
                            for i in 0..table_phys_rows[t] {
                                let r = row_challenges[base_off + i];
                                let slice = &flat[i * prev_block_size..(i + 1) * prev_block_size];
                                for (dst, &val) in combined.iter_mut().zip(slice) {
                                    *dst += r * val;
                                }
                            }
                        }
                        if let Some(zko) = input.1 {
                            let base_off = u_pos * prev_block_size;
                            for j in 0..prev_block_size {
                                let global_idx = (block_idx << prev_k) | j;
                                let exp = bit_reverse_index(global_idx, prev_domain_bits);
                                let x_pow = pow_u64(
                                    prev_omega,
                                    ((exp * row_len) & prev_domain_mask) as u64,
                                );
                                combined[j] -= zko.tail_evals[base_off + j] * x_pow;
                            }
                        }
                        fold_block_ext(
                            &combined,
                            block_idx,
                            prev_domain_bits,
                            prev_omega,
                            &state.previous,
                        )
                    })
                    .collect()
            },
        );

        let (shifted, constraint) = whir_shift(
            &state,
            z_ood,
            rp.ood_eval,
            gamma_i,
            &query_indices,
            &ranks,
            &folded_unique,
            prev_omega,
            prev_k,
            prev_folded_bits,
            inner.num_vars,
            m_i,
            beep_samples,
            &beep_zs,
            &beep_ys,
        );
        let next = verify_sumcheck_rounds_beep(
            transcript,
            &rp.sumcheck,
            &rp.beep_fold_halves,
            shifted,
            k_i,
            round,
            beep_samples,
            &beep_zs,
            &beep_ys,
        )?;
        let state = whir_next(state, constraint, next);
        if round + 1 == num_rounds && !state.post.is_empty() {
            for &(fz, fb) in &state.post {
                if eval_multilinear_at_pow(&proof.final_poly, fz, inner.final_vars) != fb {
                    return Err(Error("LiftWHIR BEEP final DEEP fold consistency check failed"));
                }
            }
        }
        Ok(state)
    };
    let result = visit_whir_rounds(
        &proof.rounds,
        &inner.folding_factors,
        inner.beep_samples,
        inner,
        &(&round_tables, &proof.zk_opening, row_challenges.as_slice()),
        &mut verify_round,
        start,
        Error("unexpected LiftWHIR multi-root proof shape"),
    )?;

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
    let (unique_indices, _) = ranked_queries(&final_indices);

    if num_rounds == 1 {
        if proof.final_ext_opening.is_some() {
            return Err(Error("unexpected final LiftWHIR multi-root ext openings"));
        }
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
                    let expected_flat_len = table_phys_rows[t] * last_block_size;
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
                    let group_flat_len: usize = members
                        .iter()
                        .map(|&t| table_phys_rows[t] * last_block_size)
                        .sum();
                    let mut concat = Vec::with_capacity(group_flat_len);
                    for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
                        concat.clear();
                        for &t in members {
                            let flat_vals = &proof.column_values[t][u_pos];
                            if flat_vals.len() != table_phys_rows[t] * last_block_size {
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

        let ext_basis: Vec<E> = (0..E::D).map(E::monomial).collect();
        if let Some(zko) = zk_opt {
            if zko.mask_column_values.len() != unique_indices.len() {
                return Err(Error("unexpected final LiftWHIR VEIL ZK mask column count"));
            }
            let expected_mask_len = E::D * last_block_size;
            let mut mask_leaf_hashes = Vec::with_capacity(unique_indices.len());
            for (&block_idx, vals) in unique_indices.iter().zip(&zko.mask_column_values) {
                if vals.len() != expected_mask_len {
                    return Err(Error("unexpected final LiftWHIR VEIL ZK mask block size"));
                }
                mask_leaf_hashes.push(hash_lift_column_leaf::<F, H>(&context, block_idx, vals));
            }
            if !MerkleTree::<H>::check_multi(
                &zko.mask_tree_root,
                last_folded_bits,
                &unique_indices,
                &mask_leaf_hashes,
                &zko.mask_multiproof,
            ) {
                return Err(Error("invalid final LiftWHIR VEIL ZK mask Merkle multiproof"));
            }
            let mut tail_points = Vec::with_capacity(unique_indices.len() * last_block_size);
            for &block_idx in &unique_indices {
                for j in 0..last_block_size {
                    let global_idx = (block_idx << last_k) | j;
                    let exp = bit_reverse_index(global_idx, last_domain_bits);
                    tail_points.push(pow_u64(last_omega, exp as u64));
                }
            }
            transcript.append_message(
                b"LiftWHIR VEIL 2026-448 batch tail v1",
                &(&zko.tail_evals, &zko.tail_batch_quotient),
            );
            let z_tail =
                sample_ext_challenge::<F, E>(transcript, b"LiftWHIR VEIL 2026-448 batch z");
            verify_batch_tail_eval::<F, E>(
                &zko.combined_tail,
                &tail_points,
                &zko.tail_evals,
                &zko.tail_batch_quotient,
                z_tail,
            )?;
        }

        let last_domain_mask = (1usize << last_domain_bits) - 1;
        for (u_pos, &block_idx) in unique_indices.iter().enumerate() {
            let mut combined = vec![E::zero(); last_block_size];
            if let Some(zko) = zk_opt {
                let flat_mask = &zko.mask_column_values[u_pos];
                for d in 0..E::D {
                    let b = ext_basis[d];
                    let slice = &flat_mask[d * last_block_size..(d + 1) * last_block_size];
                    for (dst, &mv) in combined.iter_mut().zip(slice) {
                        *dst += b * mv;
                    }
                }
            }
            for t in 0..num_tables {
                let flat = &proof.column_values[t][u_pos];
                let base_off = row_offsets[t];
                for i in 0..table_phys_rows[t] {
                    let r = row_challenges[base_off + i];
                    let slice = &flat[i * last_block_size..(i + 1) * last_block_size];
                    for (dst, &val) in combined.iter_mut().zip(slice) {
                        *dst += r * val;
                    }
                }
            }
            if let Some(zko) = zk_opt {
                let base_off = u_pos * last_block_size;
                for j in 0..last_block_size {
                    let global_idx = (block_idx << last_k) | j;
                    let exp = bit_reverse_index(global_idx, last_domain_bits);
                    let x_pow = pow_u64(
                        last_omega,
                        ((exp * row_len) & last_domain_mask) as u64,
                    );
                    combined[j] -= zko.tail_evals[base_off + j] * x_pow;
                }
            }
            let folded = fold_block_ext(
                &combined,
                block_idx,
                last_domain_bits,
                last_omega,
                &result.previous,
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
        let opening = verify_ext_opening::<E, H>(
            &inner_context,
            last_round,
            &proof.rounds[last_round - 1].root,
            last_folded_bits,
            last_block_size,
            &unique_indices,
            &proof.final_ext_opening,
            (
                Error("missing final extension multiproof"),
                Error("unexpected final extension block count"),
                Error("unexpected final extension block size"),
                Error("invalid final extension Merkle multiproof"),
            ),
        )?;
        if !whir_final_cosets(
            &opening.blocks,
            &unique_indices,
            last_domain_bits,
            last_k,
            last_omega,
            &result.previous,
            &proof.final_poly,
            inner.final_vars,
        ) {
            return Err(Error("final LiftWHIR multi-root polynomial coset consistency check failed"));
        }
    }

    let w_final = eval_row_w0_on_final_cube(&result.alphas)?;
    if w_final.len() != proof.final_poly.len() {
        return Err(Error("final LiftWHIR multi-root weight cube length mismatch"));
    }
    if !whir_lift_total(
        &result,
        &proof.final_poly,
        inner.final_vars,
        &w_final,
        batch_deep_alpha,
        deep_gamma,
        batch_deep_alpha_2,
        deep_gamma_2,
        extra_deep_rounds,
        &beep_extra_deep_alphas,
        &beep_extra_deep_gammas,
    ) {
        return Err(Error("final LiftWHIR multi-root sumcheck evaluation failed"));
    }
    Ok(row_challenges)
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
            padded.push(F::random(rng));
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
        mask_evals.push(F::random(rng));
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
    fn terminal_checks_match_explicit_weight_tables() {
        use algebra::GoldilocksExtension6 as Six;
        let value = |i: usize| {
            Six::from_base_fn(|j| F::new(((i * 11 + j + 1) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
        };
        for (vars, prefix) in [(0, 0), (0, 12), (1, 5), (6, 5), (6, 12), (9, 7)] {
            let poly: Vec<_> = (0..1 << vars).map(value).collect();
            let weights: Vec<_> = (0..poly.len()).map(|i| value(i + 1200)).collect();
            let mut state = WhirState {
                sigma: Six::zero(),
                alphas: (0..prefix).map(|i| value(i + 2000)).collect(),
                previous: vec![],
                constraints: vec![],
                post: vec![],
            };
            let mut table = weights.clone();
            let dot = |t: &[Six]| {
                poly.iter().zip(t).fold(Six::zero(), |s, (&x, &w)| s + x * w)
            };
            let add = |t: &mut [Six], offset: usize, mut z: Six, mut scale: Six| {
                for &x in &state.alphas[offset..] {
                    scale *= eq_term(z, x);
                    z *= z;
                }
                add_pow_eq_table(t, z, vars, scale);
            };
            for offset in [0, prefix / 2, prefix] {
                let gamma = value(offset + 3100);
                let points = vec![value(71), Six::zero(), value(71), Six::one(), value(37)];
                let mut power = gamma;
                for &z in &points {
                    assert_eq!(whir_tail_cube(&poly, z, vars), eval_multilinear_at_pow(&poly, z, vars));
                    add(&mut table, offset, z, power);
                    power *= gamma;
                }
                state.constraints.push(ShiftConstraint {
                    var_offset: offset,
                    m_i: prefix - offset + vars,
                    points,
                    gamma,
                });
            }
            state.sigma = dot(&table);
            assert!(whir_plain_total(&state, &poly, vars, &weights));
            state.sigma += Six::one();
            assert!(!whir_plain_total(&state, &poly, vars, &weights));
            assert!(!whir_plain_total(&state, &poly, vars, &weights[1..]));
            let (a, b, c, d) = (value(43), value(11), value(57), value(98));
            add(&mut table, 0, a, b);
            add(&mut table, 0, c, d);
            let zs = [value(83), value(16)];
            let gs = [value(53), value(38)];
            for i in 0..=zs.len() {
                state.sigma = dot(&table);
                assert!(whir_lift_total(&state, &poly, vars, &weights, a, b, c, d, i, &zs, &gs));
                state.sigma += Six::one();
                assert!(!whir_lift_total(&state, &poly, vars, &weights, a, b, c, d, i, &zs, &gs));
                if i < zs.len() {
                    add(&mut table, 0, zs[i], gs[i]);
                }
            }
        }
    }

    #[test]
    fn whir_round_visitor_binds_each_factor_and_stops_on_error() {
        for factors in [&[0, 4, 4, 4][..], &[0, 3, 2], &[1], &[0, 1, 3]] {
            for n in 0..=4 {
                let proofs: Vec<_> = (10..10 + n).collect();
                for fail in 1..=n + 1 {
                    let mut seen = Vec::new();
                    let result = visit_whir_rounds(
                        &proofs,
                        factors,
                        5,
                        &17usize,
                        &43u8,
                        &mut |i, &proof, k, beep, all, p, d, state| {
                            assert_eq!(state, i - 1);
                            assert_eq!(all, &proofs);
                            assert_eq!((*p, *d), (17, 43));
                            seen.push((i, proof, k, beep));
                            if i == fail { Err("stop") } else { Ok(i) }
                        },
                        0,
                        "shape",
                    );
                    if n + 1 != factors.len() {
                        assert_eq!(result, Err("shape"));
                        assert!(seen.is_empty());
                    } else {
                        assert_eq!(result, if fail <= n { Err("stop") } else { Ok(n) });
                        let expected: Vec<_> = (1..=n.min(fail))
                            .map(|i| (i, proofs[i - 1], factors[i], 5))
                            .collect();
                        assert_eq!(seen, expected);
                    }
                }
            }
        }
        assert_eq!(
            visit_whir_rounds::<u8, _, _, _, _>(
                &[], &[], 0, &(), &(), &mut |_, _, _, _, _, _, _, _| panic!(), (), "shape",
            ),
            Err("shape")
        );
    }

    #[test]
    fn zk_padded_length_checks_rounding() {
        // The sum fits, but the next power of two does not.
        assert!(matches!(
            Parameters::<F, E4>::new_zk(usize::BITS as usize - 1, 4, 1, 0),
            Err(Error("zk padded length overflow"))
        ));
        // 32 + 4 * 8 + 64 is exactly 128. One more query needs 256.
        for (queries, bits) in [(8, 7), (9, 8)] {
            let params = Parameters::<F, E4>::new_zk(5, 4, queries, 0).unwrap();
            assert_eq!(params.num_vars, bits);
        }
    }

    #[test]
    fn monomial_stages_recover_evaluations() {
        // Include both parallel cutovers and stored noncanonical words.
        for bits in [0, 1, 4, 5, 12, 13, 14] {
            let n = 1usize << bits;
            let input: Vec<F> = (0..n)
                .map(|i| {
                    let word = match i % 5 {
                        0 => u64::MAX,
                        1 => 0,
                        _ => (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                    };
                    bincode::serde::decode_from_slice(
                        &word.to_le_bytes(),
                        bincode::config::standard().with_fixed_int_encoding(),
                    )
                    .unwrap()
                    .0
                })
                .collect();
            let mut serial = input.clone();
            let mut parallel = input.clone();
            evals_to_monomial_coeffs_serial(&mut serial);
            evals_to_monomial_coeffs(&mut parallel);
            assert_eq!(serial, parallel);
            // Inverse Boolean zeta transform with scalar, index-based additions.
            for bit in (0..bits).rev() {
                let mask = 1 << bit;
                for i in 0..n {
                    if i & mask != 0 {
                        serial[i] = serial[i] + serial[i ^ mask];
                    }
                }
            }
            assert_eq!(serial, input);
        }
    }

    fn check_column_leaves<T: NTTField + Serialize>() {
        use crate::utils::hash::{Digest512, Shake256Hash};

        let ctx = Digest512(std::array::from_fn(|i| (3 * i) as u8));
        for (rows, width, count) in [(1, 1, 3), (3, 2, 8), (5, 4, 16), (17, 8, 32), (3, 2, 64)] {
            let words: Vec<Vec<T>> = (0..rows)
                .map(|r| (0..width * count).map(|j| T::from(r * 10000 + j)).collect())
                .collect();
            if let Some(view) = T::FIXED_LE_BYTES {
                for row in &words {
                    let encoded = bincode::serde::encode_to_vec(
                        row.as_slice(),
                        bincode::config::standard().with_fixed_int_encoding(),
                    )
                    .unwrap();
                    assert_eq!(view(row), &encoded[8..]);
                }
            }
            let actual = hash_lift_column_leaves_8x::<T, Shake256Hash>(&ctx, &words, width, count);
            assert_eq!(actual.len(), count);
            for (i, leaf) in actual.iter().enumerate() {
                let column: Vec<_> = words
                    .iter()
                    .flat_map(|r| r[i * width..(i + 1) * width].iter().copied())
                    .collect();
                assert_eq!(
                    *leaf,
                    hash_lift_column_leaf::<T, Shake256Hash>(&ctx, i, &column)
                );
            }
        }
    }

    #[test]
    fn lift_columns_match_scalar_for_each_byte_view() {
        assert_eq!(F::FIXED_LE_BYTES.is_some(), cfg!(target_endian = "little"));
        assert_eq!(
            algebra::BabyBear::FIXED_LE_BYTES.is_some(),
            cfg!(target_endian = "little")
        );
        assert!(E4::FIXED_LE_BYTES.is_none());
        assert!(algebra::BabyBearExetension::FIXED_LE_BYTES.is_none());
        check_column_leaves::<F>();
        check_column_leaves::<algebra::BabyBear>();
        if let Some(view) = F::FIXED_LE_BYTES {
            let bytes = u64::MAX.to_le_bytes();
            let (raw, _) = bincode::serde::decode_from_slice::<F, _>(
                &bytes,
                bincode::config::standard().with_fixed_int_encoding(),
            )
            .unwrap();
            assert_eq!(view(&[raw]), bytes);
        }
    }

    #[test]
    fn lift_group_plan_uses_each_buffer_length_and_checks_late_errors() {
        let inputs = [(7, vec![0; 6]), (1, vec![0; 2]), (7, vec![0; 4])];
        let (ranges, map) = plan_lift_group(&inputs, 2, 3).unwrap();
        assert_eq!(ranges, [(0, 3), (3, 1), (4, 2)]);
        assert_eq!(map, [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1)]);
        assert_eq!(plan_lift_group(&inputs, 0, 3), Err(LiftGroupError::Length));
        for (words, reason) in [
            (0, LiftGroupError::Length),
            (3, LiftGroupError::Length),
            (8, LiftGroupError::Count),
        ] {
            let malformed = [((), vec![0; 2]), ((), vec![0; words])];
            assert_eq!(plan_lift_group(&malformed, 2, 3), Err(reason));
        }
    }

    #[test]
    fn lift_batch_ranges_partition_rows_including_maximum_endpoint() {
        for total in 0usize..=1025 {
            let mut next = 0;
            assert_eq!(lift_batch_count(total), total.div_ceil(16));
            for i in 0..lift_batch_count(total) {
                let (start, end) = lift_batch_range(total, i);
                assert_eq!(start, next);
                assert_eq!(end, total.min(start + 16));
                next = end;
            }
            assert_eq!(next, total);
        }
        for total in usize::MAX - 32..=usize::MAX {
            let i = total.div_ceil(16) - 1;
            assert_eq!(lift_batch_count(total), i + 1);
            assert_eq!(lift_batch_range(total, i), (i * 16, total));
        }
    }

    #[test]
    fn lift_assembly_orders_slots_and_stops_at_first_error() {
        let plan = [(0, 2), (2, 1), (3, 1)];
        let flat = vec![vec![1], vec![2], vec![3], vec![4]];
        let inputs = || vec![String::from("a"), String::from("b"), String::from("c")];
        let finish = |x, rows, i, n, masks| Some(((i, n), (x, rows, masks)));
        let (cs, states) = assemble_lift_group(inputs(), &plan, flat.clone(), 1, finish).unwrap();
        assert_eq!(cs, [(0, 3), (1, 3), (2, 3)]);
        assert_eq!(
            states,
            [
                ("a".into(), 2, flat[..2].to_vec()),
                ("b".into(), 1, flat[2..3].to_vec()),
                ("c".into(), 1, flat[3..].to_vec()),
            ]
        );
        let (_, plain) = assemble_lift_group(inputs(), &plan, vec![], 0, finish).unwrap();
        assert!(plain.iter().all(|s| s.2.is_empty()));
        let calls = std::cell::Cell::new(0);
        let reject = |_, _, i, _, _| {
            calls.set(calls.get() + 1);
            (i != 1).then_some(((), ()))
        };
        assert_eq!(
            assemble_lift_group(inputs(), &plan[..2], flat.clone(), 1, reject),
            Err(LiftAssemblyError::Slot)
        );
        assert_eq!(calls.get(), 0);
        assert_eq!(
            assemble_lift_group(inputs(), &plan, flat[..2].to_vec(), 1, reject),
            Err(LiftAssemblyError::Masks)
        );
        assert_eq!(calls.get(), 1);
        assert_eq!(
            assemble_lift_group(inputs(), &plan, flat, 1, reject),
            Err(LiftAssemblyError::Slot)
        );
        assert_eq!(calls.get(), 3);
    }

    #[test]
    fn lift_batch_moves_codewords_and_masks_in_lockstep() {
        let mut flat = vec![vec![99]; 4];
        let batch = vec![(vec![1, 2], vec![3]), (vec![4, 5], vec![6])];
        let cw_ptr = batch[0].0.as_ptr();
        let tail_ptr = batch[1].1.as_ptr();
        let codewords = place_lift_batch(batch, &mut flat, 1);
        assert_eq!(codewords, [vec![1, 2], vec![4, 5]]);
        assert_eq!(flat, [vec![99], vec![3], vec![6], vec![99]]);
        assert_eq!(codewords[0].as_ptr(), cw_ptr);
        assert_eq!(flat[2].as_ptr(), tail_ptr);
        assert!(place_lift_batch(Vec::new(), &mut flat, 4).is_empty());
    }

    #[test]
    fn lift_group_masks_follow_global_rows_across_unequal_tables() {
        use crate::utils::hash::Shake256Hash;
        use rand::rngs::StdRng;

        // Use the default (nonstreaming) Hash methods as an independent
        // scheduling and leaf serialization check for the same hash suite.
        #[derive(Clone, Debug, Default)]
        struct ScalarShake(Shake256Hash);
        impl Hash for ScalarShake {
            type Output = <Shake256Hash as Hash>::Output;
            const SUITE_ID: &'static str = Shake256Hash::SUITE_ID;

            fn update_hash_value(&mut self, input: &[u8]) {
                self.0.update_hash_value(input);
            }

            fn output_reset(&mut self) -> Self::Output {
                self.0.output_reset()
            }
        }

        for masked in [false, true] {
            let params = LiftParameters::<F, E4>::new(14, 4, 4, 24).unwrap();
            let params = if masked {
                params.with_zk_tail(128).unwrap()
            } else {
                params
            };
            let width = 1usize << params.inner.num_vars;
            // Include the last full window and the first one-row remainder.
            for heights in [&[3][..], &[3, 1, 2], &[3, 13], &[1, 16], &[3, 16, 2]] {
                let mut rng = StdRng::seed_from_u64(7654);
                let mut reference_rng = rng.clone();
                let inputs: Vec<Vec<F>> = heights
                    .iter()
                    .enumerate()
                    .map(|(g, &h)| {
                        (0..h * width)
                            .map(|i| F::new((i + 13 * g) as u64))
                            .collect()
                    })
                    .collect();
                let (reference, _) = lift_commit_group_with_rng::<F, E4, ScalarShake, _>(
                    &params,
                    inputs.clone(),
                    Some(&mut rng.clone()),
                )
                .unwrap();
                let (commitments, states) = lift_commit_group_with_rng::<F, E4, Shake256Hash, _>(
                    &params,
                    inputs,
                    Some(&mut rng),
                )
                .unwrap();
                assert_eq!(commitments.len(), heights.len());
                assert_eq!(reference.len(), heights.len());
                for (actual, expected) in commitments.iter().zip(reference) {
                    assert_eq!(actual.root, expected.root);
                }
                assert_eq!(states.len(), heights.len());
                let expect_cache = cfg!(feature = "lift-codeword-cache") && heights.len() > 1;
                for (state, &height) in states.iter().zip(heights) {
                    assert_eq!(state.row_codewords.len(), if expect_cache { height } else { 0 });
                    assert_eq!(state.phys_rows, height);
                    assert_eq!(state.zk_tails.len(), if masked { height } else { 0 });
                    for tail in &state.zk_tails {
                        let mut seed = [0u8; 32];
                        reference_rng.fill_bytes(&mut seed);
                        let mut row_rng = StdRng::from_seed(seed);
                        let expected: Vec<F> = (0..128).map(|_| F::random(&mut row_rng)).collect();
                        assert_eq!(tail, &expected);
                    }
                }
                if expect_cache {
                    let mut states = states;
                    let indices = [0, 5, 17, 34, 41, 64, 78, 92, 98];
                    let block = 1 << params.inner.folding_factors[0];
                    let extract = |rows: &[LiftState<F, E4, Shake256Hash>]| {
                        let refs: Vec<_> = rows.iter().collect();
                        extract_multi_lift_columns(&params, &refs, &indices, block)
                    };
                    let cached = extract(&states);
                    for state in &mut states {
                        state.row_codewords.clear();
                    }
                    assert_eq!(cached, extract(&states));
                }
                assert_eq!(rng.next_u64(), reference_rng.next_u64());
            }
        }
    }

    #[test]
    fn unmasked_lift_commitments_leave_rng_untouched() {
        let params = LiftParameters::<F, E4>::new(12, 4, 4, 24).unwrap();
        let row = vec![F::zero(); 1usize << params.inner.num_vars];
        let mut rng = rand::rngs::StdRng::seed_from_u64(98);
        let mut reference = rng.clone();
        for count in [1, 2] {
            let (_, states) = lift_commit_group_with_rng::<F, E4, Sha512, _>(
                &params, vec![row.clone(); count], Some(&mut rng),
            )
            .unwrap();
            assert!(states.iter().all(|s| s.zk_tails.is_empty()));
            assert_eq!(rng.next_u64(), reference.next_u64());
        }
    }

    #[test]
    fn lift_tail_ranges_preserve_order_and_reject_incomplete_masks() {
        let mut map = Vec::new();
        let (first, n) = append_lift_rows(&mut map, 0, 1);
        let (second, m) = append_lift_rows(&mut map, 1, 2);
        assert_eq!(map, vec![(0, 0), (1, 0), (1, 1)]);
        let mut flat = vec![vec![1, 2], vec![3, 4], vec![5, 6]];
        let ptr = flat[1].as_ptr();
        let pair = take_lift_tails(&mut flat, second, m, 2).unwrap();
        assert_eq!(pair, vec![vec![3, 4], vec![5, 6]]);
        assert_eq!(pair[0].as_ptr(), ptr);
        assert_eq!(flat, vec![vec![1, 2], vec![], vec![]]);
        assert_eq!(take_lift_tails(&mut flat, 1, 1, 2), None);
        assert_eq!(take_lift_tails(&mut flat, first, n, 2), Some(vec![vec![1, 2]]));
        assert_eq!(take_lift_tails(&mut flat, 0, 1, 0), None);
        assert_eq!(take_lift_tails(&mut flat, usize::MAX, 1, 2), None);
        assert_eq!(take_lift_tails(&mut flat, 1, usize::MAX, 2), None);
        flat.clear();
        assert_eq!(take_lift_tails(&mut flat, 3, 2, 0), Some(vec![]));
        assert_eq!(take_lift_tails(&mut flat, 0, 1, 2), None);
    }

    fn check_lift_binding_bytes<H: Hash<Output = crate::utils::hash::Digest512>>() {
        use crate::utils::hash::Digest512;
        let ctx = Digest512(std::array::from_fn(|i| i as u8));
        let tree = Digest512(std::array::from_fn(|i| 255 - i as u8));
        for (i, n) in [(0u32, 1u32), (1, 1), (0, 2), (1, 2), (0x01020304, u32::MAX)] {
            let single = (i, n) == (0, 1);
            let tag = if single {
                b"HasteBoots LiftWHIR bound root v2".as_slice()
            } else {
                b"HasteBoots LiftWHIR group bound root v2".as_slice()
            };
            let mut bytes = (tag.len() as u64).to_le_bytes().to_vec();
            bytes.extend_from_slice(tag);
            bytes.extend_from_slice(&ctx.0);
            bytes.extend_from_slice(&tree.0);
            if !single {
                bytes.extend_from_slice(&i.to_le_bytes());
                bytes.extend_from_slice(&n.to_le_bytes());
            }
            let mut h = H::new();
            h.update_hash_value(&bytes);
            let expected = h.output_reset();
            assert_eq!(compute_lift_bound_root_for::<H>(&ctx, &tree, i, n), expected);
            if single {
                assert_eq!(compute_lift_bound_root::<H>(&ctx, &tree), expected);
            }
        }
    }

    #[test]
    fn lift_root_matches_fixed_width_descriptor() {
        check_lift_binding_bytes::<Sha512>();
        check_lift_binding_bytes::<crate::utils::hash::Shake256Hash>();
        check_lift_binding_bytes::<crate::utils::hash::Blake3Hash>();
    }

    #[test]
    fn lift_slot_checks_dimensions_and_group_before_binding() {
        use crate::utils::hash::Digest512;
        let context = Digest512([8; 64]);
        let root = Digest512([9; 64]);
        let tree = Arc::new(MerkleTree::<Sha512>::new());
        let max = u32::MAX as usize;
        for (shape, group) in [
            ((1, 2), (0, 0)),
            ((1, 2), (2, 2)),
            ((1, 2), (0, max.saturating_add(1))),
            ((0, 2), (0, 1)),
            ((2, 0), (0, 1)),
            ((2, 2), (0, 1)),
            ((usize::MAX, 2), (0, 1)),
        ] {
            if usize::BITS == 32 && group == (0, max) {
                continue;
            }
            assert!(finish_lift_slot::<F, E, Sha512, _, _>(
                ((), vec![F::one(); 2]), shape, group, Arc::clone(&tree), context,
                Vec::new(), |_, _| panic!("invalid slot reached root binding"),
            ).is_none());
        }
        let evals = vec![F::one(); 2];
        let ptr = evals.as_ptr();
        let tails = vec![vec![F::new(7)]];
        let (commitment, (owner, state)) = finish_lift_slot::<F, E, Sha512, _, _>(
            (17, evals), (1, 2), (max - 1, max), Arc::clone(&tree), context, tails.clone(),
            |index, count| {
                assert_eq!((index, count), (u32::MAX - 1, u32::MAX));
                root
            },
        ).unwrap();
        assert_eq!(owner, 17);
        assert_eq!(state.evals.as_ptr(), ptr);
        assert_eq!((state.group_index, state.group_size), (u32::MAX - 1, u32::MAX));
        assert_eq!(state.zk_tails, tails);
        assert_eq!(state.context, context);
        assert_eq!(commitment.root, root);
        assert_eq!(state.bound_root, root);
        assert!(Arc::ptr_eq(&state.tree, &tree));
    }

    #[test]
    fn row_comparisons_accept_lazy_goldilocks_words() {
        fn raw(x: u64) -> F {
            let (value, used) =
                bincode::serde::decode_from_slice(&x.to_le_bytes(), bincode::config::standard())
                    .unwrap();
            assert_eq!(used, 8);
            value
        }
        let p = algebra::modulus::GOLDILOCKS_P;
        let low = [raw(0), raw(1), raw(u64::MAX - p)];
        let high = [raw(p), raw(p + 1), raw(u64::MAX)];
        assert!(lift_zero_row(&[low[0], high[0]]));
        assert!(!lift_zero_row(&high));
        assert!(lift_equal_rows(&low, &high));
        assert!(!lift_equal_rows(&low, &high[..2]));
        assert!(!lift_equal_rows(&low, &[high[0], high[1], raw(p - 1)]));
        let layout = LiftRowLayout::new(1, vec![Some(0), None, Some(0)]).unwrap();
        let full = [high, [raw(p); 3], low].concat();
        let phys = layout.extract_physical_rows(&full, 3).unwrap();
        assert_eq!(layout.expand_row_evals(&phys, 3).unwrap(), full);
        let encode =
            |row: &[F]| bincode::serde::encode_to_vec(row, bincode::config::standard()).unwrap();
        assert_eq!(encode(&phys), encode(&high));
        assert_ne!(encode(&phys), encode(&low));
    }

    #[test]
    fn physical_row_round_trip_and_rejection() {
        let layout = LiftRowLayout::new(2, vec![Some(1), None, Some(0), Some(1)]).unwrap();
        for w in [0, 1, 4, 17, 1024] {
            let phys: Vec<_> = (1..=2 * w).map(F::from).collect();
            let zeros = vec![F::zero(); w];
            let expected = [&phys[w..], &zeros, &phys[..w], &phys[w..]].concat();
            let full = layout.expand_row_evals(&phys, w).unwrap();
            assert_eq!(full, expected);
            assert_eq!(layout.extract_physical_rows(&full, w).unwrap(), phys);
            if w != 0 {
                for i in [w, 2 * w - 1, 3 * w, 4 * w - 1] {
                    let mut bad = full.clone();
                    bad[i] += F::one();
                    assert!(layout.extract_physical_rows(&bad, w).is_err());
                }
                assert!(layout.expand_row_evals(&phys[1..], w).is_err());
                assert!(layout.extract_physical_rows(&full[1..], w).is_err());
            }
        }
        assert!(layout.expand_row_evals::<F>(&[], usize::MAX).is_err());
        assert!(layout.extract_physical_rows::<F>(&[], usize::MAX).is_err());
        let invalid = LiftRowLayout {
            phys_rows: 1,
            row_map: vec![Some(1)],
        };
        assert!(invalid.expand_row_evals(&[F::one()], 1).is_err());
        assert!(invalid.extract_physical_rows(&[F::one()], 1).is_err());
    }

    #[test]
    fn lift_slots_follow_first_seen_groups_and_slot_order() {
        // Singleton keys are table IDs, even when they share a joint tree's digest.
        let groups = resolve_lift_groups(
            &[7, 7, 5, 7, 7, 5],
            &[1, 0, 0, 0, 0, 1],
            &[2, 1, 2, 2, 1, 2],
        )
        .unwrap();
        assert_eq!(
            groups,
            [(7, vec![3, 0]), (7, vec![1]), (5, vec![2, 5]), (7, vec![4])]
        );
        for (roots, slots, sizes) in [
            ([1, 2], [0, 0], [2, 2]),
            ([1, 1], [0, 0], [2, 1]),
            ([1, 2], [0, 0], [1, 3]),
        ] {
            let err = resolve_lift_groups(&roots, &slots, &sizes).unwrap_err();
            assert_eq!(err.0, "LiftWHIR group slots exceed table count");
        }
    }

    #[test]
    fn lift_column_and_descriptor_match_lean_bytes() {
        use crate::utils::hash::{Digest512, Shake256Hash};
        let digest = |bytes: &[u8]| {
            let mut h = Shake256Hash::default();
            h.update_hash_value(bytes);
            h.output_reset()
        };
        let ctx = Digest512(std::array::from_fn(|i| i as u8));
        let tree = Digest512(std::array::from_fn(|i| 255 - i as u8));
        for (slot, count, tag) in [
            (0u32, 1u32, b"HasteBoots LiftWHIR bound root v2".as_slice()),
            (1, 3, b"HasteBoots LiftWHIR group bound root v2".as_slice()),
        ] {
            let mut bytes = (tag.len() as u64).to_le_bytes().to_vec();
            bytes.extend_from_slice(tag);
            bytes.extend_from_slice(&ctx.0);
            bytes.extend_from_slice(&tree.0);
            if count > 1 {
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes.extend_from_slice(&count.to_le_bytes());
            }
            assert_eq!(
                compute_lift_bound_root_for::<Shake256Hash>(&ctx, &tree, slot, count),
                digest(&bytes)
            );
        }

        // WhirTableBytes.encoded, with unequal heights and permuted slots.
        // Exercise both stack and heap serialization in hash_value_fixed.
        let groups = resolve_lift_groups(&[tree; 3], &[2, 0, 1], &[3; 3]).unwrap();
        for rows in [[2usize, 1, 3], [75, 2, 60]] {
            let index = 0x12345usize;
            let mut bytes = b"LWH1".to_vec();
            bytes.extend_from_slice(&ctx.0);
            bytes.extend_from_slice(&(index as u64).to_le_bytes());
            bytes.extend_from_slice(&(2 * rows.iter().sum::<usize>() as u64).to_le_bytes());
            let mut tables = [Vec::new(), Vec::new(), Vec::new()];
            for t in [1, 2, 0] {
                for i in 0..rows[t] {
                    for lane in 0..2u64 {
                        let raw = ((t as u64) << 48) | ((i as u64) << 8) | lane;
                        bytes.extend_from_slice(&raw.to_le_bytes());
                        let (value, used) = bincode::serde::decode_from_slice::<F, _>(
                            &raw.to_le_bytes(),
                            bincode::config::standard().with_fixed_int_encoding(),
                        )
                        .unwrap();
                        assert_eq!(used, 8);
                        tables[t].push(value);
                    }
                }
            }
            let flat: Vec<_> = groups[0]
                .1
                .iter()
                .flat_map(|&t| tables[t].iter().copied())
                .collect();
            assert_eq!(
                hash_lift_column_leaf::<F, Shake256Hash>(&ctx, index, &flat),
                digest(&bytes)
            );
        }
    }

    #[test]
    fn lift_slots_match_partition_spec() {
        // Independently partition by key, sort members by slot and check completeness.
        for n in 0..=4usize {
            for mut code in 0..20usize.pow(n as u32) {
                let mut roots = Vec::new();
                let mut slots = Vec::new();
                let mut sizes = Vec::new();
                for _ in 0..n {
                    roots.push(code % 2);
                    let mut slot = (code / 2 % 10) as u32;
                    let mut size = 1;
                    while slot >= size {
                        slot -= size;
                        size += 1;
                    }
                    slots.push(slot);
                    sizes.push(size);
                    code /= 20;
                }
                let mut expected = Vec::new();
                let mut valid = true;
                for i in 0..n {
                    let mut members: Vec<_> = (0..n)
                        .filter(|&j| {
                            i == j || (sizes[i] > 1 && sizes[j] > 1 && roots[i] == roots[j])
                        })
                        .collect();
                    if members[0] != i {
                        continue;
                    }
                    members.sort_by_key(|&j| slots[j]);
                    valid &= members.iter().enumerate().all(|(s, &j)| {
                        sizes[j] as usize == members.len() && slots[j] as usize == s
                    });
                    expected.push((roots[i], members));
                }
                assert_eq!(
                    resolve_lift_groups(&roots, &slots, &sizes).ok(),
                    valid.then_some(expected),
                    "roots={roots:?}, slots={slots:?}, sizes={sizes:?}"
                );
            }
        }
        assert!(resolve_lift_groups(&[0], &[0], &[0]).is_err());
        assert!(resolve_lift_groups(&[0], &[1], &[1]).is_err());
        assert!(resolve_lift_groups(&[0], &[], &[1]).is_err());
    }

    #[test]
    fn pq128_leaf_encodings_match_raw_word_layouts() {
        use crate::utils::hash::{Digest512, Shake256Hash};
        use algebra::GoldilocksExtension6 as E6;

        fn digest(bytes: &[u8]) -> Digest512 {
            let mut hash = Shake256Hash::new();
            hash.update_hash_value(bytes);
            hash.output_reset()
        }

        // Include noncanonical residues. The Merkle preimage contains the
        // original u64 bytes, even when field comparison identifies two words.
        let raw = |i: usize| match i % 8 {
            0 => F::MODULUS_VALUE,
            1 => F::MODULUS_VALUE + 3,
            2 => u64::MAX,
            3 => 3,
            _ => 0x0102_0304_0506_0708 + i as u64,
        };
        let context = Digest512([0x5a; 64]);
        for width in [4usize, 8, 16] {
            let word: Vec<_> = (0..8 * width)
                .map(|i| E6::from_base_fn(|j| F::new(raw(6 * i + j))))
                .collect();
            let hashes = hash_ext_blocks_8x::<E6, Shake256Hash>(&context, 2, &word, width);
            assert_eq!(hashes.len(), 8);
            for (i, block) in word.chunks_exact(width).enumerate() {
                let mut bytes = b"WHE1".to_vec();
                bytes.extend_from_slice(&context.0);
                bytes.extend_from_slice(&2u32.to_le_bytes());
                bytes.extend_from_slice(&(i as u64).to_le_bytes());
                bytes.extend_from_slice(&(width as u64).to_le_bytes());
                for j in 0..width {
                    bytes.extend_from_slice(&6u64.to_le_bytes());
                    for c in 0..6 {
                        bytes.extend_from_slice(&raw(6 * (i * width + j) + c).to_le_bytes());
                    }
                }
                assert_eq!(bytes.len(), 88 + 56 * width);
                let expected = digest(&bytes);
                assert_eq!(hashes[i], expected);
                assert_eq!(hash_ext_block::<E6, Shake256Hash>(&context, 2, i, block), expected);
            }
        }
        for count in [1usize, 2, 13] {
            let rows: Vec<Vec<F>> = (0..count)
                .map(|r| (0..8).map(|i| F::new(raw(count * i + r))).collect())
                .collect();
            let hashes = hash_plain_group_leaves_8x::<F, Shake256Hash>(&context, &rows, 1, 8);
            assert_eq!(hashes.len(), 8);
            for (i, hash) in hashes.iter().enumerate() {
                let flat: Vec<_> = rows.iter().map(|row| row[i]).collect();
                let mut tail = (i as u64).to_le_bytes().to_vec();
                tail.extend_from_slice(&(count as u64).to_le_bytes());
                for r in 0..count {
                    tail.extend_from_slice(&raw(count * i + r).to_le_bytes());
                }
                let mut lift = b"LWH1".to_vec();
                lift.extend_from_slice(&context.0);
                lift.extend_from_slice(&tail);
                assert_eq!(lift.len(), 84 + 8 * count);
                assert_eq!(hash_lift_column_leaf::<F, Shake256Hash>(&context, i, &flat), digest(&lift));

                let mut plain = if count == 1 { b"WHB1" } else { b"WHG1" }.to_vec();
                plain.extend_from_slice(&context.0);
                if count == 1 {
                    plain.extend_from_slice(&0u32.to_le_bytes());
                }
                plain.extend_from_slice(&tail);
                assert_eq!(*hash, digest(&plain));
            }
        }
    }

    #[test]
    fn table_workers_bind_slot_order_raw_words_and_paths() {
        use crate::utils::hash::{Digest512, Shake256Hash};

        let ctx = Digest512([0x39; 64]);
        let ids = [0, 2, 3, 6];
        for lifted in [false, true] {
            for width in [1, 2, 16, 128] {
                let heights = if lifted { [3, 1, 4, 2] } else { [1; 4] };
                let data = [0usize, 1, 2, 3].map(|t| {
                    let h = heights[t];
                    (0..8)
                        .map(|i| {
                            (0..h * width)
                                .map(|j| F::new(match (i + j + h + t) % 6 {
                                    0 => F::MODULUS_VALUE,
                                    1 => u64::MAX,
                                    2 => F::MODULUS_VALUE + 1,
                                    _ => (t * 100000 + h * 10000 + i * 1000 + j) as u64,
                                }))
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                });
                let columns = data.each_ref().map(|blocks| {
                    ids.iter().map(|&i| blocks[i].clone()).collect::<Vec<_>>()
                });
                let mut groups = Vec::new();
                let mut paths = Vec::new();
                for members in [vec![2usize, 0, 3], vec![1]] {
                    let leaves: Vec<_> = (0..8)
                        .map(|i| {
                            let blocks: Vec<_> =
                                members.iter().map(|&t| data[t][i].as_slice()).collect();
                            if lifted {
                                hash_lift_column_leaf::<F, Shake256Hash>(&ctx, i, &blocks.concat())
                            } else {
                                hash_plain_group_leaf::<F, Shake256Hash>(&ctx, i, &blocks)
                            }
                        })
                        .collect();
                    let mut tree = MerkleTree::<Shake256Hash>::new();
                    tree.generate(&leaves);
                    groups.push((tree.root, members));
                    paths.push(tree.query_multi(&ids));
                }
                let check = |groups: &[_], cols: &[_], paths: &[_], ids: &[_]| {
                    let tables = RoundTables {
                        extension_context: &ctx,
                        context: &ctx,
                        groups,
                        columns: cols,
                        paths,
                        heights: if lifted { &heights } else { &[] },
                        lifted,
                    };
                    verify_table_paths::<F, Shake256Hash>(&tables, ids, 3, width)
                };
                check(&groups, &columns, &paths, &ids).unwrap();
                assert!(check(&groups, &columns, &paths, &[0, 1, 3, 6]).is_err());
                for t in 0..4 {
                    let mut wrong = columns.clone();
                    let x = &mut wrong[t][0][0];
                    *x = if *x == F::zero() { F::one() } else { F::zero() };
                    assert!(check(&groups, &wrong, &paths, &ids).is_err());
                    wrong[t][0].pop();
                    assert!(check(&groups, &wrong, &paths, &ids).is_err());
                    wrong[t].pop();
                    assert!(check(&groups, &wrong, &paths, &ids).is_err());
                }
                let mut reordered = groups.clone();
                reordered[0].1.swap(0, 1);
                assert!(check(&reordered, &columns, &paths, &ids).is_err());
                paths.swap(0, 1);
                assert!(check(&groups, &columns, &paths, &ids).is_err());
            }
        }
    }

    #[test]
    fn coset_indices_match_one_little_endian_byte_request() {
        type Ext = algebra::GoldilocksExtension6;
        let profile = [37u8; 64];
        let mut actual = Transcript::<Ext>::new_classical_extension::<F>(&profile);
        let mut reference = Transcript::<Ext>::new_classical_extension::<F>(&profile);
        for bits in [0, 1, 7, 8, 12, 17, 24, 31, usize::BITS - 1] {
            let blocks = 1usize << bits;
            for n in [0, 1, 2, 34, 128, 255, 256, 257, 576] {
                let mut bytes = vec![0u8; n * 8];
                reference.get_challenge_bytes(b"WHIR coset queries v1", &mut bytes);
                let expected = bytes
                    .chunks_exact(8)
                    .map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap()) as usize % blocks)
                    .collect::<Vec<_>>();
                assert_eq!(sample_indices(&mut actual, blocks, n), expected);
            }
        }
        assert_eq!(
            actual.get_challenge(b"after"),
            reference.get_challenge(b"after")
        );
    }

    #[test]
    fn extension_opening_binds_round_blocks_and_path() {
        use crate::utils::hash::{Digest512, Shake256Hash};
        use algebra::GoldilocksExtension6 as Six;

        let ctx = Digest512([42; 64]);
        let blocks: Vec<Vec<_>> = (0..8)
            .map(|i| (0..4).map(|j| Six::from_base(F::new(4 * i + j))).collect())
            .collect();
        let mut tree = MerkleTree::<Shake256Hash>::new();
        tree.generate(
            &blocks
                .iter()
                .enumerate()
                .map(|(i, block)| hash_ext_block::<Six, Shake256Hash>(&ctx, 2, i, block))
                .collect::<Vec<_>>(),
        );
        let (indices, ranks) = ranked_queries(&[7, 5, 1, 5, 7, 7, 3]);
        assert_eq!(ranks, [3, 2, 0, 2, 3, 3, 1]);
        let submitted = LiftExtMultiOpening {
            blocks: indices.iter().map(|&i| blocks[i].clone()).collect(),
            multiproof: tree.query_multi(&indices),
        };
        let check = |round, opening| {
            verify_ext_opening::<Six, Shake256Hash>(
                &ctx, round, &tree.root, 3, 4, &indices, &opening,
                (Error("missing"), Error("count"), Error("size"), Error("path")),
            )
            .map(|op| assert!(std::ptr::eq(op, opening.as_ref().unwrap())))
            .map_err(|err| err.0)
        };
        assert_eq!(check(2, Some(submitted.clone())), Ok(()));
        assert_eq!(check(2, None), Err("missing"));
        assert_eq!(check(1, Some(submitted.clone())), Err("path"));
        let mut short = submitted.clone();
        short.blocks.pop();
        assert_eq!(check(2, Some(short)), Err("count"));
        for i in 0..indices.len() {
            let mut bad = submitted.clone();
            bad.blocks[i].pop();
            assert_eq!(check(2, Some(bad)), Err("size"));
            let mut bad = submitted.clone();
            bad.blocks.swap(i, (i + 1) % indices.len());
            assert_eq!(check(2, Some(bad)), Err("path"));
        }
        let mut bad = submitted;
        bad.multiproof.aux_hashes.pop();
        assert_eq!(check(2, Some(bad)), Err("path"));
    }

    #[test]
    fn ranked_queries_preserve_all_draws() {
        let check = |q: &[usize]| {
            let mut expected = q.to_vec();
            expected.sort_unstable();
            expected.dedup();
            let (unique, ranks) = ranked_queries(q);
            assert_eq!(unique, expected);
            assert_eq!(ranks.len(), q.len());
            for (&draw, rank) in q.iter().zip(ranks) {
                assert_eq!(rank, expected.binary_search(&draw).unwrap());
                assert_eq!(unique[rank], draw);
            }
        };
        for n in 0..=7 {
            for word in 0..(1usize << (2 * n)) {
                let q: Vec<_> = (0..n).map(|i| (word >> (2 * i)) & 3).collect();
                check(&q);
            }
        }
        for count in [34, 47, 78, 106, 135, 168, 254, 255, 256, 257, 513, 576] {
            check(&vec![0; count]);
            check(&(0..count).rev().collect::<Vec<_>>());
            check(&(0..count).map(|i| i * 137 % 43).collect::<Vec<_>>());
            check(&vec![(1 << 24) - 1; count]);
        }
        assert!(small_draws(&[(1 << 24) - 1; 256]));
        assert!(!small_draws(&[0; 257]));
        assert!(!small_draws(&[0, 1 << 24]));
        let mut last = vec![0; 256];
        last[255] = (1 << 24) - 1;
        check(&last);
        last[255] += 1;
        check(&last);
        check(&[usize::MAX, 1 << 24, 0, usize::MAX, (1 << 24) - 1]);
    }

    #[test]
    fn blinded_combination_reconstructs_offset_sumcheck_and_mask_blocks() {
        use rand::{SeedableRng, rngs::StdRng};

        for bits in [7, 11, 12] {
            let params = Parameters::<F, E4>::new_zk(bits, 4, 16, 0).unwrap();
            let n = 1 << params.num_vars;
            let mut src = StdRng::seed_from_u64(101);
            let rows: Vec<Vec<F>> = (0..3)
                .map(|_| (0..n).map(|_| F::random(&mut src)).collect())
                .collect();
            let weights: Vec<_> = (0..n).map(|_| E4::random(&mut src)).collect();
            let claims: Vec<_> = rows.iter().map(|x| E4::dot_base(&weights, x)).collect();
            let pads: Vec<_> = rows.iter().map(|_| E4::random(&mut src)).collect();
            let masked: Vec<_> = claims.iter().zip(&pads).map(|(&c, &p)| c + p).collect();
            let pad = E4::random(&mut src);
            let (_, states) = commit_group::<F, E4, Sha512>(&params, rows).unwrap();
            let refs: Vec<_> = states.iter().collect();
            let mut rng = StdRng::seed_from_u64(209);
            let mut transcript = Transcript::<E4>::new_direct_extension::<F>();
            let (proof, eta, offset) = prove_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
                &params, &mut transcript, &refs, weights.clone(), &claims, &masked,
                &pads, pad, &mut rng,
            )
            .unwrap();
            let mask = proof.zk_mask.as_ref().unwrap();
            let mut seed_rng = StdRng::seed_from_u64(209);
            let mut combined = vec![E4::zero(); n];
            let mut wire_sum = E4::zero();
            let mut power = E4::one();
            for (row, &wire) in states.iter().zip(&masked) {
                for (z, &x) in combined.iter_mut().zip(&row.evals) {
                    *z += power * x;
                }
                wire_sum += power * wire;
                power *= eta;
            }
            wire_sum += power * mask.mask_claim;
            for (i, seed) in mask_row_seeds(&mut seed_rng, E4::D).into_iter().enumerate() {
                let mut local = StdRng::from_seed(seed);
                for z in &mut combined {
                    *z += power * E4::monomial(i) * F::random(&mut local);
                }
            }
            let sigma = combined.iter().zip(&weights).fold(E4::zero(), |s, (&f, &w)| s + f * w);
            assert_eq!(wire_sum - sigma, offset);
            let first = &proof.initial_sumcheck[0];
            assert_eq!(first.boolean_sum(), sigma);
            for a in [E4::zero(), E4::one(), eta] {
                let mut expected = E4::zero();
                for (f, w) in combined.chunks_exact(2).zip(weights.chunks_exact(2)) {
                    expected += (f[0] + a * (f[1] - f[0])) * (w[0] + a * (w[1] - w[0]));
                }
                assert_eq!(first.eval(a), expected);
            }
            let inv = E4::one() / power;
            for z in &mut combined {
                *z *= inv;
            }
            evals_to_monomial_coeffs(&mut combined);
            let code = fft_bit_reversed_ext::<F, E4>(&combined, params.domain_len(0), params.domain_root);
            let width = 1 << params.folding_factors[0];
            assert!(!mask.mask_blocks.is_empty());
            for (i, block) in mask.mask_blocks.iter().enumerate() {
                let addr = states[0].codeword.chunks_exact(width)
                    .position(|b| b == proof.base_blocks[0][i]).unwrap();
                for j in 0..width {
                    let mut value = code[addr * width + j];
                    let mut factor = inv;
                    for row in &proof.base_blocks {
                        value -= factor * row[i][j];
                        factor *= eta;
                    }
                    for (d, &x) in value.as_base_slice().iter().enumerate() {
                        assert_eq!(block[d * width + j], x);
                    }
                }
            }
        }
    }

    #[test]
    fn masked_leaf_frames_match_scalar_and_batched_hashes() {
        let context = Parameters::<F, E4>::new(10, 4, 16).unwrap().context::<Sha512>();
        for width in [1, 2, 4] {
            for count in [7, 16] {
                let mut frames = std::collections::HashSet::new();
                let mut rows = Vec::new();
                for arity in 1..=5 {
                    // Repeat each block so the address is the only difference within a tree.
                    rows.push((0..width * count)
                        .map(|j| F::from(arity * width + j % width))
                        .collect::<Vec<_>>());
                    let hashes = hash_plain_group_leaves_8x::<F, Sha512>(&context, &rows, width, count);
                    assert_eq!(hashes.len(), count);
                    for (i, digest) in hashes.iter().enumerate() {
                        let mut bytes = if arity == 1 { b"WHB1" } else { b"WHG1" }.to_vec();
                        bytes.extend_from_slice(context.as_ref());
                        if arity == 1 {
                            bytes.extend_from_slice(&0u32.to_le_bytes());
                        }
                        bytes.extend_from_slice(&(i as u64).to_le_bytes());
                        bytes.extend_from_slice(&((arity * width) as u64).to_le_bytes());
                        let blocks: Vec<_> = rows.iter()
                            .map(|row| &row[i * width..(i + 1) * width])
                            .collect();
                        for x in blocks.iter().flat_map(|block| block.iter()) {
                            bytes.extend_from_slice(&x.value().to_le_bytes());
                        }
                        let mut h = Sha512::new();
                        h.update_hash_value(&bytes);
                        assert!(frames.insert(bytes));
                        assert_eq!(*digest, h.output_reset());
                        assert_eq!(*digest, hash_plain_group_leaf::<F, Sha512>(&context, i, &blocks));
                    }
                }
            }
        }
    }

    #[test]
    fn blinded_classical_eta_binds_raw_mask_claim() {
        use helper::classical_transcript::ClassicalTranscript;
        use rand::{SeedableRng, rngs::StdRng};

        let profile = [37u8; 64];
        let params = Parameters::<F, E4>::new_zk(9, 4, 16, 0).unwrap();
        let n = 1 << params.num_vars;
        let mut rng = StdRng::seed_from_u64(312);
        let rows = (0..3)
            .map(|_| (0..n).map(|_| F::random(&mut rng)).collect())
            .collect();
        let (_, states) = commit_group::<F, E4, Sha512>(&params, rows).unwrap();
        let refs: Vec<_> = states.iter().collect();
        let weights = vec![E4::one(); n];
        let claims: Vec<_> = refs
            .iter()
            .map(|s| E4::dot_base(&weights, &s.evals))
            .collect();
        let pads: Vec<_> = refs.iter().map(|_| E4::random(&mut rng)).collect();
        let masked: Vec<_> = claims.iter().zip(&pads).map(|(&c, &p)| c + p).collect();
        let mut prover = Transcript::<E4>::new_classical_extension::<F>(&profile);
        let (proof, eta, offset) = prove_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
            &params,
            &mut prover,
            &refs,
            weights,
            &claims,
            &masked,
            &pads,
            E4::random(&mut rng),
            &mut rng,
        )
        .unwrap();
        let comms: Vec<_> = refs.iter().map(|s| s.commitment()).collect();
        let mut verifier = Transcript::<E4>::new_classical_extension::<F>(&profile);
        let checked = verify_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
            &params,
            &mut verifier,
            &comms,
            &masked,
            offset,
            &proof,
            |_| Ok(vec![E4::one(); 1 << params.final_vars]),
        )
        .unwrap();
        assert_eq!(eta, checked);

        // Replay the scalar request independently of the typed transcript adapter.
        let mut native =
            ClassicalTranscript::new(b"HasteBoots typed classical extension v1", &profile);
        native
            .challenge_extension::<F, E4>(b"typed extension identity", 0)
            .unwrap();
        let roots: Vec<_> = states.iter().map(|st| st.bound_root).collect();
        native
            .append_message(
                b"WHIR shared multi-root instance v2",
                &(
                    params.context::<Sha512>(),
                    &roots,
                    &proof.tree_roots,
                    &proof.group_indices,
                    &proof.group_sizes,
                    &masked,
                ),
            )
            .unwrap();
        let mask = proof.zk_mask.as_ref().unwrap();
        let mut payload = Vec::new();
        payload.extend_from_slice(mask.mask_tree_root.as_ref());
        payload.push(4); // bincode length followed by the four raw little-endian limbs
        payload.extend_from_slice(F::FIXED_LE_BYTES.unwrap()(mask.mask_claim.as_base_slice()));
        assert_eq!(payload.len(), 97);
        assert_eq!(
            payload,
            bincode::serde::encode_to_vec(
                &(mask.mask_tree_root, mask.mask_claim),
                bincode::config::standard(),
            )
            .unwrap(),
        );
        native.append_bytes(b"WHIR shared ZK mask v1", &payload);
        native.append_bytes(b"typed request kind", b"scalar");
        let replay = native.challenge_extension::<F, E4>(b"WHIR shared multi-root eta v1", 1);
        assert_eq!(replay.unwrap()[0], eta);
    }

    #[test]
    fn blinded_resolver_checks_repeated_roots_before_mask_sampling() {
        use rand::{SeedableRng, rngs::StdRng};

        let params = Parameters::<F, E4>::new_zk(9, 4, 16, 0).unwrap();
        let n = 1 << params.num_vars;
        let mut src = StdRng::seed_from_u64(310);
        for size in [1, 2, 4] {
            // Commit the same rows twice to force equal roots with real Merkle trees.
            let rows: Vec<Vec<F>> = (0..size)
                .map(|_| (0..n).map(|_| F::random(&mut src)).collect())
                .collect();
            let (_, left) = commit_group::<F, E4, Sha512>(&params, rows.clone()).unwrap();
            let (_, right) = commit_group::<F, E4, Sha512>(&params, rows).unwrap();
            assert_eq!(left[0].tree.root, right[0].tree.root);
            let refs: Vec<_> = left.iter().chain(right.iter().rev()).collect();
            let weights = vec![E4::one(); n];
            let claims: Vec<_> = refs.iter().map(|s| E4::dot_base(&weights, &s.evals)).collect();
            let pads: Vec<_> = refs.iter().map(|_| E4::random(&mut src)).collect();
            let masked: Vec<_> = claims.iter().zip(&pads).map(|(&c, &p)| c + p).collect();
            let mut rng = StdRng::seed_from_u64(311);
            let mut untouched = rng.clone();
            let mut prover = Transcript::<E4>::new_direct_extension::<F>();
            let result = prove_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
                &params, &mut prover, &refs, weights, &claims, &masked, &pads, E4::one(), &mut rng,
            );
            if size > 1 {
                assert_eq!(result.unwrap_err().0, "inconsistent or duplicate LiftWHIR group slot");
                assert_eq!(rng.next_u64(), untouched.next_u64());
                continue;
            }
            let (proof, eta, offset) = result.unwrap();
            assert_eq!(proof.base_multiproofs.len(), 2);
            let comms: Vec<_> = refs.iter().map(|s| s.commitment()).collect();
            let mut verifier = Transcript::<E4>::new_direct_extension::<F>();
            let checked = verify_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
                &params, &mut verifier, &comms, &masked, offset, &proof,
                |_| Ok(vec![E4::one(); 1 << params.final_vars]),
            )
            .unwrap();
            assert_eq!(eta, checked);
        }
    }

    #[test]
    fn blinded_mixed_groups_preserve_global_rows_and_local_slots() {
        use rand::{SeedableRng, rngs::StdRng};

        let params = Parameters::<F, E4>::new_zk(9, 4, 16, 0).unwrap();
        let n = 1 << params.num_vars;
        let mut src = StdRng::seed_from_u64(308);
        let mut states = Vec::new();
        for arity in [1, 2, 2, 4] {
            let rows = (0..arity)
                .map(|_| (0..n).map(|_| F::random(&mut src)).collect())
                .collect();
            let (_, group) = commit_group::<F, E4, Sha512>(&params, rows).unwrap();
            states.extend(group);
        }
        // Challenge powers follow this order. Leaf serialization follows local slot order.
        let refs: Vec<_> = [8, 2, 3, 0, 5, 4, 7, 1, 6].iter().map(|&i| &states[i]).collect();
        let comms: Vec<_> = refs.iter().map(|s| s.commitment()).collect();
        let weights = vec![E4::one(); n];
        let claims: Vec<_> = refs.iter().map(|s| E4::dot_base(&weights, &s.evals)).collect();
        let pads: Vec<_> = refs.iter().map(|_| E4::random(&mut src)).collect();
        let masked: Vec<_> = claims.iter().zip(&pads).map(|(&c, &p)| c + p).collect();
        let pad = E4::random(&mut src);
        let mut rng = StdRng::seed_from_u64(309);
        let mut prover = Transcript::<E4>::new_direct_extension::<F>();
        let (proof, eta, offset) = prove_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
            &params, &mut prover, &refs, weights, &claims, &masked, &pads, pad, &mut rng,
        )
        .unwrap();
        assert_eq!(proof.group_sizes, [4, 2, 2, 1, 4, 2, 4, 2, 4]);
        assert_eq!(proof.group_indices, [3, 1, 0, 0, 0, 1, 2, 0, 1]);
        let groups = resolve_lift_groups(&proof.tree_roots, &proof.group_indices, &proof.group_sizes)
            .unwrap();
        assert_eq!(groups, vec![
            (states[5].tree.root, vec![4, 8, 6, 0]),
            (states[1].tree.root, vec![7, 1]),
            (states[3].tree.root, vec![2, 5]),
            (states[0].tree.root, vec![3]),
        ]);
        assert_eq!(proof.base_multiproofs.len(), 4);
        assert_eq!(proof.base_blocks.len(), refs.len());
        assert_eq!(offset, pads.iter().rev().fold(pad, |sum, &p| sum * eta + p));
        let width = 1 << params.folding_factors[0];
        let mask = proof.zk_mask.as_ref().unwrap();
        assert!(!mask.mask_blocks.is_empty());
        for (j, block) in proof.base_blocks[0].iter().enumerate() {
            let addr = refs[0].codeword.chunks_exact(width).position(|x| x == block).unwrap();
            for (s, openings) in refs.iter().zip(&proof.base_blocks) {
                assert_eq!(openings.len(), mask.mask_blocks.len());
                assert_eq!(openings[j], s.codeword[addr * width..(addr + 1) * width]);
            }
        }
        let mut verifier = Transcript::<E4>::new_direct_extension::<F>();
        let checked = verify_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
            &params, &mut verifier, &comms, &masked, offset, &proof,
            |_| Ok(vec![E4::one(); 1 << params.final_vars]),
        )
        .unwrap();
        assert_eq!(checked, eta);
    }

    #[test]
    fn blinded_mask_and_group_share_exactly_one_leaf() {
        use rand::{SeedableRng, rngs::StdRng};

        let params = Parameters::<F, E4>::new_zk(10, 4, 16, 0).unwrap();
        let n = 1 << params.num_vars;
        let width = 1 << params.folding_factors[0];
        let mut rng = StdRng::seed_from_u64(307);
        // Correlate the witness with these mask draws only to force a collision.
        let mut rows: Vec<Vec<F>> = mask_row_seeds(&mut rng.clone(), E4::D)
            .into_iter()
            .map(|seed| {
                let mut local = StdRng::from_seed(seed);
                (0..n).map(|_| F::random(&mut local)).collect()
            })
            .collect();
        let (_, mask_states) = commit_group::<F, E4, Sha512>(&params, rows.clone()).unwrap();
        // Add X^width - 1 to the first RS polynomial. Its roots are exactly
        // the first coset in the bit-reversed codeword.
        for (i, x) in rows[0].iter_mut().enumerate() {
            if i & width == 0 {
                *x -= F::one();
            }
        }
        let weights = vec![E4::one(); n];
        let claims: Vec<_> = rows.iter().map(|x| E4::dot_base(&weights, x)).collect();
        let pads: Vec<_> = (0..E4::D).map(E4::monomial).collect();
        let masked: Vec<_> = claims.iter().zip(&pads).map(|(&c, &p)| c + p).collect();
        let (comms, states) = commit_group::<F, E4, Sha512>(&params, rows).unwrap();
        let leaves = states[0].codeword.len() / width;
        for i in 0..leaves {
            let same = states.iter().zip(&mask_states).all(|(a, b)| {
                a.codeword[i * width..(i + 1) * width] == b.codeword[i * width..(i + 1) * width]
            });
            assert_eq!(same, i == 0);
            assert_eq!(states[0].tree.tree[i] == mask_states[0].tree.tree[i], same);
        }
        let refs: Vec<_> = states.iter().collect();
        let mut prover = Transcript::<E4>::new_direct_extension::<F>();
        let (proof, eta, offset) = prove_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
            &params, &mut prover, &refs, weights, &claims, &masked, &pads, E4::one(), &mut rng,
        )
        .unwrap();
        let root = proof.zk_mask.as_ref().unwrap().mask_tree_root;
        assert_eq!(root, mask_states[0].tree.root);
        assert_ne!(root, states[0].tree.root);
        let mut verifier = Transcript::<E4>::new_direct_extension::<F>();
        let checked = verify_shared_multi_root_zk_blinded::<F, E4, Sha512, _>(
            &params, &mut verifier, &comms, &masked, offset, &proof,
            |_| Ok(vec![E4::one(); 1 << params.final_vars]),
        )
        .unwrap();
        assert_eq!(checked, eta);
    }

    #[test]
    fn shared_mask_and_group_use_the_same_leaf_table() {
        use rand::{SeedableRng, rngs::StdRng};

        // Deliberately match every mask input in this test. A separate oracle
        // for mask leaves would miss these shared entries.
        let params = Parameters::<F, E4>::new(10, 4, 16).unwrap();
        let n = 1 << params.num_vars;
        let mut rng = StdRng::seed_from_u64(306);
        let mut reference = rng.clone();
        let rows: Vec<Vec<F>> = (0..E4::D)
            .map(|_| {
                let mut seed = [0u8; 32];
                reference.fill_bytes(&mut seed);
                let mut local = StdRng::from_seed(seed);
                (0..n).map(|_| F::random(&mut local)).collect()
            })
            .collect();
        let weights = vec![E4::one(); n];
        let claims: Vec<_> = rows.iter().map(|row| E4::dot_base(&weights, row)).collect();
        let (comms, states) = commit_group::<F, E4, Sha512>(&params, rows).unwrap();
        let refs: Vec<_> = states.iter().collect();
        let mut prover = Transcript::<E4>::new_direct_extension::<F>();
        let proof = prove_shared_multi_root_zk::<F, E4, Sha512, _>(
            &params, &mut prover, &refs, weights, &claims, &mut rng,
        )
        .unwrap();
        assert_eq!(rng.next_u64(), reference.next_u64());
        let mask = proof.zk_mask.as_ref().unwrap();
        assert_eq!(mask.mask_tree_root, states[0].tree.root);
        let claim = claims.iter().enumerate().fold(E4::zero(), |sum, (d, c)| {
            sum + E4::monomial(d) * *c
        });
        assert_eq!(mask.mask_claim, claim);
        assert!(!mask.mask_blocks.is_empty());
        assert_eq!(mask.mask_blocks.len(), proof.base_blocks[0].len());
        for (i, block) in mask.mask_blocks.iter().enumerate() {
            let flat: Vec<_> = proof.base_blocks.iter().flat_map(|r| &r[i]).copied().collect();
            assert_eq!(block, &flat);
        }
        let mut verifier = Transcript::<E4>::new_direct_extension::<F>();
        verify_shared_multi_root_zk::<F, E4, Sha512, _>(
            &params, &mut verifier, &comms, &claims, &proof,
            |_| Ok(vec![E4::one(); 1 << params.final_vars]),
        )
        .unwrap();
    }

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
    fn checked_domain_root_matches_both_order_checks() {
        fn check<T: NTTField>() {
            let square = |x: T| x * x;
            let minus_one = |x: T| x == -T::one();
            assert_eq!(whir_checked_root(T::one(), 0, &square, &minus_one), None);
            for bits in 1u32..=12 {
                let root_bits = bits.max(5);
                let candidate = T::get_ntt_root(root_bits).unwrap();
                for raw in [candidate, candidate * candidate, T::zero(), T::one(), -T::one()] {
                    let mut root = raw;
                    for _ in bits..=root_bits {
                        root *= root;
                    }
                    let expected = (pow_u64(root, 1u64 << (bits - 1)) == -T::one()
                        && pow_u64(root, 1u64 << bits) == T::one())
                        .then_some(root);
                    let count = std::cell::Cell::new(0);
                    let got = whir_checked_root(
                        raw,
                        bits as usize,
                        &|x| {
                            count.set(count.get() + 1);
                            x * x
                        },
                        &minus_one,
                    );
                    assert_eq!(got, expected);
                    assert_eq!(count.get(), root_bits);
                    assert_eq!(got.is_some(), raw == candidate);
                }
            }
        }
        check::<F>();
        check::<algebra::BabyBear>();
    }

    #[test]
    fn round_generators_have_the_scheduled_order() {
        for (vars, blowup, first, next) in [(1, 2, 1, 1), (9, 4, 2, 4), (14, 8, 5, 4)] {
            let params = Parameters::<F, E4>::with_first_folding(vars, blowup, 8, first, next, 1)
                .unwrap();
            for round in 0..=params.num_rounds() {
                let w = params.domain_generator(round);
                let n = params.domain_len(round);
                let shift = params.total_domain_shift(round);
                assert_eq!(w, pow_u64(params.domain_root, 1u64 << shift));
                assert_eq!(pow_u64(w, n as u64), F::one());
                if n > 1 {
                    assert_eq!(pow_u64(w, (n / 2) as u64), -F::one());
                }
            }
        }
    }

    #[test]
    fn fft_matching_plan_checks_size_lookup_and_root() {
        for log in 0..usize::BITS {
            let len = 1usize << log;
            let expected = (6..=28).contains(&log);
            for entry in [None, Some((42, 7)), Some((42, 8))] {
                let calls = std::cell::Cell::new(0);
                let result = fft_matching_plan(
                    len,
                    7,
                    &|key| {
                        calls.set(calls.get() + 1);
                        assert_eq!(key + 1, log);
                        entry
                    },
                    &|a, b| a == b,
                );
                assert_eq!(calls.get(), usize::from(expected));
                assert_eq!(result, (expected && entry == Some((42, 7))).then_some(42));
            }
        }
    }

    #[test]
    fn dif_partitions_cover_each_half_in_stage_order() {
        for bits in 1..=20 {
            let size = 1usize << bits;
            let mut stages = 0;
            visit_dif_stages(size, &mut |len, half, stride| {
                let (parallel, width) = dif_partition(size, half, stride);
                assert_eq!(len * stride, size);
                assert_eq!(parallel, size >= 4096 && size / len >= 4);
                let expected = if !parallel && half >= 4096 { 2048 } else { half };
                assert_eq!(width, expected);
                let mut next = 0;
                for block in 0..half.div_ceil(width) {
                    assert_eq!(dif_block_offset(block, width), next);
                    next += width;
                }
                assert_eq!(next, half);
                stages += 1;
            });
            assert_eq!(stages, bits);
        }
    }

    #[test]
    fn dif_dense_outputs_agree_across_thread_counts() {
        let n = 1usize << 14;
        let root = F::get_ntt_root(13).unwrap();
        let input: Vec<F> = (0..n).map(|i| F::from((i * 53 + 17) % 991)).collect();
        let run = |threads| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap()
                .install(|| fft_bit_reversed_base(&input, n, root))
        };
        let expected = run(1);
        for threads in [2, 4] {
            assert_eq!(run(threads), expected);
        }
    }

    #[test]
    fn dif_fallback_matches_horner_across_parallel_cutovers() {
        fn check<T: NTTField>() {
            for bits in [11u32, 12, 13, 14] {
                let n = 1usize << bits;
                let root = T::get_ntt_root(bits - 1).unwrap();
                let coeffs: Vec<T> = (0..n)
                    .map(|i| T::from((i * 37 + 11) % 997))
                    .collect();
                let tw = precompute_dif_twiddles(n, root);
                assert_eq!(tw.len(), n / 2);
                for (i, &w) in tw.iter().enumerate() {
                    assert_eq!(w, pow_u64(root, i as u64));
                }
                for count in [31, n] {
                    let input = &coeffs[..count];
                    let output = fft_bit_reversed_base(input, n, root);
                    for (i, &actual) in output.iter().enumerate() {
                        if count == n && i % 509 != 0 && i % 2048 > 1 && i % 2048 != 2047 {
                            continue;
                        }
                        let exp = i.reverse_bits() >> (usize::BITS - bits);
                        let x = pow_u64(root, exp as u64);
                        let expected = input.iter().rev().fold(T::zero(), |acc, &c| acc * x + c);
                        assert_eq!(actual, expected, "n={n}, count={count}, i={i}");
                    }
                }
            }
        }
        check::<F>();
        check::<algebra::BabyBear>();
    }

    #[test]
    fn sparse_fft_reused_storage_matches_direct_evaluation() {
        // Use both the cached root and another primitive root to exercise fallback.
        let root = F::get_ntt_root(8).unwrap();
        for bits in 0..=9 {
            let n = 1usize << bits;
            let omega = pow_u64(root, (512 / n) as u64);
            let mut buf = vec![F::new(1234567); n];
            for w in [omega, pow_u64(omega, 3)] {
                let counts = if n <= 128 {
                    (0..=n).collect::<Vec<_>>()
                } else {
                    vec![n, 0, 1, n / 4 - 1, n / 4, n / 4 + 1, n / 2 - 1, n / 2, n / 2 + 1, n - 1]
                };
                for count in counts {
                    let coeffs: Vec<F> = (0..count)
                        .map(|j| F::new((13 + j * 37 + count * 11) as u64))
                        .collect();
                    fft_bit_reversed_ntt_serial_from_coeffs_into(&coeffs, &mut buf, w);
                    for (i, &actual) in buf.iter().enumerate() {
                        let exponent = if bits == 0 {
                            0
                        } else {
                            i.reverse_bits() >> (usize::BITS - bits)
                        };
                        let x = pow_u64(w, exponent as u64);
                        let expected = coeffs.iter().rev().fold(F::zero(), |acc, &c| acc * x + c);
                        assert_eq!(actual, expected, "n={n}, count={count}, i={i}");
                    }
                }
            }
        }
    }

    #[test]
    fn plain_codewords_have_unique_wire_bytes() {
        let modulus = 0xffff_ffff_0000_0001u64;
        let cfg = bincode::config::standard().with_fixed_int_encoding();
        for n in [1, 65535, 65536, 65537] {
            let raw: Vec<_> = (0..n).map(|i| F::new(modulus + i as u64)).collect();
            assert!(!raw[0].is_canonical());
            let normalized = canonical_codeword(raw);
            for (i, word) in normalized.iter().enumerate() {
                assert!(word.is_canonical());
                assert_eq!(word.value(), i as u64);
            }
        }
        for bits in [4, 8, 14] {
            let params = Parameters::<F, E4>::new(bits, 4, 16).unwrap();
            let lazy: Vec<_> = (0..1 << bits).map(|i| F::new(modulus + i as u64)).collect();
            let canonical: Vec<_> = lazy.iter().map(|x| x.canonicalized()).collect();
            let (c, state) = commit::<F, E4, Sha512>(&params, lazy.clone()).unwrap();
            let (other, _) = commit::<F, E4, Sha512>(&params, canonical.clone()).unwrap();
            assert_eq!(c.root, other.root);
            let context = params.context::<Sha512>();
            let width = 1 << params.folding_factors[0];
            let leaves = hash_base_blocks_8x::<F, Sha512>(&context, 0, &state.codeword, width);
            assert_eq!(leaves.len(), state.codeword.len() / width);
            for (i, block) in state.codeword.chunks_exact(width).enumerate() {
                assert_eq!(leaves[i], hash_base_block::<F, Sha512>(&context, 0, i, block));
            }
            let (_, grouped) = commit_group::<F, E4, Sha512>(&params, vec![lazy, canonical]).unwrap();
            let (_, batch) =
                commit_batch::<F, E4, Sha512>(&params, vec![vec![F::new(modulus); 1 << bits]])
                    .unwrap();
            for row in [
                &state.codeword,
                &grouped[0].codeword,
                &grouped[1].codeword,
                &batch.codewords[0],
            ] {
                assert!(row.iter().all(|x| x.is_canonical()));
                let bytes = bincode::serde::encode_to_vec(row, cfg).unwrap();
                assert_eq!(bytes.len(), 8 + 8 * row.len());
                if let Some(as_bytes) = F::FIXED_LE_BYTES {
                    assert_eq!(as_bytes(row), &bytes[8..]);
                }
                for (x, chunk) in row.iter().zip(bytes[8..].chunks_exact(8)) {
                    assert_eq!(chunk, x.value().to_le_bytes());
                }
            }
        }
    }

    #[test]
    fn staged_fft_prefix_and_chunk_boundaries() {
        // Exercise the base case, the serial cutoff, and both parallel schedules.
        // A prefix just past half forces the first dense butterfly.
        for (bits, active, stages) in [
            (5, 17, 4),
            (6, 64, 4),
            (7, 64, 4),
            (7, 65, 4),
            (8, 0, 2),
            (8, 63, 2),
            (12, 512, 3),
            (12, 513, 3),
            (14, 2047, 3),
            (14, 2048, 3),
            (14, 2049, 3),
            (16, 8193, 4),
            (16, 65536, 4),
        ] {
            let params = Parameters::<F, E4>::new(bits - 1, 2, 16).unwrap();
            let n = params.domain_len(0);
            let coeffs: Vec<F> = (0..active)
                .map(|i| F::new((i as u64 * 37 + 13) % 997))
                .collect();
            let expected = fft_bit_reversed_base(&coeffs, n, params.domain_root);
            let actual = fft_bit_reversed_ntt_staged(&coeffs, n, params.domain_root, stages);
            assert_eq!(
                actual, expected,
                "bits={bits}, active={active}, stages={stages}"
            );
        }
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

        // 3. Zero-Knowledge WHIR (Shamir-safe masked commitment + E-valued masked sumcheck/opening).
        let params_zk = Parameters::<F, E4>::new_zk(m0, 4, 24, 8).unwrap();
        let mut rng = StdRng::seed_from_u64(12345);
        let (zk_comm, zk_state) =
            commit_zk::<F, E4, Sha512, _>(&params_zk, &evals, &mut rng).unwrap();
        let mut zpt = Transcript::<E4>::new_direct_extension::<F>();
        let zk_proof =
            prove_zk::<F, E4, Sha512, _>(&params_zk, &mut zpt, &zk_state, &weights, claim, &mut rng)
                .unwrap();
        let mut zvt = Transcript::<E4>::new_direct_extension::<F>();
        verify_zk::<F, E4, Sha512, _>(&params_zk, &mut zvt, &zk_comm, m0, claim, &zk_proof, |z_pref| {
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
        assert!(
            LiftParameters::<F, E4>::new(14, 4, 4, 24)
                .expect("veil lift params")
                .with_zk_tail(48)
                .is_err()
        );
        let params_veil = LiftParameters::<F, E4>::new(14, 4, 4, 24)
            .expect("veil lift params")
            .with_zk_tail(128)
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

    #[test]
    fn coset_chunked_lift_commit_and_extract_bit_identical() {
        use crate::utils::hash::{Blake3_256Hash, Shake256Hash};
        use algebra::TwoAdicField;
        type F = Goldilocks;
        let mut seed = 0x1234_5678_9abc_def0u64;
        let mut next_f = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            F::new(seed)
        };
        for &(row_bits, blowup, q) in &[
            (8usize, 4usize, 0usize),
            (8, 8, 0),
            (8, 4, 37),
            (8, 8, 53),
            (9, 2, 0),
        ] {
            let row_len = 1usize << row_bits;
            let domain_len = row_len * blowup;
            let omega = F::two_adic_generator(domain_len.ilog2() as usize);
            let num_rows = 5usize;
            let coeffs_rows: Vec<Vec<F>> = (0..num_rows)
                .map(|_| (0..row_len + q).map(|_| next_f()).collect())
                .collect();
            let full_cws: Vec<Vec<F>> = coeffs_rows
                .iter()
                .map(|c| fft_bit_reversed_ntt_serial_from_coeffs(c, domain_len, omega))
                .collect();

            for &num_cosets in &[2usize, 4, 8, 16] {
                if domain_len / num_cosets < 64 {
                    continue;
                }
                let coset_len = domain_len / num_cosets;
                let mut reassembled = vec![vec![F::zero(); domain_len]; num_rows];
                let mut ctx = [0u8; 32];
                ctx[0] = (row_bits as u8) ^ (blowup as u8) ^ (num_cosets as u8);
                let block_size = 2usize;
                let num_blocks = domain_len / block_size;
                let coset_blocks = num_blocks / num_cosets;
                let mut streamed_leaves_b3 = vec![[0u8; 32]; num_blocks];
                let mut coset_bufs = vec![vec![F::zero(); coset_len]; num_rows];
                for coset_idx in 0..num_cosets {
                    for r in 0..num_rows {
                        eval_coset_bit_reversed_ntt_from_coeffs_into(
                            &coeffs_rows[r],
                            domain_len,
                            omega,
                            coset_idx,
                            num_cosets,
                            &mut coset_bufs[r],
                        );
                        reassembled[r][coset_idx * coset_len..(coset_idx + 1) * coset_len]
                            .copy_from_slice(&coset_bufs[r]);
                    }
                    let off = coset_idx * coset_blocks;
                    let part = hash_lift_column_leaves_offset_8x::<F, Blake3_256Hash>(
                        &ctx,
                        &coset_bufs,
                        block_size,
                        coset_blocks,
                        off,
                    );
                    streamed_leaves_b3[off..off + coset_blocks].copy_from_slice(&part);
                }
                for r in 0..num_rows {
                    assert_eq!(
                        reassembled[r], full_cws[r],
                        "coset mismatch for row_bits={row_bits} blowup={blowup} q={q} C={num_cosets}"
                    );
                }
                let ref_leaves_b3 =
                    hash_lift_column_leaves_8x::<F, Blake3_256Hash>(&ctx, &full_cws, block_size, num_blocks);
                assert_eq!(streamed_leaves_b3, ref_leaves_b3);

                let ctx64 = crate::utils::hash::Digest512([ctx[0]; 64]);
                let mut streamed_leaves_s = vec![crate::utils::hash::Digest512::default(); num_blocks];
                for coset_idx in 0..num_cosets {
                    for r in 0..num_rows {
                        eval_coset_bit_reversed_ntt_from_coeffs_into(
                            &coeffs_rows[r],
                            domain_len,
                            omega,
                            coset_idx,
                            num_cosets,
                            &mut coset_bufs[r],
                        );
                    }
                    let off = coset_idx * coset_blocks;
                    let part = hash_lift_column_leaves_offset_8x::<F, Shake256Hash>(
                        &ctx64,
                        &coset_bufs,
                        block_size,
                        coset_blocks,
                        off,
                    );
                    streamed_leaves_s[off..off + coset_blocks].copy_from_slice(&part);
                }
                let ref_leaves_s =
                    hash_lift_column_leaves_8x::<F, Shake256Hash>(&ctx64, &full_cws, block_size, num_blocks);
                assert_eq!(streamed_leaves_s, ref_leaves_s);
            }
        }
    }

    #[test]
    fn beep_lift_and_shared_multi_root_e3_e5_roundtrip() {
        use algebra::{GoldilocksExtension3 as E3, GoldilocksExtension5 as E5};
        use crate::utils::hash::Shake256Hash;
        use rand::{SeedableRng, rngs::StdRng};

        fn check_for_ext<E: AbstractExtensionField<F> + Serialize>() {
            let mut rng = StdRng::seed_from_u64(0xB33F_19);
            // 1. Plain WHIR shared_multi_root with BEEP m=5 and unit columns (k_0=0)
            let p_plain = Parameters::<F, E>::with_first_folding(11, 4, 24, 0, 3, 6)
                .unwrap()
                .with_beep_samples(5)
                .unwrap();
            let n = 1usize << p_plain.num_vars;
            let evals_a: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let evals_b: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let (commits, states) = commit_group::<F, E, Shake256Hash>(
                &p_plain,
                vec![evals_a.clone(), evals_b.clone()],
            )
            .expect("plain commit_group");
            let weights: Vec<E> = (0..n).map(|_| E::random(&mut rng)).collect();
            let claims = vec![E::dot_base(&weights, &evals_a), E::dot_base(&weights, &evals_b)];
            let state_refs: Vec<&State<F, Shake256Hash>> = states.iter().collect();

            let mut pt = Transcript::<E>::new();
            let proof = prove_shared_multi_root::<F, E, Shake256Hash>(
                &p_plain,
                &mut pt,
                &state_refs,
                weights.clone(),
                &claims,
            )
            .expect("plain BEEP prove");
            assert!(!proof.rounds.is_empty());
            assert_eq!(proof.rounds[0].beep_extra_ood_evals.len(), 4);
            assert_eq!(proof.rounds[0].beep_fold_halves.len(), p_plain.folding_factors[1]);

            let fold_w = |alphas: &[E]| -> Result<Vec<E>, Error> {
                let mut cur = weights.clone();
                for &a in alphas {
                    let h = cur.len() / 2;
                    let mut next = Vec::with_capacity(h);
                    for i in 0..h {
                        next.push(cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]));
                    }
                    cur = next;
                }
                Ok(cur)
            };
            let mut vt = Transcript::<E>::new();
            verify_shared_multi_root::<F, E, Shake256Hash, _>(
                &p_plain,
                &mut vt,
                &commits,
                &claims,
                &proof,
                fold_w,
            )
            .expect("plain BEEP verify");

            // Tamper with beep_fold_halves -> must reject
            let mut bad_plain = proof.clone();
            bad_plain.rounds[0].beep_fold_halves[0][0] += E::one();
            let mut bad_vt = Transcript::<E>::new();
            assert!(
                verify_shared_multi_root::<F, E, Shake256Hash, _>(
                    &p_plain,
                    &mut bad_vt,
                    &commits,
                    &claims,
                    &bad_plain,
                    fold_w,
                )
                .is_err()
            );

            // 2. LiftWHIR lift_prove_multi_root with BEEP m=5 and unit columns (k_0=0)
            let p_lift = LiftParameters::<F, E>::new(17, 3, 4, 24)
                .unwrap()
                .with_unit_columns()
                .unwrap()
                .with_beep_samples(5)
                .unwrap();
            let row_len = 1usize << p_lift.inner.num_vars;
            let phys_rows = p_lift.num_rows;
            let table_evals: Vec<F> = (0..phys_rows * row_len).map(|_| F::random(&mut rng)).collect();
            let (l_commits, l_states) =
                lift_commit_group::<F, E, Shake256Hash>(&p_lift, vec![table_evals.clone()])
                    .expect("lift commit_group");
            let row_weights: Vec<E> = (0..row_len).map(|_| E::random(&mut rng)).collect();
            let row_claims: Vec<Vec<E>> = vec![(0..phys_rows)
                .map(|r| E::dot_base(&row_weights, &table_evals[r * row_len..(r + 1) * row_len]))
                .collect()];
            let l_refs: Vec<&LiftState<F, E, Shake256Hash>> = l_states.iter().collect();

            let mut lpt = Transcript::<E>::new();
            let lproof = lift_prove_multi_root::<F, E, Shake256Hash>(
                &p_lift,
                &mut lpt,
                &l_refs,
                row_weights.clone(),
                &row_claims,
            )
            .expect("lift BEEP prove");
            assert_eq!(lproof.beep_extra_deep_evals.len(), 3);
            assert_eq!(lproof.rounds[0].beep_extra_ood_evals.len(), 4);

            let fold_rw = |alphas: &[E]| -> Result<Vec<E>, Error> {
                let mut cur = row_weights.clone();
                for &a in alphas {
                    let h = cur.len() / 2;
                    let mut next = Vec::with_capacity(h);
                    for i in 0..h {
                        next.push(cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]));
                    }
                    cur = next;
                }
                Ok(cur)
            };
            let mut lvt = Transcript::<E>::new();
            lift_verify_multi_root::<F, E, Shake256Hash, _>(
                &p_lift,
                &mut lvt,
                &l_commits,
                &row_claims,
                &lproof,
                fold_rw,
            )
            .expect("lift BEEP verify");

            // Tamper with beep_extra_deep_evals & beep_fold_halves -> must reject
            let mut bad_l1 = lproof.clone();
            bad_l1.beep_extra_deep_evals[0][0][0] += E::one();
            let mut lvt1 = Transcript::<E>::new();
            assert!(
                lift_verify_multi_root::<F, E, Shake256Hash, _>(
                    &p_lift,
                    &mut lvt1,
                    &l_commits,
                    &row_claims,
                    &bad_l1,
                    fold_rw,
                )
                .is_err()
            );
            let mut bad_l2 = lproof.clone();
            bad_l2.rounds[0].beep_fold_halves[0][0] += E::one();
            let mut lvt2 = Transcript::<E>::new();
            assert!(
                lift_verify_multi_root::<F, E, Shake256Hash, _>(
                    &p_lift,
                    &mut lvt2,
                    &l_commits,
                    &row_claims,
                    &bad_l2,
                    fold_rw,
                )
                .is_err()
            );
        }

        check_for_ext::<E3>();
        check_for_ext::<E5>();
    }

    #[test]
    fn pruned_dif_fft_horner_matches_full_fft() {
        use algebra::{Field, Goldilocks as F, NTTField};
        for row_vars in [12usize, 18] {
            let row_len = 1usize << row_vars;
            for blowup in [4usize, 8] {
                let domain_len = row_len * blowup;
                let domain_bits = domain_len.ilog2();
                let root = F::get_ntt_root(domain_bits.max(5)).unwrap();
                let root = whir_checked_root(root, domain_bits as usize, &|x| x * x, &|x| x == -F::one()).unwrap();
                let twiddles = precompute_dif_twiddles(domain_len, root);
                for q in [0usize, 19] {
                    // Test BOTH pseudo-random AND sparse binary polynomials (which hit `0 mod P`
                    // as `y + (P - y) = P` in lazy Goldilocks add_reduce unless canonicalized!).
                    for sparse_binary in [false, true] {
                        let coeffs: Vec<F> = if sparse_binary {
                            (0..row_len + q)
                                .map(|i| if i < 2 { F::one() } else { F::zero() })
                                .collect()
                        } else {
                            (0..row_len + q)
                                .map(|i| F::new((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x12345))
                                .collect()
                        };
                        let mut full = vec![F::zero(); domain_len];
                        fft_bit_reversed_ntt_serial_from_coeffs_into(&coeffs, &mut full, root);
                        let mut want: Vec<usize> = (0..123usize)
                            .map(|i| (i * 9973 + 13) % domain_len)
                            .chain([0usize, 1, domain_len / 2])
                            .collect();
                        want.sort_unstable();
                        want.dedup();
                        let blowup_bits = blowup.ilog2() as usize;
                        let mut scratch = vec![F::zero(); (blowup_bits + 3) * (row_len + q) + 64];
                        let mut pruned = Vec::with_capacity(want.len());
                        fft_bit_reversed_pruned_rec(
                            &coeffs,
                            domain_len,
                            1,
                            0,
                            &want,
                            1,
                            root,
                            &twiddles,
                            &mut scratch,
                            &mut pruned,
                        );
                        assert_eq!(pruned.len(), want.len());
                        for (got, &idx) in pruned.iter().zip(&want) {
                            assert_eq!(
                                *got, full[idx],
                                "val mismatch at row_vars={row_vars}, blowup={blowup}, q={q}, sparse={sparse_binary}, idx={idx}"
                            );
                            assert_eq!(
                                bincode::serde::encode_to_vec(got, bincode::config::standard()).unwrap(),
                                bincode::serde::encode_to_vec(&full[idx], bincode::config::standard()).unwrap(),
                                "wire byte mismatch at row_vars={row_vars}, blowup={blowup}, q={q}, sparse={sparse_binary}, idx={idx}"
                            );
                        }
                    }
                }
            }
        }
    }
}
