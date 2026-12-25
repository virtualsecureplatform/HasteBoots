//! Plaintext-RHS Multiplicative-GKR ("Celer-GKR", `refs/2026-1453.pdf`) with
//! constant-padding tail shortcut and Gruen/Dao-Thaler `eq`-tensor factored degree-3
//! sumcheck (`refs/2026-587.pdf`).
//!
//! Proves the exact multiset polynomial identity over `E[X]`:
//!   `prod_{j=0}^{2^n - 1} (r + g_c(j)) = prod_{t=0}^{M-1} (r + T_{c,t})^{m_{c,t}}`
//! with non-negative integer multiplicities `m_{c,t}: u32` checked in `Z` (`sum_t m_{c,t} == 2^n`).
//! Compared to LogUp-GKR projective fractions, this cuts tree memory by 50%, tree EF muls by 3x,
//! sumcheck EF muls by ~3x, and skips the constant-padding tail (`j >= logical_len`) entirely!
use super::gkr::{CubicPoly, DeferredClaims, Request, VirtualLinear, zk};
use super::*;
use crate::packed_extension_lookup::shared::all_challenges;
use algebra::AsInto;
use rayon::prelude::*;

/// One Multiplicative-GKR layer transition (`k -> k + 1`): `k`-variable degree-3 sumcheck
/// plus per-request child evaluations `[v_{k+1}(0, rho), v_{k+1}(1, rho)]`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LayerProof<EF: Field> {
    /// `k` degree-3 univariate sumcheck polynomials for layer `k`.
    pub sumcheck: Vec<CubicPoly<EF>>,
    /// Per-request child evaluations `[v_{k+1}(0, rho), v_{k+1}(1, rho)]`.
    pub child_evals: Vec<[EF; 2]>,
}

/// Complete batched Plaintext-RHS Multiplicative-GKR proof with zero helper commitments.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F: Field, EF: Field, M> {
    /// Per-request non-negative integer multiplicities summing in `Z` to `2^n`.
    pub multiplicities: Vec<Vec<u32>>,
    /// Top layer (`k = 1`) product children `[v_1(0), v_1(1)]` per request.
    pub top_evals: Vec<[EF; 2]>,
    /// GKR layer proofs for `k = 1..n-1`.
    pub layers: Vec<LayerProof<EF>>,
    /// One common-query claim per original source registry slot at terminal point `r_n`.
    pub source_values: Vec<Vec<F>>,
    /// All used source obligations authenticated in one multi-root opening (or `()` if deferred).
    pub source_opening: M,
}

/// Zero-Knowledge Multiplicative-GKR proof where EVERY `CubicPoly` in `inner.layers` is
/// masked by `zk_rho * mask.round_poly(...)` (`refs/2022-1355.pdf`, Appendix A.3) and
/// authenticated by a batched ZK-WHIR opening (`mask_proof`) with Strong Fiat-Shamir.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkMaskedProof<F: Field, EF: Field, O, M> {
    /// Multiplicative-GKR proof whose `layers[k].sumcheck` polynomials are HyperPlonk-masked.
    pub inner: Proof<F, EF, M>,
    /// Batched ZK-WHIR opening proof authenticating the separable degree-3 layer masks.
    pub mask_proof: zk::ZkLayerMaskProof<F, EF, O>,
}

#[inline]
fn pow_ef<EF: Field>(mut base: EF, mut exp: u64) -> EF {
    let mut acc = EF::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc *= base;
        }
        base *= base;
        exp >>= 1;
    }
    acc
}

fn table_product<F: PrimeField, EF: AbstractExtensionField<F>>(
    c: &Challenge<EF>,
    table: &[Vec<F>],
    multiplicities: &[u32],
) -> EF {
    let mut prod = EF::one();
    for (row, &m) in table.iter().zip(multiplicities.iter()) {
        if m == 0 {
            continue;
        }
        let mut val = c.r;
        for (&v, &pw) in row.iter().zip(&c.powers) {
            val += pw * v;
        }
        prod *= pow_ef(val, m as u64);
    }
    prod
}

fn u32_to_field<F: Field>(mut m: u32) -> F {
    let mut acc = F::zero();
    let mut bit = F::one();
    while m > 0 {
        if m & 1 == 1 {
            acc += bit;
        }
        bit += bit;
        m >>= 1;
    }
    acc
}

fn child_mult<F: PrimeField + Serialize, EF: AbstractExtensionField<F>>(
    parent: &mut Transcript<F>,
    multiplicities: &[Vec<u32>],
) -> Transcript<EF> {
    parent.append_message(b"canonical mult-gkr multiplicities v1", &multiplicities);
    let flat: Vec<F> = multiplicities
        .iter()
        .flatten()
        .map(|&m| u32_to_field::<F>(m))
        .collect();
    super::super::child(parent, &flat)
}

fn preflight<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
) -> Result<(usize, usize, usize), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty()
        || requests.is_empty()
        || requests.iter().any(|r| {
            r.source_slots.len() != r.config.num_columns()
                || r.source_slots.iter().any(|&i| i >= sources.len())
        })
    {
        return Err(error("mult-gkr lookup registry/request dimensions"));
    }
    if sources.iter().any(|s| {
        s.parameters.num_vars() != sources[0].parameters.num_vars()
            || s.parameters.width() != sources[0].parameters.width()
    }) {
        return Err(error("mult-gkr lookup registry geometry"));
    }
    parent.append_message(b"canonical mult-gkr extension lookups v1", &requests);
    let mut geometry = None;
    let mut count = 0usize;
    for request in requests {
        let local: Vec<_> = request
            .source_slots
            .iter()
            .map(|&i| CanonicalVerifierOracle {
                parameters: sources[i].parameters,
                commitment: sources[i].commitment,
            })
            .collect();
        let current = bind::<F, EF, H, P>(parent, &request.config, helper, &local)?;
        if geometry.is_some_and(|g| g != current) {
            return Err(error("mult-gkr lookup geometry"));
        }
        geometry = Some(current);
        count = count
            .checked_add(request.config.repetitions())
            .ok_or_else(|| error("mult-gkr lookup repetitions overflow"))?;
    }
    let (n, k) = geometry.unwrap();
    Ok((n, k, count))
}

fn canonical_requests<F, H, P>(requests: &[Request<F>], pp: &P) -> Result<Vec<Request<F>>, Error>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    requests
        .iter()
        .map(|r| {
            Ok(Request {
                config: canonical_config::<F, H, P>(&r.config, pp)?,
                source_slots: r.source_slots.clone(),
            })
        })
        .collect()
}

fn used_slots<F: Field>(
    sources: usize,
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
) -> Vec<bool> {
    let mut used = vec![false; sources];
    for (req_idx, request) in requests.iter().enumerate() {
        if let Some(Some(vl)) = virtual_linear.get(req_idx) {
            for &(_, slot) in &vl.terms {
                used[slot] = true;
            }
        } else {
            for &slot in &request.source_slots {
                used[slot] = true;
            }
        }
    }
    used
}

fn unique_used_sources<F, H, P>(
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    used: &[bool],
    values: &[Vec<F>],
) -> Result<Vec<usize>, Error>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let mut representatives: Vec<(usize, H::Output)> = Vec::new();
    let mut base_context: Option<H::Output> = None;
    for (i, source) in sources.iter().enumerate() {
        if !used[i] {
            continue;
        }
        let context = source.parameters.context().map_err(convert)?;
        if let Some(bc) = base_context {
            if bc != context {
                return Err(error(
                    "mult-gkr multi-root requires uniform source parameters",
                ));
            }
        } else {
            base_context = Some(context);
        }
        if let Some((j, _)) = representatives
            .iter()
            .find(|(j, c)| *c == context && sources[*j].commitment.root == source.commitment.root)
        {
            if values[*j] != values[i] {
                return Err(error("inconsistent mult-gkr source alias"));
            }
        } else {
            representatives.push((i, context));
        }
    }
    if representatives.is_empty() {
        return Err(error("mult-gkr lookup has no used sources"));
    }
    Ok(representatives.into_iter().map(|(i, _)| i).collect())
}

fn build_suffix_eq_tables<EF: Field>(r: &[EF]) -> Vec<Vec<EF>> {
    let k = r.len();
    let mut tables: Vec<Vec<EF>> = Vec::with_capacity(k);
    tables.push(vec![EF::one()]);
    for s in 0..k.saturating_sub(1) {
        let prev = &tables[s];
        let x = r[k - 1 - s];
        let one_minus_x = EF::one() - x;
        let mut next = vec![EF::zero(); prev.len() * 2];
        if prev.len() >= 4096 {
            next.par_chunks_exact_mut(2)
                .zip(prev.par_iter())
                .for_each(|(out, &v)| {
                    out[0] = v * one_minus_x;
                    out[1] = v * x;
                });
        } else {
            for (out, &v) in next.chunks_exact_mut(2).zip(prev) {
                out[0] = v * one_minus_x;
                out[1] = v * x;
            }
        }
        tables.push(next);
    }
    tables
}

#[inline]
fn eq_scalar<EF: Field>(a: EF, b: EF) -> EF {
    a * b + (EF::one() - a) * (EF::one() - b)
}

/// Prove batched Plaintext-RHS Multiplicative-GKR WITHOUT executing the Role-0 PCS opening yet.
pub fn prove_deferred_with_virtual_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(Proof<F, EF, ()>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let (proof, _all_rhos, _cur_r, claims) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        None,
        None,
    )?;
    Ok((proof, claims))
}

/// Compact-`u8` half-duplicated variant of `prove_deferred_with_virtual_statistics`:
/// reads active `lo_half` `u8` witness columns directly (`1.6 GiB` at `K=128` vs `36 GiB`!)
/// without requiring materialized dense `PackedTable<F>`s inside `sources`.
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_with_virtual_compact_u8_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    compact_u8_half_dup: &[&[u8]],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(Proof<F, EF, ()>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let (proof, _all_rhos, _cur_r, claims) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        None,
        Some(compact_u8_half_dup),
    )?;
    Ok((proof, claims))
}

/// Verify algebraic batched Plaintext-RHS Multiplicative-GKR WITHOUT executing Role-0 opening yet.
pub fn verify_deferred_with_virtual<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    proof: &Proof<F, EF, ()>,
) -> Result<DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (_all_rhos, _cur_r, claims) = verify_inner_algebra::<F, EF, H, P, _>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        proof,
        None,
    )?;
    Ok(claims)
}

/// Prove batched Plaintext-RHS Multiplicative-GKR with HyperPlonk Appendix A.3 masking
/// and Strong Fiat-Shamir WITHOUT executing Role-0 PCS opening yet.
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_zk_masked_with_virtual_pow_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(ZkMaskedProof<F, EF, H::Output, ()>, DeferredClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let n = helper.num_vars();
    let masks: Vec<zk::ZkLayerMask<EF>> = (1..n)
        .map(|k| zk::ZkLayerMask::<EF>::random::<F, _>(k, rng))
        .collect();
    let (mask_root, mask_state, layer_sums, m_vars, params_zk) =
        zk::commit_zk_layer_masks_with_pow::<F, EF, H, R>(
            &masks,
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )
        .map_err(|e| error(&e))?;
    let (inner, all_rhos, _cur_r, claims) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        Some((&masks, &layer_sums, mask_root)),
        None,
    )?;
    let mask_proof = if parent.is_classical() {
        let mut zk_t = parent
            .fork_classical_extension::<F, EF>(
                b"Mult-GKR HyperPlonk ZK mask open v1",
                b"HyperPlonk ZK Mult-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(b"Mult-GKR HyperPlonk ZK mask root v1", &mask_root);
        let proof = zk::open_zk_layer_masks::<F, EF, H, R>(
            &mut zk_t,
            &masks,
            &all_rhos,
            mask_root,
            &mask_state,
            layer_sums,
            m_vars,
            &params_zk,
            rng,
        )
        .map_err(|e| error(&e))?;
        parent
            .finish_classical_child(&mut zk_t)
            .map_err(|e| error(e))?;
        proof
    } else {
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"Mult-GKR HyperPlonk ZK mask seed v1", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(b"Mult-GKR HyperPlonk ZK mask open v1", &(seed, mask_root));
        zk::open_zk_layer_masks::<F, EF, H, R>(
            &mut zk_t,
            &masks,
            &all_rhos,
            mask_root,
            &mask_state,
            layer_sums,
            m_vars,
            &params_zk,
            rng,
        )
        .map_err(|e| error(&e))?
    };
    Ok((ZkMaskedProof { inner, mask_proof }, claims))
}

/// Compact-`u8` half-duplicated variant of `prove_deferred_zk_masked_with_virtual_pow_statistics`
/// for low-RAM HyperPlonk-masked `v18 --zk` (`K=64/128`).
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_zk_masked_with_virtual_compact_u8_pow_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    compact_u8_half_dup: &[&[u8]],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(ZkMaskedProof<F, EF, H::Output, ()>, DeferredClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let n = helper.num_vars();
    let masks: Vec<zk::ZkLayerMask<EF>> = (1..n)
        .map(|k| zk::ZkLayerMask::<EF>::random::<F, _>(k, rng))
        .collect();
    let (mask_root, mask_state, layer_sums, m_vars, params_zk) =
        zk::commit_zk_layer_masks_with_pow::<F, EF, H, R>(
            &masks,
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )
        .map_err(|e| error(&e))?;
    let (inner, all_rhos, _cur_r, claims) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        Some((&masks, &layer_sums, mask_root)),
        Some(compact_u8_half_dup),
    )?;
    let mask_proof = if parent.is_classical() {
        let mut zk_t = parent
            .fork_classical_extension::<F, EF>(
                b"Mult-GKR HyperPlonk ZK mask open v1",
                b"HyperPlonk ZK Mult-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(b"Mult-GKR HyperPlonk ZK mask root v1", &mask_root);
        let proof = zk::open_zk_layer_masks::<F, EF, H, R>(
            &mut zk_t,
            &masks,
            &all_rhos,
            mask_root,
            &mask_state,
            layer_sums,
            m_vars,
            &params_zk,
            rng,
        )
        .map_err(|e| error(&e))?;
        parent
            .finish_classical_child(&mut zk_t)
            .map_err(|e| error(e))?;
        proof
    } else {
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"Mult-GKR HyperPlonk ZK mask seed v1", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(b"Mult-GKR HyperPlonk ZK mask open v1", &(seed, mask_root));
        zk::open_zk_layer_masks::<F, EF, H, R>(
            &mut zk_t,
            &masks,
            &all_rhos,
            mask_root,
            &mask_state,
            layer_sums,
            m_vars,
            &params_zk,
            rng,
        )
        .map_err(|e| error(&e))?
    };
    Ok((ZkMaskedProof { inner, mask_proof }, claims))
}

/// Verify algebraic batched HyperPlonk-masked Plaintext-RHS Multiplicative-GKR WITHOUT
/// executing the Role-0 PCS opening yet.
#[allow(clippy::too_many_arguments)]
pub fn verify_deferred_zk_masked_with_virtual_pow<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    proof: &ZkMaskedProof<F, EF, H::Output, ()>,
) -> Result<DeferredClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (all_rhos, _cur_r, claims) = verify_inner_algebra::<F, EF, H, P, _>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        &proof.inner,
        Some((
            proof.mask_proof.mask_commitment,
            &proof.mask_proof.layer_sums,
            &proof.mask_proof.layer_evals,
        )),
    )?;
    if parent.is_classical() {
        let mut zk_t = parent
            .fork_classical_extension::<F, EF>(
                b"Mult-GKR HyperPlonk ZK mask open v1",
                b"HyperPlonk ZK Mult-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(
            b"Mult-GKR HyperPlonk ZK mask root v1",
            &proof.mask_proof.mask_commitment,
        );
        zk::verify_zk_layer_masks_with_pow::<F, EF, H>(
            &mut zk_t,
            &all_rhos,
            blowup,
            initial_queries,
            pow_bits,
            &proof.mask_proof,
        )
        .map_err(|e| error(&e))?;
        parent
            .finish_classical_child(&mut zk_t)
            .map_err(|e| error(e))?;
    } else {
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"Mult-GKR HyperPlonk ZK mask seed v1", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(
            b"Mult-GKR HyperPlonk ZK mask open v1",
            &(seed, proof.mask_proof.mask_commitment),
        );
        zk::verify_zk_layer_masks_with_pow::<F, EF, H>(
            &mut zk_t,
            &all_rhos,
            blowup,
            initial_queries,
            pow_bits,
            &proof.mask_proof,
        )
        .map_err(|e| error(&e))?;
    }
    Ok(claims)
}

#[allow(clippy::too_many_arguments)]
fn prove_inner_algebra<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    _rng: &mut R,
    zk_cfg: Option<(&[zk::ZkLayerMask<EF>], &[EF], H::Output)>,
    compact_u8_half_dup: Option<&[&[u8]]>,
) -> Result<(Proof<F, EF, ()>, Vec<Vec<EF>>, Vec<EF>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let timer = std::time::Instant::now();
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let witness: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let requests = canonical_requests::<F, H, P>(
        requests,
        public
            .first()
            .ok_or_else(|| error("empty mult-gkr registry"))?
            .parameters,
    )?;
    let requests = &requests[..];
    if !virtual_linear.is_empty() {
        if virtual_linear.len() != requests.len() {
            return Err(error("mult-gkr virtual linear request count mismatch"));
        }
        for (req, vl_opt) in requests.iter().zip(virtual_linear) {
            if let Some(vl) = vl_opt {
                if req.config.num_columns() != 1
                    || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                {
                    return Err(error("mult-gkr virtual linear column shape"));
                }
            }
        }
        parent.append_message(b"canonical mult-gkr virtual linear v1", &virtual_linear);
    }
    let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, &public, requests)?;
    let used = used_slots(sources.len(), requests, virtual_linear);
    let size = 1usize << n;
    if size > u32::MAX as usize {
        return Err(error("mult-gkr table size exceeds u32"));
    }

    #[derive(Clone, Copy)]
    enum WitnessCol<'a, F: Field> {
        Full(&'a [F]),
        U8HalfDup(&'a [u8]),
    }
    let mut u8_lut = [F::zero(); 256];
    {
        let mut cur = F::zero();
        for slot in &mut u8_lut {
            *slot = cur;
            cur += F::one();
        }
    }
    let u8_lut_ref = &u8_lut;
    impl<'a, F: PrimeField> WitnessCol<'a, F> {
        #[inline(always)]
        fn get_f(&self, j: usize, lut: &[F; 256]) -> F {
            match self {
                WitnessCol::Full(sl) => sl[j],
                WitnessCol::U8HalfDup(sl) => lut[sl[j] as usize],
            }
        }
        #[inline(always)]
        fn get_u128(&self, j: usize) -> u128 {
            match self {
                WitnessCol::Full(sl) => sl[j].value().as_into(),
                WitnessCol::U8HalfDup(sl) => sl[j] as u128,
            }
        }
    }

    let witness_cols: Vec<WitnessCol<'_, F>> = if let Some(u8_cols) = compact_u8_half_dup {
        if u8_cols.len() != sources.len() {
            return Err(error("mult-gkr compact u8 column count mismatch"));
        }
        u8_cols.iter().map(|&s| WitnessCol::U8HalfDup(s)).collect()
    } else {
        for (table, source) in witness.iter().zip(sources) {
            table.validate().map_err(convert)?;
            if table.num_vars() != source.parameters.num_vars() || table.width() != k {
                return Err(error("mult-gkr lookup source witness shape"));
            }
        }
        witness.iter().map(|t| WitnessCol::Full(t.values())).collect()
    };

    // Detect exact half-duplication + trailing-zero padding across ALL used source columns
    // (always true for native Blind Rotation: `co[0..16]` and `borrows[0..2]` are `[pad(x), pad(x)]`).
    let half_n = size / 2;
    let half_dup_active: Option<usize> = if let Some(u8_cols) = compact_u8_half_dup {
        let max_active = (0..sources.len())
            .filter(|&slot| used[slot])
            .map(|slot| u8_cols[slot].len())
            .max()
            .unwrap_or(0)
            .clamp(1, half_n);
        Some(max_active)
    } else if n >= 2
        && (0..sources.len())
            .into_par_iter()
            .filter(|&slot| used[slot])
            .all(|slot| {
                let vals = witness[slot].values();
                vals[..half_n] == vals[half_n..size]
            })
    {
        let max_active = (0..sources.len())
            .into_par_iter()
            .filter(|&slot| used[slot])
            .map(|slot| {
                let vals = &witness[slot].values()[..half_n];
                vals.iter()
                    .rposition(|v| !v.is_zero())
                    .map_or(0, |pos| pos + 1)
            })
            .max()
            .unwrap_or(0)
            .clamp(1, half_n);
        Some(max_active)
    } else {
        None
    };

    // Detect per-request whether padding cells `logical_len..size` are all-zero in every
    // referenced source column (used when columns are not half-duplicated, e.g. Key Switch).
    let req_const_pad: Vec<bool> = if half_dup_active.is_some() {
        vec![false; requests.len()]
    } else {
        requests
            .par_iter()
            .enumerate()
            .map(|(req_idx, request)| {
                let llen = request.config.logical_len();
                if llen >= size {
                    return false;
                }
                if let Some(Some(vl)) = virtual_linear.get(req_idx) {
                    vl.terms
                        .iter()
                        .all(|&(_, slot)| witness[slot].values()[llen..size].iter().all(|v| v.is_zero()))
                } else {
                    request
                        .source_slots
                        .iter()
                        .all(|&slot| witness[slot].values()[llen..size].iter().all(|v| v.is_zero()))
                }
            })
            .collect()
    };

    // 1. Compute exact integer multiplicities over ALL `2^n` cells in parallel.
    let multiplicities: Vec<Vec<u32>> = requests
        .par_iter()
        .enumerate()
        .map(|(req_idx, request)| {
            let table = request.config.table();
            let slots = &request.source_slots;
            let logical_len = request.config.logical_len();
            let const_pad = req_const_pad[req_idx];
            let (active_len, mult_factor, pad_count) = if let Some(ah) = half_dup_active {
                (ah, 2u32, (2 * (half_n - ah)) as u32)
            } else if const_pad {
                (logical_len, 1u32, (size - logical_len) as u32)
            } else {
                (size, 1u32, 0u32)
            };
            let mut counts = vec![0u32; table.len()];

            if let Some(Some(vl)) = virtual_linear.get(req_idx) {
                let slices: Vec<(F, WitnessCol<'_, F>)> = vl
                    .terms
                    .iter()
                    .map(|&(coeff, slot)| (coeff, witness_cols[slot]))
                    .collect();
                let can_small_lut = table.len() <= 2048
                    && table.iter().all(|row| {
                        let v: u128 = row[0].value().as_into();
                        v < 2048
                    });
                if can_small_lut {
                    let mut lut = [u16::MAX; 2048];
                    for (i, row) in table.iter().enumerate() {
                        let v: u128 = row[0].value().as_into();
                        lut[v as usize] = i as u16;
                    }
                    let mut pos_slices = Vec::new();
                    let mut neg_slices = Vec::new();
                    let mut gen_slices = Vec::new();
                    for &(coeff, sl) in &slices {
                        if coeff == F::one() {
                            pos_slices.push(sl);
                        } else if coeff == -F::one() {
                            neg_slices.push(sl);
                        } else {
                            gen_slices.push((coeff, sl));
                        }
                    }
                    for row in 0..active_len {
                        let mut acc = vl.constant;
                        for &sl in &pos_slices {
                            acc += sl.get_f(row, u8_lut_ref);
                        }
                        for &sl in &neg_slices {
                            acc -= sl.get_f(row, u8_lut_ref);
                        }
                        for &(coeff, sl) in &gen_slices {
                            acc += coeff * sl.get_f(row, u8_lut_ref);
                        }
                        let v: u128 = acc.canonicalized().value().as_into();
                        let idx = if v < 2048 { lut[v as usize] } else { u16::MAX };
                        if idx == u16::MAX {
                            return Err(error("mult-gkr virtual linear value outside public table"));
                        }
                        counts[idx as usize] += mult_factor;
                    }
                    if pad_count > 0 {
                        let pv: u128 = vl.constant.canonicalized().value().as_into();
                        let pidx = if pv < 2048 { lut[pv as usize] } else { u16::MAX };
                        if pidx == u16::MAX {
                            return Err(error("mult-gkr virtual padding value outside public table"));
                        }
                        counts[pidx as usize] += pad_count;
                    }
                } else {
                    let index: HashMap<F, usize> = table
                        .iter()
                        .enumerate()
                        .map(|(i, t)| (t[0].canonicalized(), i))
                        .collect();
                    for row in 0..active_len {
                        let mut acc = vl.constant;
                        for &(coeff, sl) in &slices {
                            acc += coeff * sl.get_f(row, u8_lut_ref);
                        }
                        let at = *index
                            .get(&acc.canonicalized())
                            .ok_or_else(|| error("mult-gkr virtual linear value outside public table"))?;
                        counts[at] += mult_factor;
                    }
                    if pad_count > 0 {
                        let at = *index
                            .get(&vl.constant.canonicalized())
                            .ok_or_else(|| error("mult-gkr virtual padding value outside public table"))?;
                        counts[at] += pad_count;
                    }
                }
                return Ok(counts);
            }

            let slices: Vec<WitnessCol<'_, F>> = slots.iter().map(|&s| witness_cols[s]).collect();
            let can_small_lut = !slots.is_empty()
                && slots.len() <= 3
                && table.len() <= 1024
                && table.iter().all(|row| {
                    let d0: u128 = row[0].value().as_into();
                    d0 < 256
                        && row[1..].iter().all(|x| {
                            let v: u128 = x.value().as_into();
                            v < 2
                        })
                });
            if can_small_lut {
                let lut_size = 256usize << (slots.len() - 1);
                let mut lut = vec![u16::MAX; lut_size];
                for (i, row) in table.iter().enumerate() {
                    let d0: u128 = row[0].value().as_into();
                    let mut key: usize = d0 as usize;
                    for (bit, x) in row[1..].iter().enumerate() {
                        let b: u128 = x.value().as_into();
                        key |= (b as usize) << (8 + bit);
                    }
                    lut[key] = i as u16;
                }
                match slots.len() {
                    1 => {
                        let s0 = slices[0];
                        for row in 0..active_len {
                            let d0 = s0.get_u128(row);
                            let idx = if d0 < 256 { lut[d0 as usize] } else { u16::MAX };
                            if idx == u16::MAX {
                                return Err(error("mult-gkr lookup witness outside public table"));
                            }
                            counts[idx as usize] += mult_factor;
                        }
                    }
                    2 => {
                        let s0 = slices[0];
                        let s1 = slices[1];
                        for row in 0..active_len {
                            let d0 = s0.get_u128(row);
                            let b1 = s1.get_u128(row);
                            let idx = if d0 < 256 && b1 < 2 {
                                lut[(d0 as usize) | ((b1 as usize) << 8)]
                            } else {
                                u16::MAX
                            };
                            if idx == u16::MAX {
                                return Err(error("mult-gkr lookup witness outside public table"));
                            }
                            counts[idx as usize] += mult_factor;
                        }
                    }
                    _ => {
                        let s0 = slices[0];
                        let s1 = slices[1];
                        let s2 = slices[2];
                        for row in 0..active_len {
                            let d0 = s0.get_u128(row);
                            let b1 = s1.get_u128(row);
                            let b2 = s2.get_u128(row);
                            let idx = if d0 < 256 && b1 < 2 && b2 < 2 {
                                lut[(d0 as usize) | ((b1 as usize) << 8) | ((b2 as usize) << 9)]
                            } else {
                                u16::MAX
                            };
                            if idx == u16::MAX {
                                return Err(error("mult-gkr lookup witness outside public table"));
                            }
                            counts[idx as usize] += mult_factor;
                        }
                    }
                }
                if pad_count > 0 {
                    let pidx = lut[0];
                    if pidx == u16::MAX {
                        return Err(error("mult-gkr zero padding tuple outside public table"));
                    }
                    counts[pidx as usize] += pad_count;
                }
            } else {
                let mut index = HashMap::with_capacity(table.len());
                for (i, tuple) in table.iter().enumerate() {
                    index.insert(
                        tuple.iter().map(|v| v.canonicalized()).collect::<Vec<_>>(),
                        i,
                    );
                }
                let mut tuple = Vec::with_capacity(slots.len());
                for row in 0..active_len {
                    tuple.clear();
                    for &s in &slices {
                        tuple.push(s.get_f(row, u8_lut_ref).canonicalized());
                    }
                    let at = *index
                        .get(&tuple)
                        .ok_or_else(|| error("mult-gkr lookup witness outside public table"))?;
                    counts[at] += mult_factor;
                }
                if pad_count > 0 {
                    let zero_tuple = vec![F::zero(); slots.len()];
                    let at = *index
                        .get(&zero_tuple)
                        .ok_or_else(|| error("mult-gkr zero padding tuple outside public table"))?;
                    counts[at] += pad_count;
                }
            }
            Ok(counts)
        })
        .collect::<Result<Vec<_>, Error>>()?;

    let mut child = child_mult::<F, EF>(parent, &multiplicities);
    let challenges = all_challenges(&mut child, requests);

    // 2. Build ONLY the active prefix `0..active_len` of `leaf_v` and `tree_v[1..=n-1]`,
    //    tracking the exact constant-padding power `pad_pows[layer][ci]` for the tail!
    //    When `half_dup_active` is `Some(ah)`, `leaf_v` and every `tree_v[k]` store ONLY
    //    the active prefix of the first half `0..half_k` (second half is an exact mirror).
    let leaf_active_lens: Vec<usize> = challenges
        .iter()
        .map(|(req_idx, _)| {
            if let Some(ah) = half_dup_active {
                ah
            } else if req_const_pad[*req_idx] {
                requests[*req_idx].config.logical_len()
            } else {
                size
            }
        })
        .collect();
    let leaf_pad_vals: Vec<EF> = challenges
        .iter()
        .map(|(req_idx, c)| {
            if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                c.r + c.powers[0] * vl.constant
            } else {
                c.r
            }
        })
        .collect();

    // Zero-allocation streaming leaf oracle (`430-648 MiB` `leaf_v` is NEVER materialized!).
    enum LeafKind<'a, F: Field, EF: Field> {
        VirtualLinear {
            constant: F,
            pos_slices: Vec<WitnessCol<'a, F>>,
            neg_slices: Vec<WitnessCol<'a, F>>,
            gen_terms: Vec<(F, WitnessCol<'a, F>)>,
            p0: EF,
            r: EF,
            z_lut: Box<[EF; 2048]>,
            u8_lut: &'a [F; 256],
        },
        Slots1 {
            s0: WitnessCol<'a, F>,
            p0: EF,
            r: EF,
            digit_lut: Box<[EF; 256]>,
            pair_lut: Option<Box<[EF]>>,
            u8_lut: &'a [F; 256],
        },
        Slots2 {
            s0: WitnessCol<'a, F>,
            s1: WitnessCol<'a, F>,
            p0: EF,
            p1: EF,
            r: EF,
            digit_lut: Box<[EF; 256]>,
            pair_lut: Option<Box<[EF]>>,
            u8_lut: &'a [F; 256],
        },
        Slots3 {
            s0: WitnessCol<'a, F>,
            s1: WitnessCol<'a, F>,
            s2: WitnessCol<'a, F>,
            p0: EF,
            p1: EF,
            p2: EF,
            r: EF,
            digit_lut: Box<[EF; 256]>,
            u8_lut: &'a [F; 256],
        },
        General {
            slices: Vec<WitnessCol<'a, F>>,
            powers: &'a [EF],
            r: EF,
            u8_lut: &'a [F; 256],
        },
    }
    impl<'a, F: PrimeField, EF: AbstractExtensionField<F>> LeafKind<'a, F, EF> {
        #[inline(always)]
        fn eval_virtual_base(
            constant: F,
            pos_slices: &[WitnessCol<'a, F>],
            neg_slices: &[WitnessCol<'a, F>],
            gen_terms: &[(F, WitnessCol<'a, F>)],
            j: usize,
            u8_lut: &[F; 256],
        ) -> F {
            let mut acc = constant;
            for &sl in pos_slices {
                acc += sl.get_f(j, u8_lut);
            }
            for &sl in neg_slices {
                acc -= sl.get_f(j, u8_lut);
            }
            for &(coeff, sl) in gen_terms {
                acc += coeff * sl.get_f(j, u8_lut);
            }
            acc
        }

        /// Small-Value Sum-Check (`refs/2026-587.pdf`) pairwise leaf product `eval(j0) * eval(j1)`
        /// using ZERO `EF*EF` multiplications for `Slots1`, `VirtualLinear`, and `Slots2`!
        #[inline(always)]
        fn eval_pair_prod(
            &self,
            j0: usize,
            j1: usize,
            r2: EF,
            rp0: EF,
            p02: EF,
            rp1: EF,
            p0p1: EF,
            p12: EF,
        ) -> EF {
            match self {
                LeafKind::VirtualLinear {
                    constant,
                    pos_slices,
                    neg_slices,
                    gen_terms,
                    u8_lut,
                    ..
                } => {
                    let x0 = Self::eval_virtual_base(
                        *constant, pos_slices, neg_slices, gen_terms, j0, u8_lut,
                    );
                    let x1 = Self::eval_virtual_base(
                        *constant, pos_slices, neg_slices, gen_terms, j1, u8_lut,
                    );
                    r2 + rp0 * (x0 + x1) + p02 * (x0 * x1)
                }
                LeafKind::Slots1 {
                    s0,
                    pair_lut,
                    u8_lut,
                    ..
                } => {
                    if let (Some(plut), WitnessCol::U8HalfDup(b)) = (pair_lut.as_deref(), *s0) {
                        let d0 = if j0 < b.len() { b[j0] as usize } else { 0 };
                        let d1 = if j1 < b.len() { b[j1] as usize } else { 0 };
                        return plut[(d0 << 8) | d1];
                    }
                    let x0 = s0.get_f(j0, u8_lut);
                    let x1 = s0.get_f(j1, u8_lut);
                    r2 + rp0 * (x0 + x1) + p02 * (x0 * x1)
                }
                LeafKind::Slots2 {
                    s0,
                    s1,
                    pair_lut,
                    u8_lut,
                    ..
                } => {
                    let (mut acc, x0, x1) =
                        if let (Some(plut), WitnessCol::U8HalfDup(b)) = (pair_lut.as_deref(), *s0) {
                            let d0 = if j0 < b.len() { b[j0] as usize } else { 0 };
                            let d1 = if j1 < b.len() { b[j1] as usize } else { 0 };
                            (plut[(d0 << 8) | d1], u8_lut[d0], u8_lut[d1])
                        } else {
                            let x0 = s0.get_f(j0, u8_lut);
                            let x1 = s0.get_f(j1, u8_lut);
                            (r2 + rp0 * (x0 + x1) + p02 * (x0 * x1), x0, x1)
                        };
                    let b0 = s1.get_f(j0, u8_lut);
                    let b1 = s1.get_f(j1, u8_lut);
                    if !b0.is_zero() {
                        let t = rp1 + p0p1 * x1;
                        acc += if b0 == F::one() { t } else { t * b0 };
                    }
                    if !b1.is_zero() {
                        let t = rp1 + p0p1 * x0;
                        acc += if b1 == F::one() { t } else { t * b1 };
                    }
                    if !b0.is_zero() && !b1.is_zero() {
                        acc += if b0 == F::one() && b1 == F::one() {
                            p12
                        } else {
                            p12 * (b0 * b1)
                        };
                    }
                    acc
                }
                _ => self.eval_at(j0) * self.eval_at(j1),
            }
        }

        #[inline(always)]
        fn small_coeffs(&self) -> (EF, EF, EF, EF, EF, EF) {
            match self {
                LeafKind::VirtualLinear { p0, r, .. } | LeafKind::Slots1 { p0, r, .. } => {
                    (*r * *r, *r * *p0, *p0 * *p0, EF::zero(), EF::zero(), EF::zero())
                }
                LeafKind::Slots2 { p0, p1, r, .. } => (
                    *r * *r,
                    *r * *p0,
                    *p0 * *p0,
                    *r * *p1,
                    *p0 * *p1,
                    *p1 * *p1,
                ),
                _ => (
                    EF::zero(),
                    EF::zero(),
                    EF::zero(),
                    EF::zero(),
                    EF::zero(),
                    EF::zero(),
                ),
            }
        }

        #[inline(always)]
        fn eval_at(&self, j: usize) -> EF {
            match self {
                LeafKind::VirtualLinear {
                    constant,
                    pos_slices,
                    neg_slices,
                    gen_terms,
                    p0,
                    r,
                    z_lut,
                    u8_lut,
                } => {
                    let acc = Self::eval_virtual_base(
                        *constant, pos_slices, neg_slices, gen_terms, j, u8_lut,
                    );
                    let val: u128 = acc.canonicalized().value().as_into();
                    if val < 2048 {
                        z_lut[val as usize]
                    } else {
                        *r + *p0 * acc
                    }
                }
                LeafKind::Slots1 { s0, p0, r, digit_lut, u8_lut, .. } => {
                    let d0 = s0.get_u128(j);
                    if d0 < 256 {
                        digit_lut[d0 as usize]
                    } else {
                        *r + *p0 * s0.get_f(j, u8_lut)
                    }
                }
                LeafKind::Slots2 { s0, s1, p0, p1, r, digit_lut, u8_lut, .. } => {
                    let d0 = s0.get_u128(j);
                    let b1 = s1.get_u128(j);
                    let mut acc = if d0 < 256 {
                        digit_lut[d0 as usize]
                    } else {
                        *r + *p0 * s0.get_f(j, u8_lut)
                    };
                    if b1 == 1 {
                        acc += *p1;
                    } else if b1 != 0 {
                        acc += *p1 * s1.get_f(j, u8_lut);
                    }
                    acc
                }
                LeafKind::Slots3 { s0, s1, s2, p0, p1, p2, r, digit_lut, u8_lut } => {
                    let d0 = s0.get_u128(j);
                    let b1 = s1.get_u128(j);
                    let b2 = s2.get_u128(j);
                    let mut acc = if d0 < 256 {
                        digit_lut[d0 as usize]
                    } else {
                        *r + *p0 * s0.get_f(j, u8_lut)
                    };
                    if b1 == 1 {
                        acc += *p1;
                    } else if b1 != 0 {
                        acc += *p1 * s1.get_f(j, u8_lut);
                    }
                    if b2 == 1 {
                        acc += *p2;
                    } else if b2 != 0 {
                        acc += *p2 * s2.get_f(j, u8_lut);
                    }
                    acc
                }
                LeafKind::General { slices, powers, r, u8_lut } => {
                    let mut acc = *r;
                    for (sl, &pw) in slices.iter().zip(*powers) {
                        acc += pw * sl.get_f(j, u8_lut);
                    }
                    acc
                }
            }
        }
    }
    let leaf_oracles: Vec<LeafKind<'_, F, EF>> = (0..count)
        .map(|ci| {
            let (req_idx, ref c) = challenges[ci];
            let powers = &c.powers;
            let r = c.r;
            if let Some(Some(vl)) = virtual_linear.get(req_idx) {
                let p0 = powers[0];
                let mut pos_slices = Vec::new();
                let mut neg_slices = Vec::new();
                let mut gen_terms = Vec::new();
                for &(coeff, slot) in &vl.terms {
                    let sl = witness_cols[slot];
                    if coeff == F::one() {
                        pos_slices.push(sl);
                    } else if coeff == -F::one() {
                        neg_slices.push(sl);
                    } else {
                        gen_terms.push((coeff, sl));
                    }
                }
                let mut z_lut = Box::new([EF::zero(); 2048]);
                let mut cur = r;
                for slot in z_lut.iter_mut() {
                    *slot = cur;
                    cur += p0;
                }
                return LeafKind::VirtualLinear {
                    constant: vl.constant,
                    pos_slices,
                    neg_slices,
                    gen_terms,
                    p0,
                    r,
                    z_lut,
                    u8_lut: u8_lut_ref,
                };
            }
            let slots = &requests[req_idx].source_slots;
            let slices: Vec<WitnessCol<'_, F>> = slots.iter().map(|&s| witness_cols[s]).collect();
            if !slots.is_empty() && slots.len() <= 3 {
                let p0 = powers[0];
                let mut digit_lut = Box::new([EF::zero(); 256]);
                let mut cur = r;
                for slot in digit_lut.iter_mut() {
                    *slot = cur;
                    cur += p0;
                }
                let pair_lut: Option<Box<[EF]>> = if slots.len() <= 2
                    && matches!(slices[0], WitnessCol::U8HalfDup(_))
                    && leaf_active_lens[ci] >= 65536
                {
                    let mut lut = vec![EF::zero(); 65536];
                    for d0 in 0..256usize {
                        let v0 = digit_lut[d0];
                        let row = &mut lut[d0 * 256..(d0 + 1) * 256];
                        for d1 in 0..256usize {
                            row[d1] = v0 * digit_lut[d1];
                        }
                    }
                    Some(lut.into_boxed_slice())
                } else {
                    None
                };
                match slots.len() {
                    1 => LeafKind::Slots1 {
                        s0: slices[0],
                        p0,
                        r,
                        digit_lut,
                        pair_lut,
                        u8_lut: u8_lut_ref,
                    },
                    2 => LeafKind::Slots2 {
                        s0: slices[0],
                        s1: slices[1],
                        p0,
                        p1: powers[1],
                        r,
                        digit_lut,
                        pair_lut,
                        u8_lut: u8_lut_ref,
                    },
                    _ => LeafKind::Slots3 {
                        s0: slices[0],
                        s1: slices[1],
                        s2: slices[2],
                        p0,
                        p1: powers[1],
                        p2: powers[2],
                        r,
                        digit_lut,
                        u8_lut: u8_lut_ref,
                    },
                }
            } else {
                LeafKind::General {
                    slices,
                    powers,
                    r,
                    u8_lut: u8_lut_ref,
                }
            }
        })
        .collect();

    let leaf_small_coeffs: Vec<(EF, EF, EF, EF, EF, EF)> =
        leaf_oracles.iter().map(|lo| lo.small_coeffs()).collect();
    let stream_penultimate = n >= 3;
    let est_nm2_elems: usize = leaf_active_lens.iter().map(|&l| l.div_ceil(4)).sum();
    let est_nm2_bytes = est_nm2_elems.saturating_mul(std::mem::size_of::<EF>());
    let stream_nm2 = n >= 4 && est_nm2_bytes >= 12 * 1024 * 1024 * 1024;

    // `tree_v[layer][ci]` holds active prefix `0..active_k` for `layer in 1..n`.
    // When `stream_penultimate` (`n >= 3`), `tree_v[n - 1]` is NEVER materialized; when
    // `stream_nm2` (`n >= 4` and `tree_v[n - 2] >= 12 GiB`, e.g., `K=128 E5`, `K=256`, `K=512`),
    // `tree_v[n - 2]` is ALSO skipped (`-50%` peak `tree_v` RAM: `-17 GiB` at `K=128 E5`,
    // `-20.6 GiB` at `K=256 E3`, `-34.4 GiB` at `K=256 E5`, `-41.2 GiB` at `K=512 E3`!).
    let mut tree_v: Vec<Vec<Vec<EF>>> = vec![Vec::new(); n];
    let mut pad_pows: Vec<Vec<EF>> = vec![Vec::new(); n + 1];
    pad_pows[n] = leaf_pad_vals;
    let leaf_v: Vec<Vec<EF>> = if n == 1 {
        (0..count)
            .into_par_iter()
            .map(|ci| (0..leaf_active_lens[ci]).map(|j| leaf_oracles[ci].eval_at(j)).collect())
            .collect()
    } else {
        Vec::new()
    };

    if n >= 2 {
        let child_pads_n = &pad_pows[n];
        let next_pads_n: Vec<EF> = child_pads_n.iter().map(|&p| p * p).collect();
        pad_pows[n - 1] = next_pads_n;

        let build_top_from = if stream_nm2 {
            let child_pads_nm1 = &pad_pows[n - 1];
            let next_pads_nm2: Vec<EF> = child_pads_nm1.iter().map(|&p| p * p).collect();
            let next_pads_nm3: Vec<EF> = next_pads_nm2.iter().map(|&p| p * p).collect();
            let v_n_minus_3: Vec<Vec<EF>> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let lo = &leaf_oracles[ci];
                    let (r2, rp0, p02, rp1, p0p1, p12) = leaf_small_coeffs[ci];
                    let alen = leaf_active_lens[ci];
                    let lpad = pad_pows[n][ci];
                    let ppad = child_pads_nm1[ci];
                    let qpad = next_pads_nm2[ci];
                    let active_nm1 = alen.div_ceil(2);
                    let active_nm2 = active_nm1.div_ceil(2);
                    let active_nm3 = active_nm2.div_ceil(2);
                    let eval_pair = |p: usize| -> EF {
                        if 2 * p + 1 < alen {
                            lo.eval_pair_prod(2 * p, 2 * p + 1, r2, rp0, p02, rp1, p0p1, p12)
                        } else if 2 * p < alen {
                            lo.eval_at(2 * p) * lpad
                        } else {
                            ppad
                        }
                    };
                    let eval_quad = |q: usize| -> EF {
                        if 2 * q >= active_nm1 {
                            qpad
                        } else {
                            eval_pair(2 * q) * eval_pair(2 * q + 1)
                        }
                    };
                    let eval_oct = |x: usize| -> EF { eval_quad(2 * x) * eval_quad(2 * x + 1) };
                    if active_nm3 >= 8192 {
                        (0..active_nm3)
                            .into_par_iter()
                            .with_min_len(4096)
                            .map(eval_oct)
                            .collect()
                    } else {
                        (0..active_nm3).map(eval_oct).collect()
                    }
                })
                .collect();
            pad_pows[n - 2] = next_pads_nm2;
            pad_pows[n - 3] = next_pads_nm3;
            tree_v[n - 3] = v_n_minus_3;
            n - 3
        } else if stream_penultimate {
            let child_pads_nm1 = &pad_pows[n - 1];
            let next_pads_nm2: Vec<EF> = child_pads_nm1.iter().map(|&p| p * p).collect();
            let v_n_minus_2: Vec<Vec<EF>> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let lo = &leaf_oracles[ci];
                    let (r2, rp0, p02, rp1, p0p1, p12) = leaf_small_coeffs[ci];
                    let alen = leaf_active_lens[ci];
                    let lpad = pad_pows[n][ci];
                    let ppad = child_pads_nm1[ci];
                    let active_nm1 = alen.div_ceil(2);
                    let active_nm2 = active_nm1.div_ceil(2);
                    let eval_pair = |p: usize| -> EF {
                        if 2 * p + 1 < alen {
                            lo.eval_pair_prod(2 * p, 2 * p + 1, r2, rp0, p02, rp1, p0p1, p12)
                        } else if 2 * p < alen {
                            lo.eval_at(2 * p) * lpad
                        } else {
                            ppad
                        }
                    };
                    let eval_quad = |x: usize| -> EF { eval_pair(2 * x) * eval_pair(2 * x + 1) };
                    if active_nm2 >= 8192 {
                        (0..active_nm2)
                            .into_par_iter()
                            .with_min_len(4096)
                            .map(eval_quad)
                            .collect()
                    } else {
                        (0..active_nm2).map(eval_quad).collect()
                    }
                })
                .collect();
            pad_pows[n - 2] = next_pads_nm2;
            tree_v[n - 2] = v_n_minus_2;
            n - 2
        } else {
            let v_n_minus_1: Vec<Vec<EF>> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let lo = &leaf_oracles[ci];
                    let (r2, rp0, p02, rp1, p0p1, p12) = leaf_small_coeffs[ci];
                    let alen = leaf_active_lens[ci];
                    let cpad = pad_pows[n][ci];
                    let active_k = alen.div_ceil(2);
                    let full_pairs = alen / 2;
                    let eval_one = |x: usize| -> EF {
                        if x < full_pairs {
                            lo.eval_pair_prod(2 * x, 2 * x + 1, r2, rp0, p02, rp1, p0p1, p12)
                        } else {
                            lo.eval_at(2 * full_pairs) * cpad
                        }
                    };
                    if active_k >= 8192 {
                        (0..active_k)
                            .into_par_iter()
                            .with_min_len(4096)
                            .map(eval_one)
                            .collect()
                    } else {
                        (0..active_k).map(eval_one).collect()
                    }
                })
                .collect();
            tree_v[n - 1] = v_n_minus_1;
            n - 1
        };

        for layer in (1..build_top_from).rev() {
            let child_pads = &pad_pows[layer + 1];
            let next_pads: Vec<EF> = child_pads.iter().map(|&p| p * p).collect();
            let v_cur: Vec<Vec<EF>> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let cv = &tree_v[layer + 1][ci];
                    let cpad = child_pads[ci];
                    let active_k = cv.len().div_ceil(2);
                    let full_pairs = cv.len() / 2;
                    let eval_one = |x: usize| -> EF {
                        if x < full_pairs {
                            cv[2 * x] * cv[2 * x + 1]
                        } else {
                            cv[2 * full_pairs] * cpad
                        }
                    };
                    if active_k >= 8192 {
                        (0..active_k)
                            .into_par_iter()
                            .with_min_len(4096)
                            .map(eval_one)
                            .collect()
                    } else {
                        (0..active_k).map(eval_one).collect()
                    }
                })
                .collect();
            pad_pows[layer] = next_pads;
            tree_v[layer] = v_cur;
        }
    }
    statistics.preparation += timer.elapsed();

    let timer = std::time::Instant::now();
    // 3. Layer 0 -> 1 top check.
    let top_evals: Vec<[EF; 2]> = (0..count)
        .map(|ci| {
            let v1: &[EF] = if n == 1 { &leaf_v[ci] } else { &tree_v[1][ci] };
            let p1 = pad_pows[1][ci];
            let e0 = if v1.is_empty() { p1 } else { v1[0] };
            let e1 = if half_dup_active.is_some() {
                e0
            } else if v1.len() < 2 {
                p1
            } else {
                v1[1]
            };
            [e0, e1]
        })
        .collect();

    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let [v0, v1] = top_evals[ci];
        let expected_prod = table_product::<F, EF>(
            c,
            requests[*req_idx].config.table(),
            &multiplicities[*req_idx],
        );
        if v0 * v1 != expected_prod {
            return Err(error("mult-gkr top product mismatch"));
        }
    }
    child.append_message(b"Mult-GKR top evals v1", &top_evals);
    let mu0: EF = child.get_challenge(b"Mult-GKR layer fold mu");
    let one_minus_mu0 = EF::one() - mu0;
    let mut cur_r: Vec<EF> = vec![mu0];
    let mut cur_v_claims: Vec<EF> = top_evals
        .iter()
        .map(|&[v0, v1]| one_minus_mu0 * v0 + mu0 * v1)
        .collect();

    let mut layers = Vec::with_capacity(n.saturating_sub(1));
    let mut all_rhos: Vec<Vec<EF>> = Vec::with_capacity(n.saturating_sub(1));
    let zk_rho: Option<EF> = if let Some((_, mask_sums, mask_root)) = zk_cfg {
        child.append_message(b"Mult-GKR HyperPlonk ZK mask root v1", &(mask_root, mask_sums));
        Some(child.get_challenge(b"Mult-GKR HyperPlonk ZK mask rho"))
    } else {
        None
    };

    // 4. Layers k = 1 .. n - 1: batched `eq`-tensor factored degree-3 sumchecks
    //    over `v_0(x) * v_1(x)` with constant-padding tail shortcut!
    //    Grow flat cache-contiguous ping-pong `[v0, v1]` pair buffers lazily on demand
    //    AFTER freeing consumed `tree_v[layer]` layers so peak RSS stays bounded by `tree_v`.
    let mut flat_cur_pairs: Vec<[EF; 2]> = Vec::new();
    let mut flat_next_pairs: Vec<[EF; 2]> = Vec::new();

    for layer in 1..n {
        let is_leaf_layer = layer + 1 == n;
        let is_penultimate_stream = stream_penultimate && layer + 2 == n;
        let is_nm2_stream = stream_nm2 && layer + 3 == n;
        let is_virtual_child = is_penultimate_stream || is_nm2_stream;
        let (tree_up_to_layer, tree_after_layer) = tree_v.split_at_mut(layer + 1);
        let child_tree_layer: &[Vec<EF>] = if is_leaf_layer || is_virtual_child {
            &[]
        } else {
            &tree_after_layer[0]
        };
        let batch_alpha: EF = child.get_challenge(b"Mult-GKR layer batch alpha");
        let fold_alpha = !batch_alpha.is_zero();
        let mut alphas = Vec::with_capacity(count);
        let mut cur_a = EF::one();
        let mut claim = EF::zero();
        for ci in 0..count {
            alphas.push(cur_a);
            claim += cur_a * cur_v_claims[ci];
            cur_a *= batch_alpha;
        }

        let is_half_dup = half_dup_active.is_some();
        let main_rounds = if is_half_dup { layer - 1 } else { layer };
        let eq_tables = if main_rounds == 0 {
            Vec::new()
        } else if is_half_dup {
            build_suffix_eq_tables(&cur_r[..layer - 1])
        } else {
            build_suffix_eq_tables(&cur_r)
        };
        let mut eq_prefix = EF::one();
        let mut sumcheck = Vec::with_capacity(layer);
        let mut rhos = Vec::with_capacity(layer);

        let (mut mask_prefix, mut mask_suffix) = if let Some((masks, _, _)) = zk_cfg {
            let mk = &masks[layer - 1];
            let s = mk
                .terms
                .iter()
                .fold(EF::zero(), |acc, &[a, b, d]| acc + a + b + d);
            (mk.c0, s)
        } else {
            (EF::zero(), EF::zero())
        };
        let mut masked_claim = if let (Some((_, mask_sums, _)), Some(zrho)) = (zk_cfg, zk_rho) {
            claim + zrho * mask_sums[layer - 1]
        } else {
            claim
        };

        let child_pads = &pad_pows[layer + 1];
        let leaf_pads = &pad_pows[n];
        let nm1_pads = &pad_pows[n - 1];
        let eval_penult_at_nm1 = |ci: usize, idx: usize| -> EF {
            let l_alen = leaf_active_lens[ci];
            if 2 * idx + 1 < l_alen {
                let (r2, rp0, p02, rp1, p0p1, p12) = leaf_small_coeffs[ci];
                leaf_oracles[ci].eval_pair_prod(2 * idx, 2 * idx + 1, r2, rp0, p02, rp1, p0p1, p12)
            } else if 2 * idx < l_alen {
                leaf_oracles[ci].eval_at(2 * idx) * leaf_pads[ci]
            } else {
                nm1_pads[ci]
            }
        };
        let eval_penult = |ci: usize, idx: usize| -> EF {
            if is_nm2_stream {
                let active_nm1 = leaf_active_lens[ci].div_ceil(2);
                if 2 * idx >= active_nm1 {
                    child_pads[ci]
                } else {
                    eval_penult_at_nm1(ci, 2 * idx) * eval_penult_at_nm1(ci, 2 * idx + 1)
                }
            } else {
                eval_penult_at_nm1(ci, idx)
            }
        };
        let child_len = |ci: usize| -> usize {
            if is_leaf_layer {
                leaf_active_lens[ci]
            } else if is_penultimate_stream {
                leaf_active_lens[ci].div_ceil(2)
            } else if is_nm2_stream {
                leaf_active_lens[ci].div_ceil(4)
            } else {
                child_tree_layer[ci].len()
            }
        };

        let child_evals: Vec<[EF; 2]> = if main_rounds == 0 {
            // `is_half_dup && layer == 1`: second half equals first half, so `dv0 = dv1 = 0`.
            let r_j0 = cur_r[0];
            let l0_0 = eq_prefix * (EF::one() - r_j0);
            let l1_at_1_0 = eq_prefix * r_j0;
            let l1_0 = l1_at_1_0 - l0_0;
            let mut a0_0 = EF::zero();
            let mut evals = Vec::with_capacity(count);
            for ci in 0..count {
                let pad = child_pads[ci];
                let len = child_len(ci);
                let (e0, e1) = if is_leaf_layer {
                    let lo = &leaf_oracles[ci];
                    (
                        if len > 0 { lo.eval_at(0) } else { pad },
                        if len > 1 { lo.eval_at(1) } else { pad },
                    )
                } else if is_virtual_child {
                    (eval_penult(ci, 0), eval_penult(ci, 1))
                } else {
                    let cv = &child_tree_layer[ci];
                    (
                        cv.first().copied().unwrap_or(pad),
                        cv.get(1).copied().unwrap_or(pad),
                    )
                };
                a0_0 += alphas[ci] * (e0 * e1);
                evals.push([e0, e1]);
            }
            let poly0 = CubicPoly {
                c0: l0_0 * a0_0,
                c1: l1_0 * a0_0,
                c2: EF::zero(),
                c3: EF::zero(),
            };
            debug_assert_eq!(poly0.boolean_sum(), claim);
            let emitted0 = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                let mk = &masks[layer - 1];
                let [ma, mb, md] = mk.terms[0];
                mask_suffix -= ma + mb + md;
                let mp = mk.round_poly(0, mask_prefix, mask_suffix);
                CubicPoly {
                    c0: poly0.c0 + zrho * mp.c0,
                    c1: poly0.c1 + zrho * mp.c1,
                    c2: poly0.c2 + zrho * mp.c2,
                    c3: poly0.c3 + zrho * mp.c3,
                }
            } else {
                poly0.clone()
            };
            debug_assert_eq!(emitted0.boolean_sum(), masked_claim);
            child.append_message(
                b"Mult-GKR sumcheck poly v1",
                &(layer as u64, 0u64, &emitted0),
            );
            let rho0: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
            let _ = poly0.eval(rho0);
            let _ = emitted0.eval(rho0);
            sumcheck.push(emitted0);
            rhos.push(rho0);
            evals
        } else {
        let half0 = 1usize << (main_rounds - 1);
        let tail_eq0 = &eq_tables[main_rounds - 1];
        let r_j0 = cur_r[0];
        let l0_0 = eq_prefix * (EF::one() - r_j0);
        let l1_at_1_0 = eq_prefix * r_j0;
        let need_g1_0 = l1_at_1_0.is_zero();

        let active_b0_per_ci: Vec<usize> = (0..count)
            .map(|ci| child_len(ci).div_ceil(4).min(half0))
            .collect();
        let max_active_b0 = active_b0_per_ci.iter().copied().max().unwrap_or(0);
        let uniform_b0 = active_b0_per_ci
            .first()
            .copied()
            .filter(|&first| active_b0_per_ci.iter().all(|&b| b == first));
        let shared_pad_eq_sum0: Option<EF> = uniform_b0.map(|b0| {
            if b0 >= half0 {
                EF::zero()
            } else if half0 - b0 >= 8192 {
                tail_eq0[b0..half0]
                    .par_iter()
                    .copied()
                    .reduce(EF::zero, |a, b| a + b)
            } else {
                tail_eq0[b0..half0]
                    .iter()
                    .copied()
                    .fold(EF::zero(), |a, b| a + b)
            }
        });

        let chunk_b = 4096usize;
        let eval_ci_r0 = |ci: usize, start: usize, end: usize| -> (EF, EF, EF) {
            let pad = child_pads[ci];
            let active_b0 = active_b0_per_ci[ci];
            let end_clamped = end.min(active_b0);
            if start >= end_clamped {
                return (EF::zero(), EF::zero(), EF::zero());
            }
            let alen = child_len(ci);
            let full_b0 = (alen / 4).min(end_clamped);
            let mut s0 = EF::zero();
            let mut s1 = EF::zero();
            let mut sinf = EF::zero();
            if is_leaf_layer {
                let lo = &leaf_oracles[ci];
                let parent_layer = &tree_up_to_layer[layer];
                let parent_v = if ci < parent_layer.len() {
                    Some(parent_layer[ci].as_slice())
                } else {
                    None
                };
                if start < full_b0 {
                    // Parent-Reuse (`s0`/`s1` read directly from `tree_v[layer]`, ZERO `EF*EF` muls!)
                    // + Small-Value Sum-Check (`refs/2026-587.pdf`) base-field accumulation for `dv0 * dv1`!
                    if let Some(pv) = parent_v {
                        let w_slice = &tail_eq0[start..full_b0];
                        s0 += EF::dot_ext_stride2(w_slice, &pv[2 * start..2 * full_b0]);
                        if need_g1_0 {
                            s1 += EF::dot_ext_stride2(w_slice, &pv[2 * start + 1..2 * full_b0]);
                        }
                        match lo {
                            LeafKind::Slots1 {
                                s0: sl0,
                                p0,
                                u8_lut,
                                ..
                            } => {
                                let mut prod_buf = [F::zero(); 256];
                                let mut acc00 = EF::zero();
                                let mut b0 = start;
                                while b0 < full_b0 {
                                    let len = (full_b0 - b0).min(256);
                                    for i in 0..len {
                                        let base = 4 * (b0 + i);
                                        prod_buf[i] = (sl0.get_f(base + 2, u8_lut)
                                            - sl0.get_f(base, u8_lut))
                                            * (sl0.get_f(base + 3, u8_lut)
                                                - sl0.get_f(base + 1, u8_lut));
                                    }
                                    acc00 += EF::dot_base(&tail_eq0[b0..b0 + len], &prod_buf[..len]);
                                    b0 += len;
                                }
                                sinf += (*p0 * *p0) * acc00;
                            }
                            LeafKind::VirtualLinear {
                                constant,
                                pos_slices,
                                neg_slices,
                                gen_terms,
                                p0,
                                u8_lut,
                                ..
                            } => {
                                let mut prod_buf = [F::zero(); 256];
                                let mut acc00 = EF::zero();
                                let mut b0 = start;
                                while b0 < full_b0 {
                                    let len = (full_b0 - b0).min(256);
                                    for i in 0..len {
                                        let base = 4 * (b0 + i);
                                        let dx0 = LeafKind::<F, EF>::eval_virtual_base(
                                            *constant,
                                            pos_slices,
                                            neg_slices,
                                            gen_terms,
                                            base + 2,
                                            u8_lut,
                                        ) - LeafKind::<F, EF>::eval_virtual_base(
                                            *constant,
                                            pos_slices,
                                            neg_slices,
                                            gen_terms,
                                            base,
                                            u8_lut,
                                        );
                                        let dx1 = LeafKind::<F, EF>::eval_virtual_base(
                                            *constant,
                                            pos_slices,
                                            neg_slices,
                                            gen_terms,
                                            base + 3,
                                            u8_lut,
                                        ) - LeafKind::<F, EF>::eval_virtual_base(
                                            *constant,
                                            pos_slices,
                                            neg_slices,
                                            gen_terms,
                                            base + 1,
                                            u8_lut,
                                        );
                                        prod_buf[i] = dx0 * dx1;
                                    }
                                    acc00 += EF::dot_base(&tail_eq0[b0..b0 + len], &prod_buf[..len]);
                                    b0 += len;
                                }
                                sinf += (*p0 * *p0) * acc00;
                            }
                            LeafKind::Slots2 {
                                s0: sl0,
                                s1: sl1,
                                p0,
                                p1,
                                u8_lut,
                                ..
                            } => {
                                let mut prod00_buf = [F::zero(); 256];
                                let mut acc00 = EF::zero();
                                let mut acc01 = EF::zero();
                                let mut acc11 = EF::zero();
                                let mut b0 = start;
                                while b0 < full_b0 {
                                    let len = (full_b0 - b0).min(256);
                                    for i in 0..len {
                                        let b = b0 + i;
                                        let base = 4 * b;
                                        let dx0 = sl0.get_f(base + 2, u8_lut)
                                            - sl0.get_f(base, u8_lut);
                                        let dx1 = sl0.get_f(base + 3, u8_lut)
                                            - sl0.get_f(base + 1, u8_lut);
                                        prod00_buf[i] = dx0 * dx1;
                                        let s1_0 = sl1.get_f(base, u8_lut);
                                        let s1_1 = sl1.get_f(base + 1, u8_lut);
                                        let s1_2 = sl1.get_f(base + 2, u8_lut);
                                        let s1_3 = sl1.get_f(base + 3, u8_lut);
                                        if s1_2 != s1_0 || s1_3 != s1_1 {
                                            let w = tail_eq0[b];
                                            let db0 = s1_2 - s1_0;
                                            let db1 = s1_3 - s1_1;
                                            let cross = dx0 * db1 + db0 * dx1;
                                            if !cross.is_zero() {
                                                acc01 += w * cross;
                                            }
                                            if !db0.is_zero() && !db1.is_zero() {
                                                acc11 += w * (db0 * db1);
                                            }
                                        }
                                    }
                                    acc00 += EF::dot_base(&tail_eq0[b0..b0 + len], &prod00_buf[..len]);
                                    b0 += len;
                                }
                                sinf += (*p0 * *p0) * acc00
                                    + (*p0 * *p1) * acc01
                                    + (*p1 * *p1) * acc11;
                            }
                            _ => {
                                for b in start..full_b0 {
                                    let w = tail_eq0[b];
                                    let dv0 = lo.eval_at(4 * b + 2) - lo.eval_at(4 * b);
                                    let dv1 = lo.eval_at(4 * b + 3) - lo.eval_at(4 * b + 1);
                                    sinf += w * (dv0 * dv1);
                                }
                            }
                        }
                    } else {
                        let (r2, rp0, p02, rp1, p0p1, p12) = leaf_small_coeffs[ci];
                        for b in start..full_b0 {
                            let w = tail_eq0[b];
                            let p0 = lo.eval_pair_prod(4 * b, 4 * b + 1, r2, rp0, p02, rp1, p0p1, p12);
                            let v0_0 = lo.eval_at(4 * b);
                            let v1_0 = lo.eval_at(4 * b + 1);
                            let v0_1 = lo.eval_at(4 * b + 2);
                            let v1_1 = lo.eval_at(4 * b + 3);
                            let dv0 = v0_1 - v0_0;
                            let dv1 = v1_1 - v1_0;
                            s0 += w * p0;
                            sinf += w * (dv0 * dv1);
                            if need_g1_0 {
                                s1 += w * lo.eval_pair_prod(
                                    4 * b + 2,
                                    4 * b + 3,
                                    r2,
                                    rp0,
                                    p02,
                                    rp1,
                                    p0p1,
                                    p12,
                                );
                            }
                        }
                    }
                }
                for b in start.max(full_b0)..end_clamped {
                    let w = tail_eq0[b];
                    let get = |idx: usize| if idx < alen { lo.eval_at(idx) } else { pad };
                    let v0_0 = get(4 * b);
                    let v1_0 = get(4 * b + 1);
                    let v0_1 = get(4 * b + 2);
                    let v1_1 = get(4 * b + 3);
                    let dv0 = v0_1 - v0_0;
                    let dv1 = v1_1 - v1_0;
                    s0 += w * (v0_0 * v1_0);
                    sinf += w * (dv0 * dv1);
                    if need_g1_0 {
                        s1 += w * (v0_1 * v1_1);
                    }
                }
            } else if is_virtual_child {
                let parent_layer = &tree_up_to_layer[layer];
                let parent_v = if ci < parent_layer.len() {
                    Some(parent_layer[ci].as_slice())
                } else {
                    None
                };
                if start < full_b0 {
                    if let Some(pv) = parent_v {
                        let w_slice = &tail_eq0[start..full_b0];
                        s0 += EF::dot_ext_stride2(w_slice, &pv[2 * start..2 * full_b0]);
                        if need_g1_0 {
                            s1 += EF::dot_ext_stride2(w_slice, &pv[2 * start + 1..2 * full_b0]);
                        }
                        for b in start..full_b0 {
                            let w = tail_eq0[b];
                            let v0_0 = eval_penult(ci, 4 * b);
                            let v1_0 = eval_penult(ci, 4 * b + 1);
                            let v0_1 = eval_penult(ci, 4 * b + 2);
                            let v1_1 = eval_penult(ci, 4 * b + 3);
                            let dv0 = v0_1 - v0_0;
                            let dv1 = v1_1 - v1_0;
                            sinf += w * (dv0 * dv1);
                        }
                    } else {
                        for b in start..full_b0 {
                            let w = tail_eq0[b];
                            let v0_0 = eval_penult(ci, 4 * b);
                            let v1_0 = eval_penult(ci, 4 * b + 1);
                            let v0_1 = eval_penult(ci, 4 * b + 2);
                            let v1_1 = eval_penult(ci, 4 * b + 3);
                            let dv0 = v0_1 - v0_0;
                            let dv1 = v1_1 - v1_0;
                            s0 += w * (v0_0 * v1_0);
                            sinf += w * (dv0 * dv1);
                            if need_g1_0 {
                                s1 += w * (v0_1 * v1_1);
                            }
                        }
                    }
                }
                for b in start.max(full_b0)..end_clamped {
                    let w = tail_eq0[b];
                    let v0_0 = eval_penult(ci, 4 * b);
                    let v1_0 = eval_penult(ci, 4 * b + 1);
                    let v0_1 = eval_penult(ci, 4 * b + 2);
                    let v1_1 = eval_penult(ci, 4 * b + 3);
                    let dv0 = v0_1 - v0_0;
                    let dv1 = v1_1 - v1_0;
                    s0 += w * (v0_0 * v1_0);
                    sinf += w * (dv0 * dv1);
                    if need_g1_0 {
                        s1 += w * (v0_1 * v1_1);
                    }
                }
            } else {
                let cv = &child_tree_layer[ci];
                let parent_layer = &tree_up_to_layer[layer];
                let parent_v = if ci < parent_layer.len() {
                    Some(parent_layer[ci].as_slice())
                } else {
                    None
                };
                if start < full_b0 {
                    if let Some(pv) = parent_v {
                        let w_slice = &tail_eq0[start..full_b0];
                        s0 += EF::dot_ext_stride2(w_slice, &pv[2 * start..2 * full_b0]);
                        sinf += EF::dot_ext_quad_diff(w_slice, &cv[4 * start..4 * full_b0]);
                        if need_g1_0 {
                            s1 += EF::dot_ext_stride2(w_slice, &pv[2 * start + 1..2 * full_b0]);
                        }
                    } else {
                        for b in start..full_b0 {
                            let w = tail_eq0[b];
                            let v0_0 = cv[4 * b];
                            let v1_0 = cv[4 * b + 1];
                            let v0_1 = cv[4 * b + 2];
                            let v1_1 = cv[4 * b + 3];
                            let dv0 = v0_1 - v0_0;
                            let dv1 = v1_1 - v1_0;
                            s0 += w * (v0_0 * v1_0);
                            sinf += w * (dv0 * dv1);
                            if need_g1_0 {
                                s1 += w * (v0_1 * v1_1);
                            }
                        }
                    }
                }
                for b in start.max(full_b0)..end_clamped {
                    let w = tail_eq0[b];
                    let get = |idx: usize| if idx < cv.len() { cv[idx] } else { pad };
                    let v0_0 = get(4 * b);
                    let v1_0 = get(4 * b + 1);
                    let v0_1 = get(4 * b + 2);
                    let v1_1 = get(4 * b + 3);
                    let dv0 = v0_1 - v0_0;
                    let dv1 = v1_1 - v1_0;
                    s0 += w * (v0_0 * v1_0);
                    sinf += w * (dv0 * dv1);
                    if need_g1_0 {
                        s1 += w * (v0_1 * v1_1);
                    }
                }
            }
            let alpha = alphas[ci];
            (
                alpha * s0,
                if need_g1_0 { alpha * s1 } else { EF::zero() },
                alpha * sinf,
            )
        };

        let num_chunks0 = max_active_b0.div_ceil(chunk_b).max(1);
        let (mut g0_0, mut g1_fallback_0, a2_0) = if count * max_active_b0 >= 2048 {
            (0..count * num_chunks0)
                .into_par_iter()
                .map(|task| {
                    let ci = task / num_chunks0;
                    let ch = task % num_chunks0;
                    let start = ch * chunk_b;
                    let end = (start + chunk_b).min(max_active_b0);
                    eval_ci_r0(ci, start, end)
                })
                .reduce(
                    || (EF::zero(), EF::zero(), EF::zero()),
                    |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                )
        } else {
            (0..count).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ci| {
                let v = eval_ci_r0(ci, 0, active_b0_per_ci[ci]);
                (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
            })
        };
        // `tree_v[layer]` was only needed for Parent-Reuse in Round 0 of `layer`; free it
        // in parallel BEFORE allocating/growing Round-0 folding buffers!
        {
            let dead_parent = std::mem::take(&mut tree_up_to_layer[layer]);
            if dead_parent.first().map_or(0, Vec::len) >= 4096 {
                dead_parent.into_par_iter().for_each(drop);
            }
        }

        // Add exact constant-padding tail contribution `sum_ci alpha[ci] * pad^2 * sum_{b >= active_b0} tail_eq0[b]`.
        for ci in 0..count {
            let b0 = active_b0_per_ci[ci];
            if b0 < half0 {
                let eq_sum = shared_pad_eq_sum0.unwrap_or_else(|| {
                    tail_eq0[b0..half0]
                        .iter()
                        .copied()
                        .fold(EF::zero(), |a, b| a + b)
                });
                let pad = child_pads[ci];
                let contrib = alphas[ci] * (pad * pad) * eq_sum;
                g0_0 += contrib;
                if need_g1_0 {
                    g1_fallback_0 += contrib;
                }
            }
        }

        let a0_0 = g0_0;
        let g1_0 = if need_g1_0 {
            g1_fallback_0
        } else {
            (claim - l0_0 * a0_0) * l1_at_1_0.inv()
        };
        let a1_0 = g1_0 - a0_0 - a2_0;
        let l1_0 = l1_at_1_0 - l0_0;
        let poly0 = CubicPoly {
            c0: l0_0 * a0_0,
            c1: l0_0 * a1_0 + l1_0 * a0_0,
            c2: l0_0 * a2_0 + l1_0 * a1_0,
            c3: l1_0 * a2_0,
        };
        debug_assert_eq!(poly0.boolean_sum(), claim);
        let emitted0 = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
            let mk = &masks[layer - 1];
            let [ma, mb, md] = mk.terms[0];
            mask_suffix -= ma + mb + md;
            let mp = mk.round_poly(0, mask_prefix, mask_suffix);
            CubicPoly {
                c0: poly0.c0 + zrho * mp.c0,
                c1: poly0.c1 + zrho * mp.c1,
                c2: poly0.c2 + zrho * mp.c2,
                c3: poly0.c3 + zrho * mp.c3,
            }
        } else {
            poly0.clone()
        };
        debug_assert_eq!(emitted0.boolean_sum(), masked_claim);

        child.append_message(
            b"Mult-GKR sumcheck poly v1",
            &(layer as u64, 0u64, &emitted0),
        );
        let rho0: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
        claim = poly0.eval(rho0);
        masked_claim = emitted0.eval(rho0);
        if let Some((masks, _, _)) = zk_cfg {
            let [ma, mb, md] = masks[layer - 1].terms[0];
            mask_prefix += rho0 * (ma + rho0 * (mb + rho0 * md));
        }
        eq_prefix *= eq_scalar(r_j0, rho0);
        sumcheck.push(emitted0);
        rhos.push(rho0);

        // Fold round 0 into compact working buffers of length ONLY `active_b0_per_ci[ci]`,
        // folding `alphas[ci]` into `v0_out` so ALL remaining rounds `1..main_rounds`
        // multiply by `tail_eq[b]` ONCE per `b` instead of `count` times!
        let v0_pads: Vec<EF> = (0..count)
            .map(|ci| if fold_alpha { alphas[ci] * child_pads[ci] } else { child_pads[ci] })
            .collect();
        let one_minus_rho0 = EF::one() - rho0;

        enum R0LeafFold<'a, F: Field, EF: Field> {
            Slots1 {
                sl0: WitnessCol<'a, F>,
                a_r: EF,
                a_1m_p0: EF,
                a_rho_p0: EF,
                r: EF,
                b_1m_p0: EF,
                b_rho_p0: EF,
                lut0: Box<[EF; 256]>,
                lut1: Box<[EF; 256]>,
                blut0: Box<[EF; 256]>,
                blut1: Box<[EF; 256]>,
            },
            Slots2 {
                sl0: WitnessCol<'a, F>,
                sl1: WitnessCol<'a, F>,
                a_r: EF,
                a_1m_p0: EF,
                a_rho_p0: EF,
                a_1m_p1: EF,
                a_rho_p1: EF,
                r: EF,
                b_1m_p0: EF,
                b_rho_p0: EF,
                b_1m_p1: EF,
                b_rho_p1: EF,
                lut0: Box<[EF; 256]>,
                lut1: Box<[EF; 256]>,
                blut0: Box<[EF; 256]>,
                blut1: Box<[EF; 256]>,
            },
            VirtualLinear {
                constant: F,
                pos_slices: &'a [WitnessCol<'a, F>],
                neg_slices: &'a [WitnessCol<'a, F>],
                gen_terms: &'a [(F, WitnessCol<'a, F>)],
                a_r: EF,
                a_1m_p0: EF,
                a_rho_p0: EF,
                r: EF,
                b_1m_p0: EF,
                b_rho_p0: EF,
                lut0: Box<[EF; 2048]>,
                lut1: Box<[EF; 2048]>,
                blut0: Box<[EF; 2048]>,
                blut1: Box<[EF; 2048]>,
            },
            Fallback,
        }

        let r0_leaf_folds: Vec<R0LeafFold<'_, F, EF>> = if is_leaf_layer {
            (0..count)
                .map(|ci| {
                    let a_scale = if fold_alpha { alphas[ci] } else { EF::one() };
                    match &leaf_oracles[ci] {
                        LeafKind::Slots1 { s0: sl0, p0, r, .. } => {
                            let a_r = a_scale * *r;
                            let b_1m_p0 = one_minus_rho0 * *p0;
                            let b_rho_p0 = rho0 * *p0;
                            let a_1m_p0 = a_scale * b_1m_p0;
                            let a_rho_p0 = a_scale * b_rho_p0;
                            let mut lut0 = Box::new([EF::zero(); 256]);
                            let mut lut1 = Box::new([EF::zero(); 256]);
                            let mut blut0 = Box::new([EF::zero(); 256]);
                            let mut blut1 = Box::new([EF::zero(); 256]);
                            let (mut c0, mut c1, mut cb0, mut cb1) =
                                (a_r, EF::zero(), *r, EF::zero());
                            for d in 0..256 {
                                lut0[d] = c0;
                                lut1[d] = c1;
                                blut0[d] = cb0;
                                blut1[d] = cb1;
                                c0 += a_1m_p0;
                                c1 += a_rho_p0;
                                cb0 += b_1m_p0;
                                cb1 += b_rho_p0;
                            }
                            R0LeafFold::Slots1 {
                                sl0: *sl0,
                                a_r,
                                a_1m_p0,
                                a_rho_p0,
                                r: *r,
                                b_1m_p0,
                                b_rho_p0,
                                lut0,
                                lut1,
                                blut0,
                                blut1,
                            }
                        }
                        LeafKind::Slots2 {
                            s0: sl0,
                            s1: sl1,
                            p0,
                            p1,
                            r,
                            ..
                        } => {
                            let a_r = a_scale * *r;
                            let b_1m_p0 = one_minus_rho0 * *p0;
                            let b_rho_p0 = rho0 * *p0;
                            let a_1m_p0 = a_scale * b_1m_p0;
                            let a_rho_p0 = a_scale * b_rho_p0;
                            let b_1m_p1 = one_minus_rho0 * *p1;
                            let b_rho_p1 = rho0 * *p1;
                            let a_1m_p1 = a_scale * b_1m_p1;
                            let a_rho_p1 = a_scale * b_rho_p1;
                            let mut lut0 = Box::new([EF::zero(); 256]);
                            let mut lut1 = Box::new([EF::zero(); 256]);
                            let mut blut0 = Box::new([EF::zero(); 256]);
                            let mut blut1 = Box::new([EF::zero(); 256]);
                            let (mut c0, mut c1, mut cb0, mut cb1) =
                                (a_r, EF::zero(), *r, EF::zero());
                            for d in 0..256 {
                                lut0[d] = c0;
                                lut1[d] = c1;
                                blut0[d] = cb0;
                                blut1[d] = cb1;
                                c0 += a_1m_p0;
                                c1 += a_rho_p0;
                                cb0 += b_1m_p0;
                                cb1 += b_rho_p0;
                            }
                            R0LeafFold::Slots2 {
                                sl0: *sl0,
                                sl1: *sl1,
                                a_r,
                                a_1m_p0,
                                a_rho_p0,
                                a_1m_p1,
                                a_rho_p1,
                                r: *r,
                                b_1m_p0,
                                b_rho_p0,
                                b_1m_p1,
                                b_rho_p1,
                                lut0,
                                lut1,
                                blut0,
                                blut1,
                            }
                        }
                        LeafKind::VirtualLinear {
                            constant,
                            pos_slices,
                            neg_slices,
                            gen_terms,
                            p0,
                            r,
                            ..
                        } => {
                            let a_r = a_scale * *r;
                            let b_1m_p0 = one_minus_rho0 * *p0;
                            let b_rho_p0 = rho0 * *p0;
                            let a_1m_p0 = a_scale * b_1m_p0;
                            let a_rho_p0 = a_scale * b_rho_p0;
                            let mut lut0 = Box::new([EF::zero(); 2048]);
                            let mut lut1 = Box::new([EF::zero(); 2048]);
                            let mut blut0 = Box::new([EF::zero(); 2048]);
                            let mut blut1 = Box::new([EF::zero(); 2048]);
                            let (mut c0, mut c1, mut cb0, mut cb1) =
                                (a_r, EF::zero(), *r, EF::zero());
                            for d in 0..2048 {
                                lut0[d] = c0;
                                lut1[d] = c1;
                                blut0[d] = cb0;
                                blut1[d] = cb1;
                                c0 += a_1m_p0;
                                c1 += a_rho_p0;
                                cb0 += b_1m_p0;
                                cb1 += b_rho_p0;
                            }
                            R0LeafFold::VirtualLinear {
                                constant: *constant,
                                pos_slices: pos_slices.as_slice(),
                                neg_slices: neg_slices.as_slice(),
                                gen_terms: gen_terms.as_slice(),
                                a_r,
                                a_1m_p0,
                                a_rho_p0,
                                r: *r,
                                b_1m_p0,
                                b_rho_p0,
                                lut0,
                                lut1,
                                blut0,
                                blut1,
                            }
                        }
                        _ => R0LeafFold::Fallback,
                    }
                })
                .collect()
        } else {
            Vec::new()
        };

        // Hoisted per-`ci` tile writer: matches enum ONCE per `(tile, ci)` instead of per `b`!
        let fill_r0_ci_strided =
            |ci: usize, b_start: usize, t_len: usize, stride: usize, col_off: usize, dst: &mut [[EF; 2]]| {
                let pad = child_pads[ci];
                let alen = child_len(ci);
                let full_b0 = alen / 4;
                let a_scale = if fold_alpha { alphas[ci] } else { EF::one() };
                let full_end = (b_start + t_len).min(full_b0);
                let full_cnt = full_end.saturating_sub(b_start);
                if is_leaf_layer {
                    if full_cnt > 0 {
                        match &r0_leaf_folds[ci] {
                            R0LeafFold::Slots1 {
                                sl0,
                                a_r,
                                a_1m_p0,
                                a_rho_p0,
                                r,
                                b_1m_p0,
                                b_rho_p0,
                                lut0,
                                lut1,
                                blut0,
                                blut1,
                            } => {
                                for lb in 0..full_cnt {
                                    let base = 4 * (b_start + lb);
                                    let d0 = sl0.get_u128(base);
                                    let d2 = sl0.get_u128(base + 2);
                                    let v0 = (if d0 < 256 {
                                        lut0[d0 as usize]
                                    } else {
                                        *a_r + *a_1m_p0 * sl0.get_f(base, u8_lut_ref)
                                    }) + (if d2 < 256 {
                                        lut1[d2 as usize]
                                    } else {
                                        *a_rho_p0 * sl0.get_f(base + 2, u8_lut_ref)
                                    });
                                    let d1 = sl0.get_u128(base + 1);
                                    let d3 = sl0.get_u128(base + 3);
                                    let v1 = (if d1 < 256 {
                                        blut0[d1 as usize]
                                    } else {
                                        *r + *b_1m_p0 * sl0.get_f(base + 1, u8_lut_ref)
                                    }) + (if d3 < 256 {
                                        blut1[d3 as usize]
                                    } else {
                                        *b_rho_p0 * sl0.get_f(base + 3, u8_lut_ref)
                                    });
                                    dst[lb * stride + col_off] = [v0, v1];
                                }
                            }
                            R0LeafFold::Slots2 {
                                sl0,
                                sl1,
                                a_r,
                                a_1m_p0,
                                a_rho_p0,
                                a_1m_p1,
                                a_rho_p1,
                                r,
                                b_1m_p0,
                                b_rho_p0,
                                b_1m_p1,
                                b_rho_p1,
                                lut0,
                                lut1,
                                blut0,
                                blut1,
                            } => {
                                for lb in 0..full_cnt {
                                    let base = 4 * (b_start + lb);
                                    let f0 = sl1.get_f(base, u8_lut_ref);
                                    let f1 = sl1.get_f(base + 1, u8_lut_ref);
                                    let f2 = sl1.get_f(base + 2, u8_lut_ref);
                                    let f3 = sl1.get_f(base + 3, u8_lut_ref);
                                    let d0 = sl0.get_u128(base);
                                    let d2 = sl0.get_u128(base + 2);
                                    let mut v0 = (if d0 < 256 {
                                        lut0[d0 as usize]
                                    } else {
                                        *a_r + *a_1m_p0 * sl0.get_f(base, u8_lut_ref)
                                    }) + (if d2 < 256 {
                                        lut1[d2 as usize]
                                    } else {
                                        *a_rho_p0 * sl0.get_f(base + 2, u8_lut_ref)
                                    });
                                    if !f0.is_zero() {
                                        v0 += if f0 == F::one() { *a_1m_p1 } else { *a_1m_p1 * f0 };
                                    }
                                    if !f2.is_zero() {
                                        v0 += if f2 == F::one() { *a_rho_p1 } else { *a_rho_p1 * f2 };
                                    }
                                    let d1 = sl0.get_u128(base + 1);
                                    let d3 = sl0.get_u128(base + 3);
                                    let mut v1 = (if d1 < 256 {
                                        blut0[d1 as usize]
                                    } else {
                                        *r + *b_1m_p0 * sl0.get_f(base + 1, u8_lut_ref)
                                    }) + (if d3 < 256 {
                                        blut1[d3 as usize]
                                    } else {
                                        *b_rho_p0 * sl0.get_f(base + 3, u8_lut_ref)
                                    });
                                    if !f1.is_zero() {
                                        v1 += if f1 == F::one() { *b_1m_p1 } else { *b_1m_p1 * f1 };
                                    }
                                    if !f3.is_zero() {
                                        v1 += if f3 == F::one() { *b_rho_p1 } else { *b_rho_p1 * f3 };
                                    }
                                    dst[lb * stride + col_off] = [v0, v1];
                                }
                            }
                            R0LeafFold::VirtualLinear {
                                constant,
                                pos_slices,
                                neg_slices,
                                gen_terms,
                                a_r,
                                a_1m_p0,
                                a_rho_p0,
                                r,
                                b_1m_p0,
                                b_rho_p0,
                                lut0,
                                lut1,
                                blut0,
                                blut1,
                            } => {
                                for lb in 0..full_cnt {
                                    let base = 4 * (b_start + lb);
                                    let z0 = LeafKind::<F, EF>::eval_virtual_base(
                                        *constant,
                                        pos_slices,
                                        neg_slices,
                                        gen_terms,
                                        base,
                                        u8_lut_ref,
                                    );
                                    let z1 = LeafKind::<F, EF>::eval_virtual_base(
                                        *constant,
                                        pos_slices,
                                        neg_slices,
                                        gen_terms,
                                        base + 1,
                                        u8_lut_ref,
                                    );
                                    let z2 = LeafKind::<F, EF>::eval_virtual_base(
                                        *constant,
                                        pos_slices,
                                        neg_slices,
                                        gen_terms,
                                        base + 2,
                                        u8_lut_ref,
                                    );
                                    let z3 = LeafKind::<F, EF>::eval_virtual_base(
                                        *constant,
                                        pos_slices,
                                        neg_slices,
                                        gen_terms,
                                        base + 3,
                                        u8_lut_ref,
                                    );
                                    let d0: u128 = z0.value().as_into();
                                    let d2: u128 = z2.value().as_into();
                                    let v0 = (if d0 < 2048 {
                                        lut0[d0 as usize]
                                    } else {
                                        *a_r + *a_1m_p0 * z0
                                    }) + (if d2 < 2048 {
                                        lut1[d2 as usize]
                                    } else {
                                        *a_rho_p0 * z2
                                    });
                                    let d1: u128 = z1.value().as_into();
                                    let d3: u128 = z3.value().as_into();
                                    let v1 = (if d1 < 2048 {
                                        blut0[d1 as usize]
                                    } else {
                                        *r + *b_1m_p0 * z1
                                    }) + (if d3 < 2048 {
                                        blut1[d3 as usize]
                                    } else {
                                        *b_rho_p0 * z3
                                    });
                                    dst[lb * stride + col_off] = [v0, v1];
                                }
                            }
                            R0LeafFold::Fallback => {
                                let lo = &leaf_oracles[ci];
                                for lb in 0..full_cnt {
                                    let base = 4 * (b_start + lb);
                                    let a0 = lo.eval_at(base);
                                    let b0 = lo.eval_at(base + 1);
                                    let a1 = lo.eval_at(base + 2);
                                    let b1 = lo.eval_at(base + 3);
                                    dst[lb * stride + col_off] = [
                                        a_scale * (a0 + rho0 * (a1 - a0)),
                                        b0 + rho0 * (b1 - b0),
                                    ];
                                }
                            }
                        }
                    }
                    if full_cnt < t_len {
                        let lo = &leaf_oracles[ci];
                        let get = |idx: usize| if idx < alen { lo.eval_at(idx) } else { pad };
                        for lb in full_cnt..t_len {
                            let b = b_start + lb;
                            let a0 = get(4 * b);
                            let b0 = get(4 * b + 1);
                            let a1 = get(4 * b + 2);
                            let b1 = get(4 * b + 3);
                            dst[lb * stride + col_off] = [
                                a_scale * (a0 + rho0 * (a1 - a0)),
                                b0 + rho0 * (b1 - b0),
                            ];
                        }
                    }
                } else if is_virtual_child {
                    for lb in 0..t_len {
                        let b = b_start + lb;
                        let a0 = eval_penult(ci, 4 * b);
                        let b0 = eval_penult(ci, 4 * b + 1);
                        let a1 = eval_penult(ci, 4 * b + 2);
                        let b1 = eval_penult(ci, 4 * b + 3);
                        dst[lb * stride + col_off] = [
                            a_scale * (a0 + rho0 * (a1 - a0)),
                            b0 + rho0 * (b1 - b0),
                        ];
                    }
                } else {
                    let cv = &child_tree_layer[ci];
                    if full_cnt > 0 {
                        EF::mult_gkr_fold_quads_strided(
                            dst,
                            &cv[4 * b_start..4 * (b_start + full_cnt)],
                            stride,
                            col_off,
                            a_scale,
                            rho0,
                        );
                    }
                    for lb in full_cnt..t_len {
                        let b = b_start + lb;
                        let get = |idx: usize| if idx < cv.len() { cv[idx] } else { pad };
                        let a0 = get(4 * b);
                        let b0 = get(4 * b + 1);
                        let a1 = get(4 * b + 2);
                        let b1 = get(4 * b + 3);
                        dst[lb * stride + col_off] = [
                            a_scale * (a0 + rho0 * (a1 - a0)),
                            b0 + rho0 * (b1 - b0),
                        ];
                    }
                }
            };

        let flat_b0 = if fold_alpha { uniform_b0 } else { None };
        if let Some(b0_len) = flat_b0 {
            let pad_pairs: Vec<[EF; 2]> = (0..count)
                .map(|ci| [v0_pads[ci], child_pads[ci]])
                .collect();
            let pad_sq_weighted = (0..count).fold(EF::zero(), |acc, ci| {
                acc + alphas[ci] * (child_pads[ci] * child_pads[ci])
            });

            // Generalized Round-1 streaming on ALL large layers (`layer == n - 2` too!) AND
            // 2-round (Round 1 + Round 2) streaming on the leaf layer when `b0_bytes >= 12 GiB`:
            // keeps `flat_cur_pairs + flat_next_pairs` bounded at `active_b2(leaf) == active_b1(n-2)`
            // (`-25.8 GiB` at `K=256 E5`, `-30.9 GiB` at `K=512 E3`, ZERO growth on leaf layer!).
            let b0_bytes = b0_len
                .saturating_mul(count)
                .saturating_mul(std::mem::size_of::<[EF; 2]>());
            let stream_leaf_r2 =
                is_leaf_layer && main_rounds >= 3 && b0_len >= 4096 && b0_bytes >= 12 * 1024 * 1024 * 1024;
            let stream_r1 = stream_leaf_r2
                || (main_rounds >= 2
                    && b0_len >= 1024
                    && (is_leaf_layer || b0_bytes >= 4 * 1024 * 1024 * 1024));
            let (mut cur_len, start_round) = if stream_r1 {
                let half1 = 1usize << (main_rounds - 2);
                let tail_eq1 = &eq_tables[main_rounds - 2];
                let r_j1 = cur_r[1];
                let l0_1 = eq_prefix * (EF::one() - r_j1);
                let l1_at_1_1 = eq_prefix * r_j1;
                let need_g1_1 = l1_at_1_1.is_zero();
                let active_b1 = b0_len.div_ceil(2).min(half1);
                let full_b1 = (b0_len / 2).min(active_b1);

                let r1_tile_b = 64usize;
                let num_tiles1 = full_b1.div_ceil(r1_tile_b);
                let (mut g0, mut g1_fallback, mut a2) = if full_b1 == 0 {
                    (EF::zero(), EF::zero(), EF::zero())
                } else {
                    (0..num_tiles1)
                        .into_par_iter()
                        .map_init(
                            || vec![[EF::zero(); 2]; 2 * r1_tile_b * count],
                            |tmp_r0, ti| {
                                let s = ti * r1_tile_b;
                                let e = (s + r1_tile_b).min(full_b1);
                                let t_len = e - s;
                                let tile_slice = &mut tmp_r0[..2 * t_len * count];
                                for ci in 0..count {
                                    fill_r0_ci_strided(
                                        ci,
                                        2 * s,
                                        2 * t_len,
                                        count,
                                        ci,
                                        tile_slice,
                                    );
                                }
                                EF::sumcheck_tile_pairs(
                                    &tail_eq1[s..e],
                                    tile_slice,
                                    count,
                                    need_g1_1,
                                )
                            },
                        )
                        .reduce(
                            || (EF::zero(), EF::zero(), EF::zero()),
                            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                        )
                };
                if full_b1 < active_b1 {
                    let mut row0_buf = vec![[EF::zero(); 2]; count];
                    let mut row1_buf = vec![[EF::zero(); 2]; count];
                    for b in full_b1..active_b1 {
                        let row0 = if 2 * b < b0_len {
                            for ci in 0..count {
                                fill_r0_ci_strided(ci, 2 * b, 1, count, ci, &mut row0_buf);
                            }
                            &row0_buf[..]
                        } else {
                            &pad_pairs[..]
                        };
                        let row1 = if 2 * b + 1 < b0_len {
                            for ci in 0..count {
                                fill_r0_ci_strided(ci, 2 * b + 1, 1, count, ci, &mut row1_buf);
                            }
                            &row1_buf[..]
                        } else {
                            &pad_pairs[..]
                        };
                        let (p0, p1, pinf) = EF::sum_prod_and_diff_pairs(row0, row1, need_g1_1);
                        let w = tail_eq1[b];
                        g0 += w * p0;
                        a2 += w * pinf;
                        if need_g1_1 {
                            g1_fallback += w * p1;
                        }
                    }
                }
                if active_b1 < half1 {
                    let eq_sum = if half1 - active_b1 >= 8192 {
                        tail_eq1[active_b1..half1]
                            .par_iter()
                            .copied()
                            .reduce(EF::zero, |a, b| a + b)
                    } else {
                        tail_eq1[active_b1..half1]
                            .iter()
                            .copied()
                            .fold(EF::zero(), |a, b| a + b)
                    };
                    let contrib = pad_sq_weighted * eq_sum;
                    g0 += contrib;
                    if need_g1_1 {
                        g1_fallback += contrib;
                    }
                }

                let a0_1 = g0;
                let g1_1 = if need_g1_1 {
                    g1_fallback
                } else {
                    (claim - l0_1 * a0_1) * l1_at_1_1.inv()
                };
                let a1_1 = g1_1 - a0_1 - a2;
                let l1_1 = l1_at_1_1 - l0_1;
                let poly1 = CubicPoly {
                    c0: l0_1 * a0_1,
                    c1: l0_1 * a1_1 + l1_1 * a0_1,
                    c2: l0_1 * a2 + l1_1 * a1_1,
                    c3: l1_1 * a2,
                };
                debug_assert_eq!(poly1.boolean_sum(), claim);
                let emitted1 = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                    let mk = &masks[layer - 1];
                    let [ma, mb, md] = mk.terms[1];
                    mask_suffix -= ma + mb + md;
                    let mp = mk.round_poly(1, mask_prefix, mask_suffix);
                    CubicPoly {
                        c0: poly1.c0 + zrho * mp.c0,
                        c1: poly1.c1 + zrho * mp.c1,
                        c2: poly1.c2 + zrho * mp.c2,
                        c3: poly1.c3 + zrho * mp.c3,
                    }
                } else {
                    poly1.clone()
                };
                debug_assert_eq!(emitted1.boolean_sum(), masked_claim);

                child.append_message(
                    b"Mult-GKR sumcheck poly v1",
                    &(layer as u64, 1u64, &emitted1),
                );
                let rho1: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
                claim = poly1.eval(rho1);
                masked_claim = emitted1.eval(rho1);
                if let Some((masks, _, _)) = zk_cfg {
                    let [ma, mb, md] = masks[layer - 1].terms[1];
                    mask_prefix += rho1 * (ma + rho1 * (mb + rho1 * md));
                }
                eq_prefix *= eq_scalar(r_j1, rho1);
                sumcheck.push(emitted1);
                rhos.push(rho1);

                if stream_leaf_r2 {
                    let half2 = 1usize << (main_rounds - 3);
                    let tail_eq2 = &eq_tables[main_rounds - 3];
                    let r_j2 = cur_r[2];
                    let l0_2 = eq_prefix * (EF::one() - r_j2);
                    let l1_at_1_2 = eq_prefix * r_j2;
                    let need_g1_2 = l1_at_1_2.is_zero();
                    let active_b2 = active_b1.div_ceil(2).min(half2);
                    let full_b2 = (b0_len / 4).min(active_b2);

                    let r2_tile_b = 32usize;
                    let num_tiles2 = full_b2.div_ceil(r2_tile_b);
                    let (mut g0_2, mut g1_fb_2, mut a2_2) = if full_b2 == 0 {
                        (EF::zero(), EF::zero(), EF::zero())
                    } else {
                        (0..num_tiles2)
                            .into_par_iter()
                            .map_init(
                                || {
                                    (
                                        vec![[EF::zero(); 2]; 4 * r2_tile_b * count],
                                        vec![[EF::zero(); 2]; 2 * r2_tile_b * count],
                                    )
                                },
                                |(tmp_r0, tmp_r1), ti| {
                                    let s = ti * r2_tile_b;
                                    let e = (s + r2_tile_b).min(full_b2);
                                    let t_len = e - s;
                                    let r0_slice = &mut tmp_r0[..4 * t_len * count];
                                    for ci in 0..count {
                                        fill_r0_ci_strided(
                                            ci,
                                            4 * s,
                                            4 * t_len,
                                            count,
                                            ci,
                                            r0_slice,
                                        );
                                    }
                                    let r1_slice = &mut tmp_r1[..2 * t_len * count];
                                    for lb in 0..2 * t_len {
                                        let a = &r0_slice[2 * lb * count..(2 * lb + 1) * count];
                                        let b =
                                            &r0_slice[(2 * lb + 1) * count..(2 * lb + 2) * count];
                                        let out = &mut r1_slice[lb * count..(lb + 1) * count];
                                        EF::fold_rows_linear(
                                            out.as_flattened_mut(),
                                            a.as_flattened(),
                                            b.as_flattened(),
                                            rho1,
                                        );
                                    }
                                    EF::sumcheck_tile_pairs(
                                        &tail_eq2[s..e],
                                        r1_slice,
                                        count,
                                        need_g1_2,
                                    )
                                },
                            )
                            .reduce(
                                || (EF::zero(), EF::zero(), EF::zero()),
                                |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                            )
                    };
                    if full_b2 < active_b2 {
                        let mut r0_buf = [
                            vec![[EF::zero(); 2]; count],
                            vec![[EF::zero(); 2]; count],
                            vec![[EF::zero(); 2]; count],
                            vec![[EF::zero(); 2]; count],
                        ];
                        let mut r1_0 = vec![[EF::zero(); 2]; count];
                        let mut r1_1 = vec![[EF::zero(); 2]; count];
                        for b in full_b2..active_b2 {
                            for k in 0..4 {
                                let idx = 4 * b + k;
                                if idx < b0_len {
                                    for ci in 0..count {
                                        fill_r0_ci_strided(ci, idx, 1, count, ci, &mut r0_buf[k]);
                                    }
                                } else {
                                    r0_buf[k].copy_from_slice(&pad_pairs);
                                }
                            }
                            EF::fold_rows_linear(
                                r1_0.as_flattened_mut(),
                                r0_buf[0].as_flattened(),
                                r0_buf[1].as_flattened(),
                                rho1,
                            );
                            EF::fold_rows_linear(
                                r1_1.as_flattened_mut(),
                                r0_buf[2].as_flattened(),
                                r0_buf[3].as_flattened(),
                                rho1,
                            );
                            let (p0, p1, pinf) =
                                EF::sum_prod_and_diff_pairs(&r1_0, &r1_1, need_g1_2);
                            let w = tail_eq2[b];
                            g0_2 += w * p0;
                            a2_2 += w * pinf;
                            if need_g1_2 {
                                g1_fb_2 += w * p1;
                            }
                        }
                    }
                    if active_b2 < half2 {
                        let eq_sum = if half2 - active_b2 >= 8192 {
                            tail_eq2[active_b2..half2]
                                .par_iter()
                                .copied()
                                .reduce(EF::zero, |a, b| a + b)
                        } else {
                            tail_eq2[active_b2..half2]
                                .iter()
                                .copied()
                                .fold(EF::zero(), |a, b| a + b)
                        };
                        let contrib = pad_sq_weighted * eq_sum;
                        g0_2 += contrib;
                        if need_g1_2 {
                            g1_fb_2 += contrib;
                        }
                    }

                    let a0_2 = g0_2;
                    let g1_2 = if need_g1_2 {
                        g1_fb_2
                    } else {
                        (claim - l0_2 * a0_2) * l1_at_1_2.inv()
                    };
                    let a1_2 = g1_2 - a0_2 - a2_2;
                    let l1_2 = l1_at_1_2 - l0_2;
                    let poly2 = CubicPoly {
                        c0: l0_2 * a0_2,
                        c1: l0_2 * a1_2 + l1_2 * a0_2,
                        c2: l0_2 * a2_2 + l1_2 * a1_2,
                        c3: l1_2 * a2_2,
                    };
                    debug_assert_eq!(poly2.boolean_sum(), claim);
                    let emitted2 = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                        let mk = &masks[layer - 1];
                        let [ma, mb, md] = mk.terms[2];
                        mask_suffix -= ma + mb + md;
                        let mp = mk.round_poly(2, mask_prefix, mask_suffix);
                        CubicPoly {
                            c0: poly2.c0 + zrho * mp.c0,
                            c1: poly2.c1 + zrho * mp.c1,
                            c2: poly2.c2 + zrho * mp.c2,
                            c3: poly2.c3 + zrho * mp.c3,
                        }
                    } else {
                        poly2.clone()
                    };
                    debug_assert_eq!(emitted2.boolean_sum(), masked_claim);

                    child.append_message(
                        b"Mult-GKR sumcheck poly v1",
                        &(layer as u64, 2u64, &emitted2),
                    );
                    let rho2: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
                    claim = poly2.eval(rho2);
                    masked_claim = emitted2.eval(rho2);
                    if let Some((masks, _, _)) = zk_cfg {
                        let [ma, mb, md] = masks[layer - 1].terms[2];
                        mask_prefix += rho2 * (ma + rho2 * (mb + rho2 * md));
                    }
                    eq_prefix *= eq_scalar(r_j2, rho2);
                    sumcheck.push(emitted2);
                    rhos.push(rho2);

                    // Reuse existing `flat_cur_pairs` (exact fit for `active_b2 == active_b1(n - 2)`!).
                    let needed2 = active_b2 * count;
                    if flat_cur_pairs.capacity() < needed2 && flat_next_pairs.capacity() >= needed2
                    {
                        std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                    }
                    if flat_cur_pairs.capacity() < needed2 {
                        if flat_cur_pairs.capacity() > flat_next_pairs.capacity() {
                            std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                        }
                        drop(std::mem::take(&mut flat_cur_pairs));
                        flat_cur_pairs = if needed2 >= 4096 {
                            (0..needed2)
                                .into_par_iter()
                                .with_min_len(4096)
                                .map(|_| [EF::zero(); 2])
                                .collect()
                        } else {
                            vec![[EF::zero(); 2]; needed2]
                        };
                    } else if flat_cur_pairs.len() < needed2 {
                        flat_cur_pairs.resize(needed2, [EF::zero(); 2]);
                    }

                    if full_b2 > 0 {
                        flat_cur_pairs[..full_b2 * count]
                            .par_chunks_mut(r2_tile_b * count)
                            .enumerate()
                            .for_each_init(
                                || {
                                    (
                                        vec![[EF::zero(); 2]; 4 * r2_tile_b * count],
                                        vec![[EF::zero(); 2]; 2 * r2_tile_b * count],
                                    )
                                },
                                |(tmp_r0, tmp_r1), (ti, dst_tile)| {
                                    let b_start = ti * r2_tile_b;
                                    let t_len = dst_tile.len() / count;
                                    let r0_slice = &mut tmp_r0[..4 * t_len * count];
                                    for ci in 0..count {
                                        fill_r0_ci_strided(
                                            ci,
                                            4 * b_start,
                                            4 * t_len,
                                            count,
                                            ci,
                                            r0_slice,
                                        );
                                    }
                                    let r1_slice = &mut tmp_r1[..2 * t_len * count];
                                    for lb in 0..2 * t_len {
                                        let a = &r0_slice[2 * lb * count..(2 * lb + 1) * count];
                                        let b =
                                            &r0_slice[(2 * lb + 1) * count..(2 * lb + 2) * count];
                                        let out = &mut r1_slice[lb * count..(lb + 1) * count];
                                        EF::fold_rows_linear(
                                            out.as_flattened_mut(),
                                            a.as_flattened(),
                                            b.as_flattened(),
                                            rho1,
                                        );
                                    }
                                    for lb in 0..t_len {
                                        let a = &r1_slice[2 * lb * count..(2 * lb + 1) * count];
                                        let b =
                                            &r1_slice[(2 * lb + 1) * count..(2 * lb + 2) * count];
                                        let out = &mut dst_tile[lb * count..(lb + 1) * count];
                                        EF::fold_rows_linear(
                                            out.as_flattened_mut(),
                                            a.as_flattened(),
                                            b.as_flattened(),
                                            rho2,
                                        );
                                    }
                                },
                            );
                    }
                    if full_b2 < active_b2 {
                        let mut r0_buf = [
                            vec![[EF::zero(); 2]; count],
                            vec![[EF::zero(); 2]; count],
                            vec![[EF::zero(); 2]; count],
                            vec![[EF::zero(); 2]; count],
                        ];
                        let mut r1_0 = vec![[EF::zero(); 2]; count];
                        let mut r1_1 = vec![[EF::zero(); 2]; count];
                        for b in full_b2..active_b2 {
                            for k in 0..4 {
                                let idx = 4 * b + k;
                                if idx < b0_len {
                                    for ci in 0..count {
                                        fill_r0_ci_strided(ci, idx, 1, count, ci, &mut r0_buf[k]);
                                    }
                                } else {
                                    r0_buf[k].copy_from_slice(&pad_pairs);
                                }
                            }
                            EF::fold_rows_linear(
                                r1_0.as_flattened_mut(),
                                r0_buf[0].as_flattened(),
                                r0_buf[1].as_flattened(),
                                rho1,
                            );
                            EF::fold_rows_linear(
                                r1_1.as_flattened_mut(),
                                r0_buf[2].as_flattened(),
                                r0_buf[3].as_flattened(),
                                rho1,
                            );
                            let out = &mut flat_cur_pairs[b * count..(b + 1) * count];
                            EF::fold_rows_linear(
                                out.as_flattened_mut(),
                                r1_0.as_flattened(),
                                r1_1.as_flattened(),
                                rho2,
                            );
                        }
                    }
                    (active_b2, 3usize)
                } else {
                    // Reuse existing `flat_cur_pairs` (already sized for `active_b1 * count`!).
                    let needed1 = active_b1 * count;
                    if flat_cur_pairs.capacity() < needed1 && flat_next_pairs.capacity() >= needed1
                    {
                        std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                    }
                    if flat_cur_pairs.capacity() < needed1 {
                        if flat_cur_pairs.capacity() > flat_next_pairs.capacity() {
                            std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                        }
                        drop(std::mem::take(&mut flat_cur_pairs));
                        flat_cur_pairs = if needed1 >= 4096 {
                            (0..needed1)
                                .into_par_iter()
                                .with_min_len(4096)
                                .map(|_| [EF::zero(); 2])
                                .collect()
                        } else {
                            vec![[EF::zero(); 2]; needed1]
                        };
                    } else if flat_cur_pairs.len() < needed1 {
                        flat_cur_pairs.resize(needed1, [EF::zero(); 2]);
                    }

                    if full_b1 > 0 {
                        flat_cur_pairs[..full_b1 * count]
                            .par_chunks_mut(r1_tile_b * count)
                            .enumerate()
                            .for_each_init(
                                || vec![[EF::zero(); 2]; 2 * r1_tile_b * count],
                                |tmp_r0, (ti, dst_tile)| {
                                    let b_start = ti * r1_tile_b;
                                    let t_len = dst_tile.len() / count;
                                    let tile_slice = &mut tmp_r0[..2 * t_len * count];
                                    for ci in 0..count {
                                        fill_r0_ci_strided(
                                            ci,
                                            2 * b_start,
                                            2 * t_len,
                                            count,
                                            ci,
                                            tile_slice,
                                        );
                                    }
                                    for lb in 0..t_len {
                                        let r0 = &tile_slice[2 * lb * count..(2 * lb + 1) * count];
                                        let r1 = &tile_slice
                                            [(2 * lb + 1) * count..(2 * lb + 2) * count];
                                        let out = &mut dst_tile[lb * count..(lb + 1) * count];
                                        EF::fold_rows_linear(
                                            out.as_flattened_mut(),
                                            r0.as_flattened(),
                                            r1.as_flattened(),
                                            rho1,
                                        );
                                    }
                                },
                            );
                    }
                    if full_b1 < active_b1 {
                        let mut row0_buf = vec![[EF::zero(); 2]; count];
                        let mut row1_buf = vec![[EF::zero(); 2]; count];
                        for b in full_b1..active_b1 {
                            let r0 = if 2 * b < b0_len {
                                for ci in 0..count {
                                    fill_r0_ci_strided(ci, 2 * b, 1, count, ci, &mut row0_buf);
                                }
                                &row0_buf[..]
                            } else {
                                &pad_pairs[..]
                            };
                            let r1 = if 2 * b + 1 < b0_len {
                                for ci in 0..count {
                                    fill_r0_ci_strided(ci, 2 * b + 1, 1, count, ci, &mut row1_buf);
                                }
                                &row1_buf[..]
                            } else {
                                &pad_pairs[..]
                            };
                            let out = &mut flat_cur_pairs[b * count..(b + 1) * count];
                            for ci in 0..count {
                                let [a0, b0] = r0[ci];
                                let [a1, b1] = r1[ci];
                                out[ci] = [a0 + rho1 * (a1 - a0), b0 + rho1 * (b1 - b0)];
                            }
                        }
                    }
                    (active_b1, 2usize)
                }
            } else {
                // Cache-contiguous `[b][ci]` ping-pong path: L2-resident `r0_tile_b = 128` (`144 KiB`)
                // Round-0 tiles, capacity-preserving buffer reuse, and 160-bit lazy `sumcheck_tile_pairs`!
                let needed0 = b0_len * count;
                if flat_cur_pairs.capacity() < needed0 && flat_next_pairs.capacity() >= needed0 {
                    std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                }
                if flat_cur_pairs.capacity() < needed0 {
                    // Keep the larger existing buffer in `flat_next_pairs` (exact fit for Round 1's `needed0 / 2`!).
                    if flat_cur_pairs.capacity() > flat_next_pairs.capacity() {
                        std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                    }
                    drop(std::mem::take(&mut flat_cur_pairs));
                    flat_cur_pairs = if needed0 >= 4096 {
                        (0..needed0)
                            .into_par_iter()
                            .with_min_len(4096)
                            .map(|_| [EF::zero(); 2])
                            .collect()
                    } else {
                        vec![[EF::zero(); 2]; needed0]
                    };
                } else if flat_cur_pairs.len() < needed0 {
                    flat_cur_pairs.resize(needed0, [EF::zero(); 2]);
                }
                let r0_tile_b = 128usize;
                if needed0 >= 2048 {
                    flat_cur_pairs[..needed0]
                        .par_chunks_mut(r0_tile_b * count)
                        .enumerate()
                        .for_each(|(ti, out_tile)| {
                            let b_start = ti * r0_tile_b;
                            let t_len = out_tile.len() / count;
                            for ci in 0..count {
                                fill_r0_ci_strided(ci, b_start, t_len, count, ci, out_tile);
                            }
                        });
                } else {
                    for ci in 0..count {
                        fill_r0_ci_strided(ci, 0, b0_len, count, ci, &mut flat_cur_pairs[..needed0]);
                    }
                }
                (b0_len, 1usize)
            };

            for round in start_round..main_rounds {
                let half = 1usize << (main_rounds - 1 - round);
                let tail_eq = &eq_tables[main_rounds - 1 - round];
                let r_j = cur_r[round];
                let l0 = eq_prefix * (EF::one() - r_j);
                let l1_at_1 = eq_prefix * r_j;
                let need_g1 = l1_at_1.is_zero();

                let active_b = cur_len.div_ceil(2).min(half);
                let full_b = (cur_len / 2).min(active_b);

                let (mut g0, mut g1_fallback, mut a2) = if full_b == 0 {
                    (EF::zero(), EF::zero(), EF::zero())
                } else if count * full_b >= 2048 {
                    let tile_b = 512usize;
                    let num_tiles = full_b.div_ceil(tile_b);
                    (0..num_tiles)
                        .into_par_iter()
                        .map(|ti| {
                            let s = ti * tile_b;
                            let e = (s + tile_b).min(full_b);
                            EF::sumcheck_tile_pairs(
                                &tail_eq[s..e],
                                &flat_cur_pairs[2 * s * count..2 * e * count],
                                count,
                                need_g1,
                            )
                        })
                        .reduce(
                            || (EF::zero(), EF::zero(), EF::zero()),
                            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                        )
                } else {
                    EF::sumcheck_tile_pairs(
                        &tail_eq[..full_b],
                        &flat_cur_pairs[..2 * full_b * count],
                        count,
                        need_g1,
                    )
                };

                for b in full_b..active_b {
                    let row0 = if 2 * b < cur_len {
                        &flat_cur_pairs[(2 * b) * count..(2 * b + 1) * count]
                    } else {
                        &pad_pairs[..]
                    };
                    let row1 = if 2 * b + 1 < cur_len {
                        &flat_cur_pairs[(2 * b + 1) * count..(2 * b + 2) * count]
                    } else {
                        &pad_pairs[..]
                    };
                    let (p0, p1, pinf) = EF::sum_prod_and_diff_pairs(row0, row1, need_g1);
                    let w = tail_eq[b];
                    g0 += w * p0;
                    a2 += w * pinf;
                    if need_g1 {
                        g1_fallback += w * p1;
                    }
                }

                if active_b < half {
                    let eq_sum = if half - active_b >= 8192 {
                        tail_eq[active_b..half]
                            .par_iter()
                            .copied()
                            .reduce(EF::zero, |a, b| a + b)
                    } else {
                        tail_eq[active_b..half]
                            .iter()
                            .copied()
                            .fold(EF::zero(), |a, b| a + b)
                    };
                    let contrib = pad_sq_weighted * eq_sum;
                    g0 += contrib;
                    if need_g1 {
                        g1_fallback += contrib;
                    }
                }

                let a0 = g0;
                let g1 = if need_g1 {
                    g1_fallback
                } else {
                    (claim - l0 * a0) * l1_at_1.inv()
                };
                let a1 = g1 - a0 - a2;
                let l1 = l1_at_1 - l0;
                let poly = CubicPoly {
                    c0: l0 * a0,
                    c1: l0 * a1 + l1 * a0,
                    c2: l0 * a2 + l1 * a1,
                    c3: l1 * a2,
                };
                debug_assert_eq!(poly.boolean_sum(), claim);
                let emitted = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                    let mk = &masks[layer - 1];
                    let [ma, mb, md] = mk.terms[round];
                    mask_suffix -= ma + mb + md;
                    let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                    CubicPoly {
                        c0: poly.c0 + zrho * mp.c0,
                        c1: poly.c1 + zrho * mp.c1,
                        c2: poly.c2 + zrho * mp.c2,
                        c3: poly.c3 + zrho * mp.c3,
                    }
                } else {
                    poly.clone()
                };
                debug_assert_eq!(emitted.boolean_sum(), masked_claim);

                child.append_message(
                    b"Mult-GKR sumcheck poly v1",
                    &(layer as u64, round as u64, &emitted),
                );
                let rho: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
                claim = poly.eval(rho);
                masked_claim = emitted.eval(rho);
                if let Some((masks, _, _)) = zk_cfg {
                    let [ma, mb, md] = masks[layer - 1].terms[round];
                    mask_prefix += rho * (ma + rho * (mb + rho * md));
                }
                eq_prefix *= eq_scalar(r_j, rho);
                sumcheck.push(emitted);
                rhos.push(rho);

                let needed_next = active_b * count;
                if flat_next_pairs.len() < needed_next {
                    flat_next_pairs.resize(needed_next, [EF::zero(); 2]);
                }
                if count * full_b >= 2048 {
                    let fold_tile_b = 512usize;
                    flat_next_pairs[..full_b * count]
                        .par_chunks_mut(fold_tile_b * count)
                        .enumerate()
                        .for_each(|(ti, dst_tile)| {
                            let b_start = ti * fold_tile_b;
                            let t_len = dst_tile.len() / count;
                            let src =
                                &flat_cur_pairs[2 * b_start * count..2 * (b_start + t_len) * count];
                            for lb in 0..t_len {
                                let r0 = &src[2 * lb * count..(2 * lb + 1) * count];
                                let r1 = &src[(2 * lb + 1) * count..(2 * lb + 2) * count];
                                let out = &mut dst_tile[lb * count..(lb + 1) * count];
                                EF::fold_rows_linear(
                                    out.as_flattened_mut(),
                                    r0.as_flattened(),
                                    r1.as_flattened(),
                                    rho,
                                );
                            }
                        });
                } else {
                    for b in 0..full_b {
                        let r0 = &flat_cur_pairs[(2 * b) * count..(2 * b + 1) * count];
                        let r1 = &flat_cur_pairs[(2 * b + 1) * count..(2 * b + 2) * count];
                        let out = &mut flat_next_pairs[b * count..(b + 1) * count];
                        EF::fold_rows_linear(
                            out.as_flattened_mut(),
                            r0.as_flattened(),
                            r1.as_flattened(),
                            rho,
                        );
                    }
                }
                for b in full_b..active_b {
                    let r0 = if 2 * b < cur_len {
                        &flat_cur_pairs[(2 * b) * count..(2 * b + 1) * count]
                    } else {
                        &pad_pairs[..]
                    };
                    let r1 = if 2 * b + 1 < cur_len {
                        &flat_cur_pairs[(2 * b + 1) * count..(2 * b + 2) * count]
                    } else {
                        &pad_pairs[..]
                    };
                    let out = &mut flat_next_pairs[b * count..(b + 1) * count];
                    for ci in 0..count {
                        let [a0, b0] = r0[ci];
                        let [a1, b1] = r1[ci];
                        out[ci] = [a0 + rho * (a1 - a0), b0 + rho * (b1 - b0)];
                    }
                }
                std::mem::swap(&mut flat_cur_pairs, &mut flat_next_pairs);
                cur_len = active_b;
            }

            let top_row = if cur_len > 0 {
                &flat_cur_pairs[..count]
            } else {
                &pad_pairs[..]
            };
            if is_half_dup {
                let round = layer - 1;
                let r_j = cur_r[round];
                let l0 = eq_prefix * (EF::one() - r_j);
                let l1_at_1 = eq_prefix * r_j;
                let l1 = l1_at_1 - l0;
                let (a0, _, _) = EF::sum_prod_and_diff_pairs(top_row, top_row, false);
                let poly = CubicPoly {
                    c0: l0 * a0,
                    c1: l1 * a0,
                    c2: EF::zero(),
                    c3: EF::zero(),
                };
                debug_assert_eq!(poly.boolean_sum(), claim);
                let emitted = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                    let mk = &masks[layer - 1];
                    let [ma, mb, md] = mk.terms[round];
                    mask_suffix -= ma + mb + md;
                    let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                    CubicPoly {
                        c0: poly.c0 + zrho * mp.c0,
                        c1: poly.c1 + zrho * mp.c1,
                        c2: poly.c2 + zrho * mp.c2,
                        c3: poly.c3 + zrho * mp.c3,
                    }
                } else {
                    poly.clone()
                };
                debug_assert_eq!(emitted.boolean_sum(), masked_claim);
                child.append_message(
                    b"Mult-GKR sumcheck poly v1",
                    &(layer as u64, round as u64, &emitted),
                );
                let rho: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
                let _ = poly.eval(rho);
                let _ = emitted.eval(rho);
                sumcheck.push(emitted);
                rhos.push(rho);
            }

            (0..count)
                .map(|ci| [top_row[ci][0] * alphas[ci].inv(), top_row[ci][1]])
                .collect()
        } else {
        let (mut v0_vecs, mut v1_vecs): (Vec<Vec<EF>>, Vec<Vec<EF>>) = (0..count)
            .into_par_iter()
            .map(|ci| {
                let active_b0 = active_b0_per_ci[ci];
                let mut pairs = vec![[EF::zero(); 2]; active_b0];
                fill_r0_ci_strided(ci, 0, active_b0, 1, 0, &mut pairs);
                let mut v0_out = Vec::with_capacity(active_b0);
                let mut v1_out = Vec::with_capacity(active_b0);
                for [v0, v1] in pairs {
                    v0_out.push(v0);
                    v1_out.push(v1);
                }
                (v0_out, v1_out)
            })
            .unzip();

        // Rounds 1 .. main_rounds on compact working buffers (tiled `b`-outer when `fold_alpha`
        // multiplies by `tail_eq[b]` ONCE per `b` instead of `count` times -> -50% EF muls!).
        for round in 1..main_rounds {
            let half = 1usize << (main_rounds - 1 - round);
            let tail_eq = &eq_tables[main_rounds - 1 - round];
            let r_j = cur_r[round];
            let l0 = eq_prefix * (EF::one() - r_j);
            let l1_at_1 = eq_prefix * r_j;
            let need_g1 = l1_at_1.is_zero();

            let active_b_per_ci: Vec<usize> = (0..count)
                .map(|ci| v0_vecs[ci].len().div_ceil(2).min(half))
                .collect();
            let max_active_b = active_b_per_ci.iter().copied().max().unwrap_or(0);
            let uniform_b = active_b_per_ci
                .first()
                .copied()
                .filter(|&first| active_b_per_ci.iter().all(|&b| b == first));
            let shared_pad_eq_sum: Option<EF> = uniform_b.map(|ab| {
                if ab >= half {
                    EF::zero()
                } else {
                    tail_eq[ab..half]
                        .iter()
                        .copied()
                        .fold(EF::zero(), |a, b| a + b)
                }
            });

            let (mut g0, mut g1_fallback, a2) = if fold_alpha && max_active_b > 0 {
                let min_full_b = (0..count)
                    .map(|ci| (v0_vecs[ci].len() / 2).min(active_b_per_ci[ci]))
                    .min()
                    .unwrap_or(0);
                let tile_b = 512usize;
                let num_tiles = max_active_b.div_ceil(tile_b);
                let eval_tile = |tile_idx: usize| -> (EF, EF, EF) {
                    let start = tile_idx * tile_b;
                    let end = (start + tile_b).min(max_active_b);
                    let fast_end = end.min(min_full_b);
                    let mut s0 = EF::zero();
                    let mut s1 = EF::zero();
                    let mut sinf = EF::zero();
                    for b in start..fast_end {
                        let w = tail_eq[b];
                        let mut p0 = EF::zero();
                        let mut p1 = EF::zero();
                        let mut pinf = EF::zero();
                        for ci in 0..count {
                            let v0v = &v0_vecs[ci];
                            let v1v = &v1_vecs[ci];
                            let v0_0 = v0v[2 * b];
                            let v0_1 = v0v[2 * b + 1];
                            let v1_0 = v1v[2 * b];
                            let v1_1 = v1v[2 * b + 1];
                            p0 += v0_0 * v1_0;
                            pinf += (v0_1 - v0_0) * (v1_1 - v1_0);
                            if need_g1 {
                                p1 += v0_1 * v1_1;
                            }
                        }
                        s0 += w * p0;
                        sinf += w * pinf;
                        if need_g1 {
                            s1 += w * p1;
                        }
                    }
                    for b in start.max(fast_end)..end {
                        let w = tail_eq[b];
                        let mut p0 = EF::zero();
                        let mut p1 = EF::zero();
                        let mut pinf = EF::zero();
                        for ci in 0..count {
                            if b >= active_b_per_ci[ci] {
                                continue;
                            }
                            let v0v = &v0_vecs[ci];
                            let v1v = &v1_vecs[ci];
                            let pv0 = v0_pads[ci];
                            let pv1 = child_pads[ci];
                            let v0_0 = if 2 * b < v0v.len() { v0v[2 * b] } else { pv0 };
                            let v0_1 = if 2 * b + 1 < v0v.len() { v0v[2 * b + 1] } else { pv0 };
                            let v1_0 = if 2 * b < v1v.len() { v1v[2 * b] } else { pv1 };
                            let v1_1 = if 2 * b + 1 < v1v.len() { v1v[2 * b + 1] } else { pv1 };
                            p0 += v0_0 * v1_0;
                            pinf += (v0_1 - v0_0) * (v1_1 - v1_0);
                            if need_g1 {
                                p1 += v0_1 * v1_1;
                            }
                        }
                        s0 += w * p0;
                        sinf += w * pinf;
                        if need_g1 {
                            s1 += w * p1;
                        }
                    }
                    (s0, s1, sinf)
                };
                if count * max_active_b >= 2048 {
                    (0..num_tiles)
                        .into_par_iter()
                        .map(eval_tile)
                        .reduce(
                            || (EF::zero(), EF::zero(), EF::zero()),
                            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                        )
                } else {
                    (0..num_tiles).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ti| {
                        let v = eval_tile(ti);
                        (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
                    })
                }
            } else {
                let eval_ci_chunk = |ci: usize, start: usize, end: usize| -> (EF, EF, EF) {
                    let v0v = &v0_vecs[ci];
                    let v1v = &v1_vecs[ci];
                    let pad = child_pads[ci];
                    let active_b = active_b_per_ci[ci];
                    let end_clamped = end.min(active_b);
                    if start >= end_clamped {
                        return (EF::zero(), EF::zero(), EF::zero());
                    }
                    let mut s0 = EF::zero();
                    let mut s1 = EF::zero();
                    let mut sinf = EF::zero();
                    for b in start..end_clamped {
                        let w = tail_eq[b];
                        let v0_0 = if 2 * b < v0v.len() { v0v[2 * b] } else { pad };
                        let v0_1 = if 2 * b + 1 < v0v.len() { v0v[2 * b + 1] } else { pad };
                        let v1_0 = if 2 * b < v1v.len() { v1v[2 * b] } else { pad };
                        let v1_1 = if 2 * b + 1 < v1v.len() { v1v[2 * b + 1] } else { pad };
                        s0 += w * (v0_0 * v1_0);
                        sinf += w * ((v0_1 - v0_0) * (v1_1 - v1_0));
                        if need_g1 {
                            s1 += w * (v0_1 * v1_1);
                        }
                    }
                    let alpha = alphas[ci];
                    (
                        alpha * s0,
                        if need_g1 { alpha * s1 } else { EF::zero() },
                        alpha * sinf,
                    )
                };
                (0..count).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ci| {
                    let v = eval_ci_chunk(ci, 0, active_b_per_ci[ci]);
                    (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
                })
            };

            for ci in 0..count {
                let ab = active_b_per_ci[ci];
                if ab < half {
                    let eq_sum = shared_pad_eq_sum.unwrap_or_else(|| {
                        tail_eq[ab..half]
                            .iter()
                            .copied()
                            .fold(EF::zero(), |a, b| a + b)
                    });
                    let pad = child_pads[ci];
                    let contrib = alphas[ci] * (pad * pad) * eq_sum;
                    g0 += contrib;
                    if need_g1 {
                        g1_fallback += contrib;
                    }
                }
            }

            let a0 = g0;
            let g1 = if need_g1 {
                g1_fallback
            } else {
                (claim - l0 * a0) * l1_at_1.inv()
            };
            let a1 = g1 - a0 - a2;
            let l1 = l1_at_1 - l0;
            let poly = CubicPoly {
                c0: l0 * a0,
                c1: l0 * a1 + l1 * a0,
                c2: l0 * a2 + l1 * a1,
                c3: l1 * a2,
            };
            debug_assert_eq!(poly.boolean_sum(), claim);
            let emitted = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                let mk = &masks[layer - 1];
                let [ma, mb, md] = mk.terms[round];
                mask_suffix -= ma + mb + md;
                let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                CubicPoly {
                    c0: poly.c0 + zrho * mp.c0,
                    c1: poly.c1 + zrho * mp.c1,
                    c2: poly.c2 + zrho * mp.c2,
                    c3: poly.c3 + zrho * mp.c3,
                }
            } else {
                poly.clone()
            };
            debug_assert_eq!(emitted.boolean_sum(), masked_claim);

            child.append_message(
                b"Mult-GKR sumcheck poly v1",
                &(layer as u64, round as u64, &emitted),
            );
            let rho: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
            claim = poly.eval(rho);
            masked_claim = emitted.eval(rho);
            if let Some((masks, _, _)) = zk_cfg {
                let [ma, mb, md] = masks[layer - 1].terms[round];
                mask_prefix += rho * (ma + rho * (mb + rho * md));
            }
            eq_prefix *= eq_scalar(r_j, rho);
            sumcheck.push(emitted);
            rhos.push(rho);

            // Fold working buffers in place (ONLY `0..active_b`!).
            let fold_one = |(ci, (v0v, v1v)): (usize, (&mut Vec<EF>, &mut Vec<EF>))| {
                let pv0 = v0_pads[ci];
                let pv1 = child_pads[ci];
                let prev_len = v0v.len();
                let active_b = active_b_per_ci[ci];
                let full_b = (prev_len / 2).min(active_b);
                EF::fold_pairs_linear_inplace(v0v, full_b, rho);
                EF::fold_pairs_linear_inplace(v1v, full_b, rho);
                for b in full_b..active_b {
                    let a0 = if 2 * b < prev_len { v0v[2 * b] } else { pv0 };
                    let a1 = if 2 * b + 1 < prev_len { v0v[2 * b + 1] } else { pv0 };
                    v0v[b] = a0 + rho * (a1 - a0);
                    let b0 = if 2 * b < prev_len { v1v[2 * b] } else { pv1 };
                    let b1 = if 2 * b + 1 < prev_len { v1v[2 * b + 1] } else { pv1 };
                    v1v[b] = b0 + rho * (b1 - b0);
                }
                v0v.truncate(active_b);
                v1v.truncate(active_b);
            };
            if count * max_active_b >= 2048 {
                v0_vecs
                    .par_iter_mut()
                    .zip(v1_vecs.par_iter_mut())
                    .enumerate()
                    .for_each(fold_one);
            } else {
                v0_vecs
                    .iter_mut()
                    .zip(v1_vecs.iter_mut())
                    .enumerate()
                    .for_each(fold_one);
            }
        }

        if is_half_dup {
            // Final round `round = layer - 1`: second half equals first half, so `dv0 = dv1 = 0`
            // and folding by `rho` leaves `[v0_0, v1_0]` unchanged in `O(count)` time!
            let round = layer - 1;
            let r_j = cur_r[round];
            let l0 = eq_prefix * (EF::one() - r_j);
            let l1_at_1 = eq_prefix * r_j;
            let l1 = l1_at_1 - l0;
            let mut a0 = EF::zero();
            for ci in 0..count {
                let pv0 = v0_pads[ci];
                let pv1 = child_pads[ci];
                let e0 = v0_vecs[ci].first().copied().unwrap_or(pv0);
                let e1 = v1_vecs[ci].first().copied().unwrap_or(pv1);
                a0 += if fold_alpha { e0 * e1 } else { alphas[ci] * (e0 * e1) };
            }
            let poly = CubicPoly {
                c0: l0 * a0,
                c1: l1 * a0,
                c2: EF::zero(),
                c3: EF::zero(),
            };
            debug_assert_eq!(poly.boolean_sum(), claim);
            let emitted = if let (Some((masks, _, _)), Some(zrho)) = (zk_cfg, zk_rho) {
                let mk = &masks[layer - 1];
                let [ma, mb, md] = mk.terms[round];
                mask_suffix -= ma + mb + md;
                let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                CubicPoly {
                    c0: poly.c0 + zrho * mp.c0,
                    c1: poly.c1 + zrho * mp.c1,
                    c2: poly.c2 + zrho * mp.c2,
                    c3: poly.c3 + zrho * mp.c3,
                }
            } else {
                poly.clone()
            };
            debug_assert_eq!(emitted.boolean_sum(), masked_claim);
            child.append_message(
                b"Mult-GKR sumcheck poly v1",
                &(layer as u64, round as u64, &emitted),
            );
            let rho: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
            let _ = poly.eval(rho);
            let _ = emitted.eval(rho);
            sumcheck.push(emitted);
            rhos.push(rho);
        }

        (0..count)
            .map(|ci| {
                let pv0 = v0_pads[ci];
                let pv1 = child_pads[ci];
                let e0_scaled = if v0_vecs[ci].is_empty() { pv0 } else { v0_vecs[ci][0] };
                let e0 = if fold_alpha { e0_scaled * alphas[ci].inv() } else { e0_scaled };
                let e1 = if v1_vecs[ci].is_empty() { pv1 } else { v1_vecs[ci][0] };
                [e0, e1]
            })
            .collect()
        }
        };

        all_rhos.push(rhos.clone());
        child.append_message(b"Mult-GKR child evals v1", &(layer as u64, &child_evals));
        let mu: EF = child.get_challenge(b"Mult-GKR layer fold mu");
        let one_minus_mu = EF::one() - mu;
        let mut next_r = Vec::with_capacity(layer + 1);
        next_r.push(mu);
        next_r.extend_from_slice(&rhos);
        cur_r = next_r;
        cur_v_claims = child_evals
            .iter()
            .map(|&[v0, v1]| one_minus_mu * v0 + mu * v1)
            .collect();
        layers.push(LayerProof {
            sumcheck,
            child_evals,
        });
        if !tree_up_to_layer[layer].is_empty() {
            let dead_parent = std::mem::take(&mut tree_up_to_layer[layer]);
            if dead_parent.first().map_or(0, Vec::len) >= 4096 {
                dead_parent.into_par_iter().for_each(drop);
            }
        }
    }
    if flat_cur_pairs.capacity() >= 4096 || flat_next_pairs.capacity() >= 4096 {
        rayon::join(|| drop(flat_cur_pairs), || drop(flat_next_pairs));
    }
    drop(tree_v);
    drop(leaf_v);
    statistics.sumcheck += timer.elapsed();

    // 5. Evaluate every used original source column at the single pulled terminal query `r_n`
    //    via direct split-`eq` `EF::dot_base` (replacing dense `width x width` matrix folds).
    let timer = std::time::Instant::now();
    let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
        .map_err(convert)?;
    let raw_source_values: Vec<Vec<F>> = if let Some(u8_cols) = compact_u8_half_dup {
        bridge::evaluate_many_scalar_direct_u8_half_dup::<F, EF>(u8_cols, &used, k, &cur_r)
            .map_err(convert)?
    } else if sources[0].parameters.num_vars() >= 1 {
        bridge::evaluate_many_scalar_direct::<F, EF>(&witness, &used, k, &cur_r)
            .map_err(convert)?
    } else {
        (0..sources.len())
            .into_par_iter()
            .map(|i| {
                if used[i] {
                    witness[i].evaluate(&pulled.query).map_err(convert)
                } else {
                    Ok(vec![F::zero(); k])
                }
            })
            .collect::<Result<Vec<_>, Error>>()?
    };
    let source_values: Vec<Vec<F>> = raw_source_values
        .into_iter()
        .enumerate()
        .map(|(i, raw)| {
            if used[i] {
                sources[i].parameters.normalize_values(raw)
            } else {
                raw
            }
        })
        .collect();

    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let mut g_val = EF::zero();
        if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
            let mut lin = EF::from_base(vl.constant);
            for &(coeff, slot) in &vl.terms {
                let applied = pulled.apply(&source_values[slot], k).map_err(convert)?;
                lin += EF::from_base(coeff) * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
            }
            g_val = c.powers[0] * lin;
        } else {
            for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                let applied = pulled.apply(&source_values[slot], k).map_err(convert)?;
                g_val += w * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
            }
        }
        if cur_v_claims[ci] != c.r + g_val {
            return Err(error("mult-gkr terminal leaf evaluation mismatch"));
        }
    }
    statistics.terminal_evaluation += timer.elapsed();

    child.append_message(b"Mult-GKR terminal sources v1", &source_values);
    finish_child(parent, &mut child);
    let reps = unique_used_sources::<F, H, P>(&public, &used, &source_values)?;
    let pp0 = sources[reps[0]].parameters;
    let mut norm_query_opt = None;
    let mut values_per_root = Vec::with_capacity(reps.len());
    for &idx in &reps {
        let (q, v) = pp0
            .normalize_claim(pulled.query.clone(), source_values[idx].clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values_per_root.push(vec![v]);
    }
    let norm_query = norm_query_opt.unwrap();

    Ok((
        Proof {
            multiplicities,
            top_evals,
            layers,
            source_values,
            source_opening: (),
        },
        all_rhos,
        cur_r,
        (reps, vec![norm_query], values_per_root),
    ))
}

#[allow(clippy::too_many_arguments)]
fn verify_inner_algebra<F, EF, H, P, M>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    proof: &Proof<F, EF, M>,
    zk_cfg: Option<(H::Output, &[EF], &[EF])>,
) -> Result<(Vec<Vec<EF>>, Vec<EF>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let requests = canonical_requests::<F, H, P>(
        requests,
        sources
            .first()
            .ok_or_else(|| error("empty mult-gkr registry"))?
            .parameters,
    )?;
    let requests = &requests[..];
    if !virtual_linear.is_empty() {
        if virtual_linear.len() != requests.len() {
            return Err(error("mult-gkr virtual linear request count mismatch"));
        }
        for (req, vl_opt) in requests.iter().zip(virtual_linear) {
            if let Some(vl) = vl_opt {
                if req.config.num_columns() != 1
                    || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                {
                    return Err(error("mult-gkr virtual linear column shape"));
                }
            }
        }
        parent.append_message(b"canonical mult-gkr virtual linear v1", &virtual_linear);
    }
    let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, sources, requests)?;
    let used = used_slots(sources.len(), requests, virtual_linear);
    let size = 1u64 << n;

    if proof.multiplicities.len() != requests.len()
        || proof
            .multiplicities
            .iter()
            .zip(requests)
            .any(|(m, r)| m.len() != r.config.table().len())
        || proof.top_evals.len() != count
        || proof.layers.len() != n.saturating_sub(1)
        || proof.source_values.len() != sources.len()
    {
        return Err(error("mult-gkr lookup proof shape mismatch"));
    }
    // Check exact integer sum `sum_t m_t == 2^n` in `Z` (zero mod-p wraparound!).
    for m in &proof.multiplicities {
        let total: u64 = m.iter().map(|&x| x as u64).sum();
        if total != size {
            return Err(error("mult-gkr integer multiplicity sum mismatch"));
        }
    }

    let mut child = child_mult::<F, EF>(parent, &proof.multiplicities);
    let challenges = all_challenges(&mut child, requests);

    // 1. Check layer-0 grand product `v0 * v1 == prod_t (r + T_t)^{m_t}`.
    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let [v0, v1] = proof.top_evals[ci];
        let expected_prod = table_product::<F, EF>(
            c,
            requests[*req_idx].config.table(),
            &proof.multiplicities[*req_idx],
        );
        if v0 * v1 != expected_prod {
            return Err(error("mult-gkr top product check failed"));
        }
    }
    child.append_message(b"Mult-GKR top evals v1", &proof.top_evals);
    let mu0: EF = child.get_challenge(b"Mult-GKR layer fold mu");
    let one_minus_mu0 = EF::one() - mu0;
    let mut cur_r: Vec<EF> = vec![mu0];
    let mut cur_v_claims: Vec<EF> = proof
        .top_evals
        .iter()
        .map(|&[v0, v1]| one_minus_mu0 * v0 + mu0 * v1)
        .collect();

    // 2. Verify layers k = 1 .. n - 1.
    let mut all_rhos: Vec<Vec<EF>> = Vec::with_capacity(proof.layers.len());
    let zk_rho: Option<EF> = if let Some((mask_root, mask_sums, mask_evals)) = zk_cfg {
        if mask_sums.len() != proof.layers.len() || mask_evals.len() != proof.layers.len() {
            return Err(error("mult-gkr zk mask count mismatch"));
        }
        child.append_message(b"Mult-GKR HyperPlonk ZK mask root v1", &(mask_root, mask_sums));
        Some(child.get_challenge(b"Mult-GKR HyperPlonk ZK mask rho"))
    } else {
        None
    };
    for (layer_idx, lp) in proof.layers.iter().enumerate() {
        let layer = layer_idx + 1;
        if lp.sumcheck.len() != layer || lp.child_evals.len() != count {
            return Err(error("mult-gkr layer proof shape mismatch"));
        }
        let batch_alpha: EF = child.get_challenge(b"Mult-GKR layer batch alpha");
        let mut alphas = Vec::with_capacity(count);
        let mut cur_a = EF::one();
        let mut claim = EF::zero();
        for ci in 0..count {
            alphas.push(cur_a);
            claim += cur_a * cur_v_claims[ci];
            cur_a *= batch_alpha;
        }
        if let (Some((_, mask_sums, _)), Some(zrho)) = (zk_cfg, zk_rho) {
            claim += zrho * mask_sums[layer_idx];
        }

        let mut rhos = Vec::with_capacity(layer);
        for (round, poly) in lp.sumcheck.iter().enumerate() {
            if poly.boolean_sum() != claim {
                return Err(error("mult-gkr layer sumcheck recurrence failed"));
            }
            child.append_message(
                b"Mult-GKR sumcheck poly v1",
                &(layer as u64, round as u64, poly),
            );
            let rho: EF = child.get_challenge(b"Mult-GKR sumcheck rho");
            claim = poly.eval(rho);
            rhos.push(rho);
        }

        let eq_val = cur_r
            .iter()
            .zip(&rhos)
            .fold(EF::one(), |acc, (&a, &b)| acc * eq_scalar(a, b));
        let mut inner_val = EF::zero();
        for ci in 0..count {
            let [v0, v1] = lp.child_evals[ci];
            inner_val += alphas[ci] * (v0 * v1);
        }
        let expected_final = if let (Some((_, _, mask_evals)), Some(zrho)) = (zk_cfg, zk_rho) {
            eq_val * inner_val + zrho * mask_evals[layer_idx]
        } else {
            eq_val * inner_val
        };
        if expected_final != claim {
            return Err(error("mult-gkr layer terminal sumcheck check failed"));
        }
        all_rhos.push(rhos.clone());

        child.append_message(b"Mult-GKR child evals v1", &(layer as u64, &lp.child_evals));
        let mu: EF = child.get_challenge(b"Mult-GKR layer fold mu");
        let one_minus_mu = EF::one() - mu;
        let mut next_r = Vec::with_capacity(layer + 1);
        next_r.push(mu);
        next_r.extend_from_slice(&rhos);
        cur_r = next_r;
        cur_v_claims = lp
            .child_evals
            .iter()
            .map(|&[v0, v1]| one_minus_mu * v0 + mu * v1)
            .collect();
    }

    // 3. Verify terminal leaf claims against `source_values`.
    for (i, (v, s)) in proof.source_values.iter().zip(sources).enumerate() {
        if v.len() != k {
            return Err(error("mult-gkr source value width mismatch"));
        }
        s.parameters.validate_values(v).map_err(convert)?;
        if !used[i] && v.iter().any(|&x| x != F::zero()) {
            return Err(error("mult-gkr unused source value must be zero"));
        }
    }
    let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
        .map_err(convert)?;
    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let mut g_val = EF::zero();
        if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
            let mut lin = EF::from_base(vl.constant);
            for &(coeff, slot) in &vl.terms {
                let applied = pulled.apply(&proof.source_values[slot], k).map_err(convert)?;
                lin += EF::from_base(coeff) * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
            }
            g_val = c.powers[0] * lin;
        } else {
            for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                let applied = pulled.apply(&proof.source_values[slot], k).map_err(convert)?;
                g_val += w * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
            }
        }
        if cur_v_claims[ci] != c.r + g_val {
            return Err(error("mult-gkr terminal leaf check failed"));
        }
    }

    child.append_message(b"Mult-GKR terminal sources v1", &proof.source_values);
    finish_child(parent, &mut child);
    let reps = unique_used_sources::<F, H, P>(sources, &used, &proof.source_values)?;
    let pp0 = sources[reps[0]].parameters;
    let mut norm_query_opt = None;
    let mut values_per_root = Vec::with_capacity(reps.len());
    for &idx in &reps {
        let (q, v) = pp0
            .normalize_claim(pulled.query.clone(), proof.source_values[idx].clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values_per_root.push(vec![v]);
    }
    let norm_query = norm_query_opt.unwrap();
    Ok((all_rhos, cur_r, (reps, vec![norm_query], values_per_root)))
}

struct StackedVirtualPcs<'a, P> {
    base: &'a P,
    num_vars: usize,
    width: usize,
}

impl<F, H, P> CanonicalPcs<F, H> for StackedVirtualPcs<'_, P>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type State = PackedTable<F>;
    type BatchProof = ();
    type SingleProof = ();
    type MultiRootProof = ();
    type Error = Error;

    const LINEAR_DOMAIN: &'static [u8] = P::LINEAR_DOMAIN;
    const NTT_DOMAIN: &'static [u8] = P::NTT_DOMAIN;
    const RELATION_DOMAIN: &'static [u8] = P::RELATION_DOMAIN;
    const ACCUMULATOR_DOMAIN: &'static [u8] = P::ACCUMULATOR_DOMAIN;
    const REGISTRY_DOMAIN: &'static [u8] = P::REGISTRY_DOMAIN;
    const CLAIM_DOMAIN: &'static [u8] = P::CLAIM_DOMAIN;
    const SEAL_DOMAIN: &'static [u8] = P::SEAL_DOMAIN;

    fn num_vars(&self) -> usize {
        self.num_vars
    }
    fn width(&self) -> usize {
        self.width
    }
    fn context(&self) -> Result<H::Output, Self::Error> {
        let base_ctx = self.base.context().map_err(convert)?;
        let mut h = H::new();
        h.update_hash_value(b"HasteBoots StackedVirtualPcs ctx v16");
        h.update_hash_value(base_ctx.as_ref());
        h.update_hash_value(&(self.num_vars as u64).to_le_bytes());
        h.update_hash_value(&(self.width as u64).to_le_bytes());
        Ok(h.output_reset())
    }
    fn normalize_claim(
        &self,
        query: Vec<algebra::matrix_weighted::MatrixPair<F>>,
        values: Vec<F>,
    ) -> Result<(Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<F>), Self::Error> {
        Ok((query, self.base.normalize_values(values)))
    }
    fn normalize_values(&self, values: Vec<F>) -> Vec<F> {
        self.base.normalize_values(values)
    }
    fn validate_values(&self, values: &[F]) -> Result<(), Self::Error> {
        self.base.validate_values(values).map_err(convert)
    }
    fn table(state: &Self::State) -> &PackedTable<F> {
        state
    }
    fn open(
        &self,
        _t: &mut Transcript<F>,
        _root: &Commitment<H::Output>,
        _state: &Self::State,
        _query: &[algebra::matrix_weighted::MatrixPair<F>],
        _value: &[F],
    ) -> Result<(), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
    fn verify(
        &self,
        _t: &mut Transcript<F>,
        _root: &Commitment<H::Output>,
        _query: &[algebra::matrix_weighted::MatrixPair<F>],
        _value: &[F],
        _proof: &(),
    ) -> Result<(), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
    fn commit<R: Rng + CryptoRng>(
        &self,
        _table: &PackedTable<F>,
        _rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
    fn open_many(
        &self,
        _t: &mut Transcript<F>,
        _root: &Commitment<H::Output>,
        _state: &Self::State,
        _queries: &[Vec<algebra::matrix_weighted::MatrixPair<F>>],
        _values: &[Vec<F>],
    ) -> Result<(), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
    fn verify_many(
        &self,
        _t: &mut Transcript<F>,
        _root: &Commitment<H::Output>,
        _queries: &[Vec<algebra::matrix_weighted::MatrixPair<F>>],
        _values: &[Vec<F>],
        _proof: &(),
    ) -> Result<(), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
    fn open_multi_root(
        &self,
        _t: &mut Transcript<F>,
        _roots: &[&Commitment<H::Output>],
        _states: &[&Self::State],
        _queries: &[Vec<algebra::matrix_weighted::MatrixPair<F>>],
        _values_per_root: &[Vec<Vec<F>>],
    ) -> Result<(), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
    fn verify_multi_root(
        &self,
        _t: &mut Transcript<F>,
        _roots: &[&Commitment<H::Output>],
        _queries: &[Vec<algebra::matrix_weighted::MatrixPair<F>>],
        _values_per_root: &[Vec<Vec<F>>],
        _proof: &(),
    ) -> Result<(), Self::Error> {
        Err(error("StackedVirtualPcs is deferred-only"))
    }
}

fn stacked_virtual_slot_commitments<H: Hash>(
    stacked_ctx: &H::Output,
    num_slots: usize,
) -> Vec<Commitment<H::Output>> {
    (0..num_slots)
        .map(|slot| {
            let mut h = H::new();
            h.update_hash_value(b"HasteBoots StackedVirtualPcs slot v16");
            h.update_hash_value(stacked_ctx.as_ref());
            h.update_hash_value(&(slot as u64).to_le_bytes());
            Commitment {
                root: h.output_reset(),
            }
        })
        .collect()
}

/// Prove ONE fused Multiplicative-GKR instance over `stacked_tables` (`stacked_vars = base_vars + ell`),
/// returning `(proof, cur_r)` where `cur_r` is the `(stacked_vars + log2(width))`-dimensional extension
/// challenge point so the caller can reduce `proof.source_values` to ONE shared query on the individual
/// `base_vars`-variable per-gate commitments!
#[allow(clippy::too_many_arguments)]
pub fn prove_stacked_virtual_with_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    base_pp: &P,
    stacked_vars: usize,
    stacked_tables: &[PackedTable<F>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(Proof<F, EF, ()>, Vec<EF>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let width = base_pp.width();
    let lane_bits = width
        .checked_ilog2()
        .ok_or_else(|| error("stacked mult-gkr width"))? as usize;
    let src_pcs = StackedVirtualPcs {
        base: base_pp,
        num_vars: stacked_vars,
        width,
    };
    let helper_pcs = StackedVirtualPcs {
        base: base_pp,
        num_vars: stacked_vars + lane_bits,
        width,
    };
    let ctx = <StackedVirtualPcs<'_, P> as CanonicalPcs<F, H>>::context(&src_pcs)?;
    let virtual_commits = stacked_virtual_slot_commitments::<H>(&ctx, stacked_tables.len());
    let oracles: Vec<CanonicalProverOracle<'_, F, H, StackedVirtualPcs<'_, P>>> = virtual_commits
        .iter()
        .zip(stacked_tables.iter())
        .map(|(commitment, state)| CanonicalProverOracle {
            parameters: &src_pcs,
            commitment,
            state,
        })
        .collect();
    let oracle_refs: Vec<_> = oracles.iter().collect();
    let (proof, _all_rhos, cur_r, _claims) =
        prove_inner_algebra::<F, EF, H, StackedVirtualPcs<'_, P>, R>(
            parent,
            &helper_pcs,
            &oracle_refs,
            requests,
            virtual_linear,
            statistics,
            rng,
            None,
            None,
        )?;
    Ok((proof, cur_r))
}

/// Verify ONE fused Multiplicative-GKR instance over `num_slots` virtual stacked tables,
/// returning the terminal extension point `cur_r` (`len = stacked_vars + log2(width)`).
pub fn verify_stacked_virtual<F, EF, H, P>(
    parent: &mut Transcript<F>,
    base_pp: &P,
    stacked_vars: usize,
    num_slots: usize,
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    proof: &Proof<F, EF, ()>,
) -> Result<Vec<EF>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let width = base_pp.width();
    let lane_bits = width
        .checked_ilog2()
        .ok_or_else(|| error("stacked mult-gkr width"))? as usize;
    let src_pcs = StackedVirtualPcs {
        base: base_pp,
        num_vars: stacked_vars,
        width,
    };
    let helper_pcs = StackedVirtualPcs {
        base: base_pp,
        num_vars: stacked_vars + lane_bits,
        width,
    };
    let ctx = <StackedVirtualPcs<'_, P> as CanonicalPcs<F, H>>::context(&src_pcs)?;
    let virtual_commits = stacked_virtual_slot_commitments::<H>(&ctx, num_slots);
    let oracles: Vec<CanonicalVerifierOracle<'_, H::Output, StackedVirtualPcs<'_, P>>> =
        virtual_commits
            .iter()
            .map(|commitment| CanonicalVerifierOracle {
                parameters: &src_pcs,
                commitment,
            })
            .collect();
    let (_all_rhos, cur_r, _claims) =
        verify_inner_algebra::<F, EF, H, StackedVirtualPcs<'_, P>, _>(
            parent,
            &helper_pcs,
            &oracles,
            requests,
            virtual_linear,
            proof,
            None,
        )?;
    Ok(cur_r)
}
