//! Zero-helper-commitment batched LogUp-GKR (`refs/2023-1284.pdf`, Section 3.1-3.2,
//! Proposition 1) with Gruen/Dao-Thaler `eq`-tensor factored degree-3 sumcheck
//! (`refs/2026-587.pdf`, Section 4).
//!
//! Eliminates all auxiliary reciprocal helper commitments and openings: proves
//! `sum_{j < L} 1 / (r + g_c(j)) = sum_t m_t / (r + t)` for all requests `c`
//! simultaneously via a shared projective binary addition tree and authenticates
//! each used source column ONCE at the single terminal point `r_n`.
use super::*;
pub use crate::packed_extension_lookup::deferred::Request;
use crate::packed_extension_lookup::shared::{all_challenges, child_shared};
use algebra::AsInto;
use rayon::prelude::*;

pub use committed::{
    CommittedZkMaskedProof, HvzkCommittedProof, ProverBlindedGkrClaims, VerifierBlindedGkrClaims,
    prove_deferred_committed_zk_masked_with_virtual_pow_statistics,
    prove_deferred_hvzk_with_virtual_statistics,
    verify_deferred_committed_zk_masked_with_virtual_pow, verify_deferred_hvzk_with_virtual,
};

/// Degree-3 univariate sumcheck polynomial `c0 + c1*X + c2*X^2 + c3*X^3`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CubicPoly<EF: Field> {
    /// Constant term `c0`.
    pub c0: EF,
    /// Linear term `c1`.
    pub c1: EF,
    /// Quadratic term `c2`.
    pub c2: EF,
    /// Cubic term `c3`.
    pub c3: EF,
}

impl<EF: Field> CubicPoly<EF> {
    #[inline]
    pub fn eval(&self, x: EF) -> EF {
        self.c0 + x * (self.c1 + x * (self.c2 + x * self.c3))
    }

    #[inline]
    pub fn boolean_sum(&self) -> EF {
        self.c0 + self.c0 + self.c1 + self.c2 + self.c3
    }
}

/// One GKR layer transition (`k -> k + 1`): `k`-variable degree-3 sumcheck plus
/// per-request child evaluations `(p(0, rho), p(1, rho), q(0, rho), q(1, rho))`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LayerProof<EF: Field> {
    /// `k` degree-3 univariate sumcheck polynomials for layer `k`.
    pub sumcheck: Vec<CubicPoly<EF>>,
    /// Per-request child evaluations `[p_{k+1}(0, rho), p_{k+1}(1, rho), q_{k+1}(0, rho), q_{k+1}(1, rho)]`.
    pub child_evals: Vec<[EF; 4]>,
}

/// Optional virtual affine column `constant + sum_m coeff_m * sources[slot_m]`
/// evaluated directly from already-committed source tables with ZERO extra PCS commitment.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualLinear<F: Field> {
    /// Constant offset `c_0`.
    pub constant: F,
    /// Linear terms `(coeff_m, source_slot_m)`.
    pub terms: Vec<(F, usize)>,
}

/// Complete batched LogUp-GKR proof with zero helper commitments or helper openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F: Field, EF: Field, M> {
    /// Per-request multiplicities, fixed before compression challenges.
    pub multiplicities: Vec<Vec<F>>,
    /// Top layer (`k = 1`) projective outputs `[p_1(0), p_1(1), q_1(0), q_1(1)]` per request.
    pub top_evals: Vec<[EF; 4]>,
    /// GKR layer proofs for `k = 1..n-1`.
    pub layers: Vec<LayerProof<EF>>,
    /// One common-query claim per original source registry slot at terminal point `r_n`.
    pub source_values: Vec<Vec<F>>,
    /// All used source obligations authenticated in one multi-root opening at `r_n`.
    pub source_opening: M,
}

/// Zero-Knowledge LogUp-GKR proof where EVERY `CubicPoly` in `inner.layers` is genuinely
/// masked by `zk_rho * mask.round_poly(...)` (`refs/2022-1355.pdf`, Appendix A.3) and
/// authenticated by a batched ZK-WHIR opening (`mask_proof`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkMaskedProof<F: Field, EF: Field, O, M> {
    /// LogUp-GKR proof whose `layers[k].sumcheck` polynomials are HyperPlonk-masked.
    pub inner: Proof<F, EF, M>,
    /// Batched ZK-WHIR opening proof authenticating the separable degree-3 layer masks.
    pub mask_proof: zk::ZkLayerMaskProof<F, EF, O>,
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
        return Err(error("gkr lookup registry/request dimensions"));
    }
    if sources.iter().any(|s| {
        s.parameters.num_vars() != sources[0].parameters.num_vars()
            || s.parameters.width() != sources[0].parameters.width()
    }) {
        return Err(error("gkr lookup registry geometry"));
    }
    parent.append_message(b"canonical gkr extension lookups v1", &requests);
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
            return Err(error("gkr lookup geometry"));
        }
        geometry = Some(current);
        count = count
            .checked_add(request.config.repetitions())
            .ok_or_else(|| error("gkr lookup repetitions overflow"))?;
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
    for (req_idx, r) in requests.iter().enumerate() {
        if let Some(Some(vl)) = virtual_linear.get(req_idx) {
            for &(_, slot) in &vl.terms {
                if slot < sources {
                    used[slot] = true;
                }
            }
        } else {
            for &slot in &r.source_slots {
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
    F: PrimeField + Serialize,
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
                return Err(error("gkr multi-root requires uniform source parameters"));
            }
        } else {
            base_context = Some(context);
        }
        if let Some((j, _)) = representatives
            .iter()
            .find(|(j, c)| *c == context && sources[*j].commitment.root == source.commitment.root)
        {
            if values[*j] != values[i] {
                return Err(error("inconsistent gkr source alias"));
            }
        } else {
            representatives.push((i, context));
        }
    }
    if representatives.is_empty() {
        return Err(error("gkr lookup has no used sources"));
    }
    Ok(representatives.into_iter().map(|(i, _)| i).collect())
}

/// Precompute suffix equality tables `eq_tables[s] = eq(r[k - s .. k], .)` in little-endian
/// order (`refs/2026-587.pdf`, Section 4) so no equality table folding is needed during sumcheck.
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

/// Prove batched LogUp-GKR (`refs/2023-1284.pdf`) with zero helper commitments or openings.
pub fn prove<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    rng: &mut R,
) -> Result<Proof<F, EF, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_with_statistics::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        &mut ProverStatistics::default(),
        rng,
    )
}

/// Prove batched LogUp-GKR with phase counters (`commitment` is always zero).
pub fn prove_with_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<Proof<F, EF, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let (proof, _) = prove_inner::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        &[],
        statistics,
        rng,
        None,
    )?;
    Ok(proof)
}

/// Prove batched LogUp-GKR with optional virtual affine columns (zero extra commitments).
pub fn prove_with_virtual_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<Proof<F, EF, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let (proof, _) = prove_inner::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        None,
    )?;
    Ok(proof)
}

/// Prove batched LogUp-GKR with TRUE inline HyperPlonk Appendix A.3 (`refs/2022-1355.pdf`)
/// degree-3 masking on EVERY emitted GKR sumcheck polynomial, authenticated by ZK-WHIR.
pub fn prove_zk_masked_with_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    blowup: usize,
    initial_queries: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        &[],
        blowup,
        initial_queries,
        0,
        statistics,
        rng,
    )
}

/// Prove batched LogUp-GKR with TRUE inline HyperPlonk masking and explicit `pow_bits`.
#[allow(clippy::too_many_arguments)]
pub fn prove_zk_masked_with_pow_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        &[],
        blowup,
        initial_queries,
        pow_bits,
        statistics,
        rng,
    )
}

/// Prove batched LogUp-GKR with TRUE inline HyperPlonk masking and optional virtual affine columns.
pub fn prove_zk_masked_with_virtual_statistics<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    blowup: usize,
    initial_queries: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        blowup,
        initial_queries,
        0,
        statistics,
        rng,
    )
}

/// Prove batched LogUp-GKR with TRUE inline HyperPlonk masking, optional virtual affine columns,
/// explicit `pow_bits`, and a framed child transcript linked to `parent` (preventing Weak FS).
#[allow(clippy::too_many_arguments)]
pub fn prove_zk_masked_with_virtual_pow_statistics<F, EF, H, P, R>(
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
) -> Result<ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>, Error>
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
    let (inner, all_rhos) = prove_inner::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        Some((&masks, &layer_sums, mask_root)),
    )?;
    let mask_proof = if parent.is_classical() {
        let mut zk_t = parent
            .fork_classical_extension::<F, EF>(
                b"LogUp-GKR HyperPlonk ZK mask open v2",
                b"HyperPlonk ZK LogUp-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask root v2", &mask_root);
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
        parent.get_challenge_bytes(b"LogUp-GKR HyperPlonk ZK mask seed v2", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask open v2", &(seed, mask_root));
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
    Ok(ZkMaskedProof { inner, mask_proof })
}

/// Deferred opening claims emitted by LogUp-GKR:
/// `(representative_slot_indices, queries, values_per_root)` ready to be mapped into a
/// cross-stage deferred Role-0 PCS opening.
pub type DeferredClaims<F> = (
    Vec<usize>,
    Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>,
    Vec<Vec<Vec<F>>>,
);

/// Prove batched LogUp-GKR with optional virtual affine columns WITHOUT executing the
/// Role-0 PCS opening yet (returning `DeferredClaims<F>` for cross-stage batching).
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
    let (proof, _, claims) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        None,
    )?;
    Ok((proof, claims))
}

/// Prove batched LogUp-GKR with TRUE inline HyperPlonk masking, optional virtual affine columns,
/// explicit `pow_bits`, and framed child transcript WITHOUT executing the Role-0 PCS opening yet.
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
    let (inner, all_rhos, claims) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        Some((&masks, &layer_sums, mask_root)),
    )?;
    let mask_proof = if parent.is_classical() {
        let mut zk_t = parent
            .fork_classical_extension::<F, EF>(
                b"LogUp-GKR HyperPlonk ZK mask open v2",
                b"HyperPlonk ZK LogUp-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask root v2", &mask_root);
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
        parent.get_challenge_bytes(b"LogUp-GKR HyperPlonk ZK mask seed v2", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask open v2", &(seed, mask_root));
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

fn prove_inner<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    rng: &mut R,
    zk_cfg: Option<(&[zk::ZkLayerMask<EF>], &[EF], H::Output)>,
) -> Result<(Proof<F, EF, P::MultiRootProof>, Vec<Vec<EF>>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let (alg_proof, all_rhos, (reps, queries, values_per_root)) = prove_inner_algebra::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        statistics,
        rng,
        zk_cfg,
    )?;
    let timer = std::time::Instant::now();
    let pp0 = sources[reps[0]].parameters;
    let roots: Vec<_> = reps.iter().map(|&idx| sources[idx].commitment).collect();
    let states: Vec<_> = reps.iter().map(|&idx| sources[idx].state).collect();
    let source_opening = pp0
        .open_multi_root(parent, &roots, &states, &queries, &values_per_root)
        .map_err(convert)?;
    statistics.openings += timer.elapsed();
    Ok((
        Proof {
            multiplicities: alg_proof.multiplicities,
            top_evals: alg_proof.top_evals,
            layers: alg_proof.layers,
            source_values: alg_proof.source_values,
            source_opening,
        },
        all_rhos,
    ))
}

fn prove_inner_algebra<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    _rng: &mut R,
    zk_cfg: Option<(&[zk::ZkLayerMask<EF>], &[EF], H::Output)>,
) -> Result<(Proof<F, EF, ()>, Vec<Vec<EF>>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let timer = std::time::Instant::now();
    let witness: Vec<&PackedTable<F>> = sources.iter().map(|s| s.table()).collect();
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let requests = canonical_requests::<F, H, P>(
        requests,
        sources
            .first()
            .ok_or_else(|| error("empty gkr registry"))?
            .parameters,
    )?;
    let requests = &requests[..];
    if !virtual_linear.is_empty() {
        if virtual_linear.len() != requests.len() {
            return Err(error("gkr virtual linear request count mismatch"));
        }
        for (req, vl_opt) in requests.iter().zip(virtual_linear) {
            if let Some(vl) = vl_opt {
                if req.config.num_columns() != 1
                    || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                {
                    return Err(error("gkr virtual linear column shape"));
                }
            }
        }
        parent.append_message(b"canonical gkr virtual linear v1", &virtual_linear);
    }
    let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, &public, requests)?;
    let used = used_slots(sources.len(), requests, virtual_linear);

    for (table, source) in witness.iter().zip(sources) {
        table.validate().map_err(convert)?;
        if table.num_vars() != source.parameters.num_vars() || table.width() != k {
            return Err(error("gkr lookup source witness shape"));
        }
    }

    // 1. Compute multiplicities in parallel across all requests.
    //    Use a direct L1-resident LUT for small decomposition tables (digit < 256, borrows in {0,1})
    //    instead of millions of HashMap lookups.
    let raw_multiplicities: Vec<Vec<F>> = requests
        .par_iter()
        .enumerate()
        .map(|(req_idx, request)| {
            let table = request.config.table();
            let slots = &request.source_slots;
            let logical_len = request.config.logical_len();
            let mut counts_u64 = vec![0u64; table.len()];
            if let Some(Some(vl)) = virtual_linear.get(req_idx) {
                let slices: Vec<(F, &[F])> = vl
                    .terms
                    .iter()
                    .map(|&(coeff, slot)| (coeff, witness[slot].values()))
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
                    for row in 0..logical_len {
                        let mut acc = vl.constant;
                        for &(coeff, sl) in &slices {
                            if coeff == F::one() {
                                acc += sl[row];
                            } else if coeff == -F::one() {
                                acc -= sl[row];
                            } else {
                                acc += coeff * sl[row];
                            }
                        }
                        let v: u128 = acc.canonicalized().value().as_into();
                        let idx = if v < 2048 { lut[v as usize] } else { u16::MAX };
                        if idx == u16::MAX {
                            return Err(error("gkr virtual linear value outside public table"));
                        }
                        counts_u64[idx as usize] += 1;
                    }
                } else {
                    let index: HashMap<F, usize> = table
                        .iter()
                        .enumerate()
                        .map(|(i, t)| (t[0].canonicalized(), i))
                        .collect();
                    for row in 0..logical_len {
                        let mut acc = vl.constant;
                        for &(coeff, sl) in &slices {
                            acc += coeff * sl[row];
                        }
                        let at = *index
                            .get(&acc.canonicalized())
                            .ok_or_else(|| error("gkr virtual linear value outside public table"))?;
                        counts_u64[at] += 1;
                    }
                }
                let counts: Vec<F> = counts_u64
                    .into_iter()
                    .map(|c| F::new((c as usize).as_into()))
                    .collect();
                return Ok(counts);
            }
            let can_lut = !slots.is_empty()
                && slots.len() <= 3
                && table.len() <= 1024
                && table.iter().all(|row| {
                    let d0: u128 = row[0].value().as_into();
                    d0 < 256
                        && row[1..].iter().all(|&b| {
                            let bv: u128 = b.value().as_into();
                            bv < 2
                        })
                });
            if can_lut {
                let mut lut = [u16::MAX; 1024];
                for (i, row) in table.iter().enumerate() {
                    let d0: u128 = row[0].value().as_into();
                    let b1: u128 = if slots.len() >= 2 { row[1].value().as_into() } else { 0 };
                    let b2: u128 = if slots.len() >= 3 { row[2].value().as_into() } else { 0 };
                    let key = ((d0 as usize) << 2) | ((b1 as usize) << 1) | (b2 as usize);
                    lut[key] = i as u16;
                }
                match slots.len() {
                    1 => {
                        let s0 = witness[slots[0]].values();
                        for &v0 in &s0[..logical_len] {
                            let d0: u128 = v0.value().as_into();
                            let idx = if d0 < 256 { lut[(d0 as usize) << 2] } else { u16::MAX };
                            if idx == u16::MAX {
                                return Err(error("gkr lookup tuple outside public table"));
                            }
                            counts_u64[idx as usize] += 1;
                        }
                    }
                    2 => {
                        let s0 = witness[slots[0]].values();
                        let s1 = witness[slots[1]].values();
                        for row in 0..logical_len {
                            let d0: u128 = s0[row].value().as_into();
                            let b1: u128 = s1[row].value().as_into();
                            let idx = if d0 < 256 && b1 < 2 {
                                lut[((d0 as usize) << 2) | ((b1 as usize) << 1)]
                            } else {
                                u16::MAX
                            };
                            if idx == u16::MAX {
                                return Err(error("gkr lookup tuple outside public table"));
                            }
                            counts_u64[idx as usize] += 1;
                        }
                    }
                    _ => {
                        let s0 = witness[slots[0]].values();
                        let s1 = witness[slots[1]].values();
                        let s2 = witness[slots[2]].values();
                        for row in 0..logical_len {
                            let d0: u128 = s0[row].value().as_into();
                            let b1: u128 = s1[row].value().as_into();
                            let b2: u128 = s2[row].value().as_into();
                            let idx = if d0 < 256 && b1 < 2 && b2 < 2 {
                                lut[((d0 as usize) << 2) | ((b1 as usize) << 1) | (b2 as usize)]
                            } else {
                                u16::MAX
                            };
                            if idx == u16::MAX {
                                return Err(error("gkr lookup tuple outside public table"));
                            }
                            counts_u64[idx as usize] += 1;
                        }
                    }
                }
                let counts: Vec<F> = counts_u64
                    .into_iter()
                    .map(|c| F::new((c as usize).as_into()))
                    .collect();
                Ok(counts)
            } else {
                let index: HashMap<_, _> = table
                    .iter()
                    .cloned()
                    .enumerate()
                    .map(|(i, t)| (t, i))
                    .collect();
                let mut counts = vec![F::zero(); table.len()];
                let mut tuple = vec![F::zero(); slots.len()];
                for row in 0..logical_len {
                    for (value, &slot) in tuple.iter_mut().zip(slots) {
                        *value = witness[slot].values()[row];
                    }
                    let at = *index
                        .get(tuple.as_slice())
                        .ok_or_else(|| error("gkr lookup tuple outside public table"))?;
                    counts[at] += F::one();
                }
                Ok(counts)
            }
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let multiplicities: Vec<Vec<F>> = raw_multiplicities
        .into_iter()
        .map(|counts| sources[0].parameters.normalize_values(counts))
        .collect();

    let mut child = child_shared::<F, EF>(parent, &multiplicities);
    let challenges = all_challenges(&mut child, requests);
    let size = 1usize << n;

    // 2. Build the projective fraction binary trees bottom-up (layers 1..=n) in parallel
    //    across all `count` requests (ZERO helper polynomial commitments!).
    //    Zero-multiplication L1 LUT for `leaf_q` when digit < 256 and borrows in {0,1}.
    let mut leaf_q: Vec<Vec<EF>> = challenges
        .par_iter()
        .map(|(req_idx, c)| {
            let powers = &c.powers;
            let r = c.r;
            let mut q = vec![EF::zero(); size];
            if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                let p0 = powers[0];
                let slices: Vec<(F, &[F])> = vl
                    .terms
                    .iter()
                    .map(|&(coeff, slot)| (coeff, witness[slot].values()))
                    .collect();
                let mut z_lut = [EF::zero(); 2048];
                let mut cur = r;
                for slot in &mut z_lut {
                    *slot = cur;
                    cur += p0;
                }
                for j in 0..size {
                    let mut acc = vl.constant;
                    for &(coeff, sl) in &slices {
                        if coeff == F::one() {
                            acc += sl[j];
                        } else if coeff == -F::one() {
                            acc -= sl[j];
                        } else {
                            acc += coeff * sl[j];
                        }
                    }
                    let v: u128 = acc.canonicalized().value().as_into();
                    q[j] = if v < 2048 {
                        z_lut[v as usize]
                    } else {
                        r + p0 * acc
                    };
                }
                return q;
            }
            let slots = &requests[*req_idx].source_slots;
            let slices: Vec<&[F]> = slots.iter().map(|&s| witness[s].values()).collect();
            if !slots.is_empty() && slots.len() <= 3 {
                let p0 = powers[0];
                let mut digit_lut = [EF::zero(); 256];
                let mut cur = r;
                for slot in &mut digit_lut {
                    *slot = cur;
                    cur += p0;
                }
                match slots.len() {
                    1 => {
                        let s0 = slices[0];
                        for j in 0..size {
                            let d0: u128 = s0[j].value().as_into();
                            q[j] = if d0 < 256 {
                                digit_lut[d0 as usize]
                            } else {
                                r + p0 * s0[j]
                            };
                        }
                    }
                    2 => {
                        let s0 = slices[0];
                        let s1 = slices[1];
                        let p1 = powers[1];
                        for j in 0..size {
                            let d0: u128 = s0[j].value().as_into();
                            let b1: u128 = s1[j].value().as_into();
                            let mut acc = if d0 < 256 {
                                digit_lut[d0 as usize]
                            } else {
                                r + p0 * s0[j]
                            };
                            if b1 == 1 {
                                acc += p1;
                            } else if b1 != 0 {
                                acc += p1 * s1[j];
                            }
                            q[j] = acc;
                        }
                    }
                    _ => {
                        let s0 = slices[0];
                        let s1 = slices[1];
                        let s2 = slices[2];
                        let p1 = powers[1];
                        let p2 = powers[2];
                        for j in 0..size {
                            let d0: u128 = s0[j].value().as_into();
                            let b1: u128 = s1[j].value().as_into();
                            let b2: u128 = s2[j].value().as_into();
                            let mut acc = if d0 < 256 {
                                digit_lut[d0 as usize]
                            } else {
                                r + p0 * s0[j]
                            };
                            if b1 == 1 {
                                acc += p1;
                            } else if b1 != 0 {
                                acc += p1 * s1[j];
                            }
                            if b2 == 1 {
                                acc += p2;
                            } else if b2 != 0 {
                                acc += p2 * s2[j];
                            }
                            q[j] = acc;
                        }
                    }
                }
            } else {
                for j in 0..size {
                    let mut acc = r;
                    for (sl, &pw) in slices.iter().zip(powers) {
                        acc += pw * sl[j];
                    }
                    q[j] = acc;
                }
            }
            q
        })
        .collect();

    // tree_p[layer][c] and tree_q[layer][c] for layer in 1..=n-1 (layer n uses implicit 0/1 p and leaf_q).
    // Note: total size across layers 1..=n-1 is `sum_{k=1}^{n-1} 2^k < 2^n`.
    let mut tree_p: Vec<Vec<Vec<EF>>> = vec![Vec::new(); n];
    let mut tree_q: Vec<Vec<Vec<EF>>> = vec![Vec::new(); n];

    // Layer n - 1 from leaf layer n (exploiting p_n in {0, 1} for zero p-multiplications).
    if n >= 2 {
        let half = 1usize << (n - 1);
        let (p_prev, q_prev): (Vec<Vec<EF>>, Vec<Vec<EF>>) = challenges
            .par_iter()
            .enumerate()
            .map(|(ci, (req_idx, _))| {
                let logical_len = requests[*req_idx].config.logical_len();
                let qn = &leaf_q[ci];
                let mut p_out = vec![EF::zero(); half];
                let mut q_out = vec![EF::zero(); half];
                for x in 0..half {
                    let q0 = qn[2 * x];
                    let q1 = qn[2 * x + 1];
                    q_out[x] = q0 * q1;
                    let idx0 = 2 * x;
                    let idx1 = idx0 + 1;
                    if idx1 < logical_len {
                        p_out[x] = q1 + q0;
                    } else if idx0 < logical_len {
                        p_out[x] = q1;
                    }
                }
                (p_out, q_out)
            })
            .unzip();
        tree_p[n - 1] = p_prev;
        tree_q[n - 1] = q_prev;

        for layer in (1..n - 1).rev() {
            let cur_len = 1usize << layer;
            let (p_cur, q_cur): (Vec<Vec<EF>>, Vec<Vec<EF>>) = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let pc = &tree_p[layer + 1][ci];
                    let qc = &tree_q[layer + 1][ci];
                    let mut p_out = vec![EF::zero(); cur_len];
                    let mut q_out = vec![EF::zero(); cur_len];
                    for x in 0..cur_len {
                        let p0 = pc[2 * x];
                        let p1 = pc[2 * x + 1];
                        let q0 = qc[2 * x];
                        let q1 = qc[2 * x + 1];
                        p_out[x] = p0 * q1 + p1 * q0;
                        q_out[x] = q0 * q1;
                    }
                    (p_out, q_out)
                })
                .unzip();
            tree_p[layer] = p_cur;
            tree_q[layer] = q_cur;
        }
    }
    statistics.preparation += timer.elapsed();

    let timer = std::time::Instant::now();
    // 3. Layer 0 -> 1 top check (`refs/2023-1284.pdf`, Section 3.2).
    let top_evals: Vec<[EF; 4]> = if n == 1 {
        challenges
            .iter()
            .enumerate()
            .map(|(ci, (req_idx, _))| {
                let logical_len = requests[*req_idx].config.logical_len();
                let p0 = if 0 < logical_len { EF::one() } else { EF::zero() };
                let p1 = if 1 < logical_len { EF::one() } else { EF::zero() };
                [p0, p1, leaf_q[ci][0], leaf_q[ci][1]]
            })
            .collect()
    } else {
        (0..count)
            .map(|ci| [tree_p[1][ci][0], tree_p[1][ci][1], tree_q[1][ci][0], tree_q[1][ci][1]])
            .collect()
    };

    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let [p0, p1, q0, q1] = top_evals[ci];
        let denom = q0 * q1;
        let numer = p0 * q1 + p1 * q0;
        let expected_sum = table_sum::<F, EF>(c, &multiplicities[*req_idx]);
        if denom == EF::zero() || numer != expected_sum * denom {
            return Err(error("gkr top projective fraction sum mismatch"));
        }
    }
    child.append_message(b"LogUp-GKR top evals v1", &top_evals);
    let mu0: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
    let one_minus_mu0 = EF::one() - mu0;
    let mut cur_r: Vec<EF> = vec![mu0];
    let mut cur_p_claims: Vec<EF> = top_evals
        .iter()
        .map(|&[p0, p1, _, _]| one_minus_mu0 * p0 + mu0 * p1)
        .collect();
    let mut cur_q_claims: Vec<EF> = top_evals
        .iter()
        .map(|&[_, _, q0, q1]| one_minus_mu0 * q0 + mu0 * q1)
        .collect();

    let mut layers = Vec::with_capacity(n.saturating_sub(1));
    let mut all_rhos: Vec<Vec<EF>> = Vec::with_capacity(n.saturating_sub(1));
    let zk_rho: Option<EF> = if let Some((_, mask_sums, mask_root)) = zk_cfg {
        child.append_message(b"LogUp-GKR HyperPlonk ZK mask root v1", &(mask_root, mask_sums));
        Some(child.get_challenge(b"LogUp-GKR HyperPlonk ZK mask rho"))
    } else {
        None
    };

    // 4. Layers k = 1 .. n - 1: batched `eq`-tensor factored degree-3 sumchecks
    //    with zero-copy round-0 reading and small-value {0,1} leaf specialization
    //    (`refs/2026-587.pdf`, Sections 4-5).
    let req_logical_lens: Vec<usize> = challenges
        .iter()
        .map(|(req_idx, _)| requests[*req_idx].config.logical_len())
        .collect();
    let uniform_logical_len: Option<usize> = req_logical_lens
        .first()
        .copied()
        .filter(|&first| req_logical_lens.iter().all(|&l| l == first));

    for layer in 1..n {
        let batch_alpha: EF = child.get_challenge(b"LogUp-GKR layer batch alpha");
        let mut alpha_p = Vec::with_capacity(count);
        let mut alpha_q = Vec::with_capacity(count);
        let mut cur_a = EF::one();
        let mut claim = EF::zero();
        for ci in 0..count {
            alpha_p.push(cur_a);
            claim += cur_a * cur_p_claims[ci];
            cur_a *= batch_alpha;
            alpha_q.push(cur_a);
            claim += cur_a * cur_q_claims[ci];
            cur_a *= batch_alpha;
        }

        let eq_tables = build_suffix_eq_tables(&cur_r);
        let mut eq_prefix = EF::one();
        let mut sumcheck = Vec::with_capacity(layer);
        let mut rhos = Vec::with_capacity(layer);

        // Optional inline HyperPlonk Appendix A.3 mask state for this layer.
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

        // Round 0: Gruen s(1) elimination (`refs/2026-587.pdf`, Sec. 4.1) + leading-coeff a2,
        // streaming sequentially per request `ci` with `alpha_p[ci]`/`alpha_q[ci]` factored
        // OUTSIDE the inner `b` loop (eliminates TLB thrashing and 2*count*half0 EF muls!).
        let half0 = 1usize << (layer - 1);
        let tail_eq0 = &eq_tables[layer - 1];
        let r_j0 = cur_r[0];
        let l0_0 = eq_prefix * (EF::one() - r_j0);
        let l1_at_1_0 = eq_prefix * r_j0;
        let need_g1_0 = l1_at_1_0.is_zero();
        let (g0_0, g1_fallback_0, a2_0) = if layer + 1 == n {
            let chunk_b = 4096usize;
            let num_chunks = half0.div_ceil(chunk_b);
            let eval_ci_chunk = |ci: usize, start: usize, end: usize| -> (EF, EF, EF) {
                let qn = &leaf_q[ci];
                let llen = req_logical_lens[ci];
                let ap = alpha_p[ci];
                let aq = alpha_q[ci];
                let mut sp0 = EF::zero();
                let mut sq0 = EF::zero();
                let mut sp1 = EF::zero();
                let mut sq1 = EF::zero();
                let mut spinf = EF::zero();
                let mut sqinf = EF::zero();
                let full_end = llen / 4;
                let bulk_end = end.min(full_end);
                if !need_g1_0 && start < bulk_end {
                    let (b_sp0, b_sq0, b_sqinf) = EF::logup_gkr_leaf_round0_chunk(
                        &tail_eq0[start..bulk_end],
                        &qn[4 * start..4 * bulk_end],
                    );
                    sp0 += b_sp0;
                    sq0 += b_sq0;
                    sqinf += b_sqinf;
                }
                let rem_start = if !need_g1_0 && start < bulk_end { bulk_end } else { start };
                for b in rem_start..end {
                    let w = tail_eq0[b];
                    let base = 4 * b;
                    let q0_0 = qn[base];
                    let q1_0 = qn[base + 1];
                    let q0_1 = qn[base + 2];
                    let q1_1 = qn[base + 3];
                    let dq0 = q0_1 - q0_0;
                    let dq1 = q1_1 - q1_0;
                    if base + 3 < llen {
                        sp0 += w * (q1_0 + q0_0);
                        sq0 += w * (q0_0 * q1_0);
                        sqinf += w * (dq0 * dq1);
                        if need_g1_0 {
                            sp1 += w * (q1_1 + q0_1);
                            sq1 += w * (q0_1 * q1_1);
                        }
                    } else if base >= llen {
                        sq0 += w * (q0_0 * q1_0);
                        sqinf += w * (dq0 * dq1);
                        if need_g1_0 {
                            sq1 += w * (q0_1 * q1_1);
                        }
                    } else {
                        let p0_0 = if base < llen { EF::one() } else { EF::zero() };
                        let p1_0 = if base + 1 < llen { EF::one() } else { EF::zero() };
                        let p0_1 = if base + 2 < llen { EF::one() } else { EF::zero() };
                        let p1_1 = if base + 3 < llen { EF::one() } else { EF::zero() };
                        let dp0 = p0_1 - p0_0;
                        let dp1 = p1_1 - p1_0;
                        sp0 += w * (p0_0 * q1_0 + p1_0 * q0_0);
                        sq0 += w * (q0_0 * q1_0);
                        spinf += w * (dp0 * dq1 + dp1 * dq0);
                        sqinf += w * (dq0 * dq1);
                        if need_g1_0 {
                            sp1 += w * (p0_1 * q1_1 + p1_1 * q0_1);
                            sq1 += w * (q0_1 * q1_1);
                        }
                    }
                }
                (
                    ap * sp0 + aq * sq0,
                    if need_g1_0 { ap * sp1 + aq * sq1 } else { EF::zero() },
                    ap * spinf + aq * sqinf,
                )
            };
            if count * half0 >= 2048 {
                (0..count * num_chunks)
                    .into_par_iter()
                    .map(|task| {
                        let ci = task / num_chunks;
                        let ch = task % num_chunks;
                        let start = ch * chunk_b;
                        let end = (start + chunk_b).min(half0);
                        eval_ci_chunk(ci, start, end)
                    })
                    .reduce(
                        || (EF::zero(), EF::zero(), EF::zero()),
                        |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                    )
            } else {
                (0..count).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ci| {
                    let v = eval_ci_chunk(ci, 0, half0);
                    (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
                })
            }
        } else {
            let p_next = &tree_p[layer + 1];
            let q_next = &tree_q[layer + 1];
            let chunk_b = 4096usize;
            let num_chunks = half0.div_ceil(chunk_b);
            let eval_ci_chunk = |ci: usize, start: usize, end: usize| -> (EF, EF, EF) {
                let pc = &p_next[ci];
                let qc = &q_next[ci];
                let ap = alpha_p[ci];
                if !need_g1_0 {
                    let (s0, sinf) = EF::logup_gkr_internal_round0_chunk(
                        &tail_eq0[start..end],
                        &pc[4 * start..4 * end],
                        &qc[4 * start..4 * end],
                        batch_alpha,
                    );
                    return (ap * s0, EF::zero(), ap * sinf);
                }
                let mut s0 = EF::zero();
                let mut s1 = EF::zero();
                let mut sinf = EF::zero();
                for b in start..end {
                    let w = tail_eq0[b];
                    let base = 4 * b;
                    let p0_0 = pc[base];
                    let p1_0 = pc[base + 1];
                    let p0_1 = pc[base + 2];
                    let p1_1 = pc[base + 3];
                    let q0_0 = qc[base];
                    let q1_0 = qc[base + 1];
                    let q0_1 = qc[base + 2];
                    let q1_1 = qc[base + 3];
                    let dp0 = p0_1 - p0_0;
                    let dp1 = p1_1 - p1_0;
                    let dq0 = q0_1 - q0_0;
                    let dq1 = q1_1 - q1_0;
                    // Factor `batch_alpha = aq / ap`: cuts 10 -> 8 EF multiplications per `b`.
                    let t0 = p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0);
                    let tinf = dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1);
                    s0 += w * t0;
                    sinf += w * tinf;
                    if need_g1_0 {
                        let t1 = p0_1 * q1_1 + q0_1 * (p1_1 + batch_alpha * q1_1);
                        s1 += w * t1;
                    }
                }
                (
                    ap * s0,
                    if need_g1_0 { ap * s1 } else { EF::zero() },
                    ap * sinf,
                )
            };
            if count * half0 >= 2048 {
                (0..count * num_chunks)
                    .into_par_iter()
                    .map(|task| {
                        let ci = task / num_chunks;
                        let ch = task % num_chunks;
                        let start = ch * chunk_b;
                        let end = (start + chunk_b).min(half0);
                        eval_ci_chunk(ci, start, end)
                    })
                    .reduce(
                        || (EF::zero(), EF::zero(), EF::zero()),
                        |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                    )
            } else {
                (0..count).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ci| {
                    let v = eval_ci_chunk(ci, 0, half0);
                    (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
                })
            }
        };

        // Emit round 0 degree-3 polynomial (g1 recovered in O(1) via Gruen's identity!).
        let poly0 = {
            let a0 = g0_0;
            let a2 = a2_0;
            let g1_0 = if need_g1_0 {
                g1_fallback_0
            } else {
                (claim - l0_0 * a0) * l1_at_1_0.inv()
            };
            let a1 = g1_0 - a0 - a2;
            let l1 = l1_at_1_0 - l0_0;
            CubicPoly {
                c0: l0_0 * a0,
                c1: l0_0 * a1 + l1 * a0,
                c2: l0_0 * a2 + l1 * a1,
                c3: l1 * a2,
            }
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
        child.append_message(b"LogUp-GKR sumcheck poly v1", &(layer as u64, 0u64, &emitted0));
        let rho0: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
        claim = poly0.eval(rho0);
        masked_claim = emitted0.eval(rho0);
        if let Some((masks, _, _)) = zk_cfg {
            let [ma, mb, md] = masks[layer - 1].terms[0];
            mask_prefix += rho0 * (ma + rho0 * (mb + rho0 * md));
        }
        eq_prefix *= eq_scalar(cur_r[0], rho0);
        sumcheck.push(emitted0);
        rhos.push(rho0);

        // Fold round 0 directly into `half0`-sized working buffers.
        // On leaf layer with uniform `logical_len`, allocate only ONE shared `(p0, p1)` pair!
        let shared_leaf_p = layer + 1 == n && uniform_logical_len.is_some();
        let mut p0_vecs: Vec<Vec<EF>>;
        let mut p1_vecs: Vec<Vec<EF>>;
        let mut q0_vecs: Vec<Vec<EF>>;
        let mut q1_vecs: Vec<Vec<EF>>;

        if layer + 1 == n {
            let q_built: Vec<(Vec<EF>, Vec<EF>)> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let qn = &leaf_q[ci];
                    let mut q0 = Vec::with_capacity(half0);
                    let mut q1 = Vec::with_capacity(half0);
                    for b in 0..half0 {
                        let base = 4 * b;
                        let a0 = qn[base];
                        let a1 = qn[base + 1];
                        q0.push(a0 + rho0 * (qn[base + 2] - a0));
                        q1.push(a1 + rho0 * (qn[base + 3] - a1));
                    }
                    (q0, q1)
                })
                .collect();
            q0_vecs = Vec::with_capacity(count);
            q1_vecs = Vec::with_capacity(count);
            for (q0, q1) in q_built {
                q0_vecs.push(q0);
                q1_vecs.push(q1);
            }
            if let Some(llen) = uniform_logical_len {
                let mut p0 = Vec::with_capacity(half0);
                let mut p1 = Vec::with_capacity(half0);
                for b in 0..half0 {
                    let base = 4 * b;
                    if base + 3 < llen {
                        p0.push(EF::one());
                        p1.push(EF::one());
                    } else if base >= llen {
                        p0.push(EF::zero());
                        p1.push(EF::zero());
                    } else {
                        let v00 = if base < llen { EF::one() } else { EF::zero() };
                        let v10 = if base + 1 < llen { EF::one() } else { EF::zero() };
                        let v01 = if base + 2 < llen { EF::one() } else { EF::zero() };
                        let v11 = if base + 3 < llen { EF::one() } else { EF::zero() };
                        p0.push(v00 + rho0 * (v01 - v00));
                        p1.push(v10 + rho0 * (v11 - v10));
                    }
                }
                p0_vecs = vec![p0];
                p1_vecs = vec![p1];
            } else {
                let p_built: Vec<(Vec<EF>, Vec<EF>)> = (0..count)
                    .into_par_iter()
                    .map(|ci| {
                        let llen = req_logical_lens[ci];
                        let mut p0 = Vec::with_capacity(half0);
                        let mut p1 = Vec::with_capacity(half0);
                        for b in 0..half0 {
                            let base = 4 * b;
                            let v00 = if base < llen { EF::one() } else { EF::zero() };
                            let v10 = if base + 1 < llen { EF::one() } else { EF::zero() };
                            let v01 = if base + 2 < llen { EF::one() } else { EF::zero() };
                            let v11 = if base + 3 < llen { EF::one() } else { EF::zero() };
                            p0.push(v00 + rho0 * (v01 - v00));
                            p1.push(v10 + rho0 * (v11 - v10));
                        }
                        (p0, p1)
                    })
                    .collect();
                p0_vecs = Vec::with_capacity(count);
                p1_vecs = Vec::with_capacity(count);
                for (p0, p1) in p_built {
                    p0_vecs.push(p0);
                    p1_vecs.push(p1);
                }
            }
        } else {
            let p_next = &tree_p[layer + 1];
            let q_next = &tree_q[layer + 1];
            let built: Vec<_> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let pc = &p_next[ci];
                    let qc = &q_next[ci];
                    let mut p0 = Vec::with_capacity(half0);
                    let mut p1 = Vec::with_capacity(half0);
                    let mut q0 = Vec::with_capacity(half0);
                    let mut q1 = Vec::with_capacity(half0);
                    for b in 0..half0 {
                        let base = 4 * b;
                        let a0 = pc[base];
                        let a1 = pc[base + 1];
                        let b0 = qc[base];
                        let b1 = qc[base + 1];
                        p0.push(a0 + rho0 * (pc[base + 2] - a0));
                        p1.push(a1 + rho0 * (pc[base + 3] - a1));
                        q0.push(b0 + rho0 * (qc[base + 2] - b0));
                        q1.push(b1 + rho0 * (qc[base + 3] - b1));
                    }
                    (p0, p1, q0, q1)
                })
                .collect();
            p0_vecs = Vec::with_capacity(count);
            p1_vecs = Vec::with_capacity(count);
            q0_vecs = Vec::with_capacity(count);
            q1_vecs = Vec::with_capacity(count);
            for (p0, p1, q0, q1) in built {
                p0_vecs.push(p0);
                p1_vecs.push(p1);
                q0_vecs.push(q0);
                q1_vecs.push(q1);
            }
        }
        // Eagerly release completed layer buffers (~1.5 GiB peak RSS reduction).
        if layer + 1 == n {
            leaf_q.clear();
            leaf_q.shrink_to_fit();
        } else {
            tree_p[layer + 1] = Vec::new();
            tree_q[layer + 1] = Vec::new();
        }

        // Convert working buffers into projective `{0, ∞}` pairs `(v_0, v_1 - v_0)`
        // (`refs/2026-762.pdf`) once before rounds `1..layer`, eliminating inner-loop
        // subtractions during both round evaluation and binding!
        if layer > 1 {
            if half0 >= 2048 {
                rayon::join(
                    || {
                        rayon::join(
                            || p0_vecs.par_iter_mut().for_each(|v| to_projective_pairs(v)),
                            || p1_vecs.par_iter_mut().for_each(|v| to_projective_pairs(v)),
                        )
                    },
                    || {
                        rayon::join(
                            || q0_vecs.par_iter_mut().for_each(|v| to_projective_pairs(v)),
                            || q1_vecs.par_iter_mut().for_each(|v| to_projective_pairs(v)),
                        )
                    },
                );
            } else {
                for v in &mut p0_vecs {
                    to_projective_pairs(v);
                }
                for v in &mut p1_vecs {
                    to_projective_pairs(v);
                }
                for ci in 0..count {
                    to_projective_pairs(&mut q0_vecs[ci]);
                    to_projective_pairs(&mut q1_vecs[ci]);
                }
            }
        }

        // Rounds 1 .. layer - 1 on projective `{0, ∞}` working buffers (Gruen s(1) elimination,
        // `2026/762` zero-subtraction binding, branchless `shared_leaf_p` range split,
        // and `batch_alpha` factoring cutting 10 -> 8 EF muls/iter).
        for round in 1..layer {
            let half = 1usize << (layer - 1 - round);
            let tail_eq = &eq_tables[layer - 1 - round];
            let r_j = cur_r[round];
            let l0 = eq_prefix * (EF::one() - r_j);
            let l1_at_1 = eq_prefix * r_j;
            let need_g1 = l1_at_1.is_zero();
            let chunk_b = 4096usize;
            let num_chunks = half.div_ceil(chunk_b);
            let shared_bounds = if shared_leaf_p {
                let llen = uniform_logical_len.unwrap();
                let shift = round + 2;
                let stride = 1usize << shift;
                Some((llen / stride, llen.div_ceil(stride)))
            } else {
                None
            };
            let eval_ci_chunk = |ci: usize, start: usize, end: usize| -> (EF, EF, EF) {
                let ap = alpha_p[ci];
                let aq = alpha_q[ci];
                let q0v = &q0_vecs[ci];
                let q1v = &q1_vecs[ci];
                if let Some((full_end, zero_start)) = shared_bounds {
                    let p0v = &p0_vecs[0];
                    let p1v = &p1_vecs[0];
                    let mut sp0 = EF::zero();
                    let mut sq0 = EF::zero();
                    let mut sp1 = EF::zero();
                    let mut sq1 = EF::zero();
                    let mut spinf = EF::zero();
                    let mut sqinf = EF::zero();
                    let mid1 = end.min(full_end);
                    if start < mid1 {
                        if !need_g1 {
                            let (b_sp0, b_sq0, b_sqinf) = EF::logup_gkr_leaf_projective_chunk(
                                &tail_eq[start..mid1],
                                &q0v[2 * start..2 * mid1],
                                &q1v[2 * start..2 * mid1],
                            );
                            sp0 += b_sp0;
                            sq0 += b_sq0;
                            sqinf += b_sqinf;
                        } else {
                            for b in start..mid1 {
                                let w = tail_eq[b];
                                let q0_0 = q0v[2 * b];
                                let dq0 = q0v[2 * b + 1];
                                let q1_0 = q1v[2 * b];
                                let dq1 = q1v[2 * b + 1];
                                sp0 += w * (q1_0 + q0_0);
                                sq0 += w * (q0_0 * q1_0);
                                sqinf += w * (dq0 * dq1);
                                let q0_1 = q0_0 + dq0;
                                let q1_1 = q1_0 + dq1;
                                sp1 += w * (q1_1 + q0_1);
                                sq1 += w * (q0_1 * q1_1);
                            }
                        }
                    }
                    let bnd_start = start.max(full_end);
                    let bnd_end = end.min(zero_start);
                    for b in bnd_start..bnd_end {
                        let w = tail_eq[b];
                        let p0_0 = p0v[2 * b];
                        let dp0 = p0v[2 * b + 1];
                        let p1_0 = p1v[2 * b];
                        let dp1 = p1v[2 * b + 1];
                        let q0_0 = q0v[2 * b];
                        let dq0 = q0v[2 * b + 1];
                        let q1_0 = q1v[2 * b];
                        let dq1 = q1v[2 * b + 1];
                        sp0 += w * (p0_0 * q1_0 + p1_0 * q0_0);
                        sq0 += w * (q0_0 * q1_0);
                        spinf += w * (dp0 * dq1 + dp1 * dq0);
                        sqinf += w * (dq0 * dq1);
                        if need_g1 {
                            let p0_1 = p0_0 + dp0;
                            let p1_1 = p1_0 + dp1;
                            let q0_1 = q0_0 + dq0;
                            let q1_1 = q1_0 + dq1;
                            sp1 += w * (p0_1 * q1_1 + p1_1 * q0_1);
                            sq1 += w * (q0_1 * q1_1);
                        }
                    }
                    let z_start = start.max(zero_start);
                    if z_start < end {
                        for b in z_start..end {
                            let w = tail_eq[b];
                            let q0_0 = q0v[2 * b];
                            let dq0 = q0v[2 * b + 1];
                            let q1_0 = q1v[2 * b];
                            let dq1 = q1v[2 * b + 1];
                            sq0 += w * (q0_0 * q1_0);
                            sqinf += w * (dq0 * dq1);
                            if need_g1 {
                                let q0_1 = q0_0 + dq0;
                                let q1_1 = q1_0 + dq1;
                                sq1 += w * (q0_1 * q1_1);
                            }
                        }
                    }
                    (
                        ap * sp0 + aq * sq0,
                        if need_g1 { ap * sp1 + aq * sq1 } else { EF::zero() },
                        ap * spinf + aq * sqinf,
                    )
                } else {
                    let p0v = &p0_vecs[ci];
                    let p1v = &p1_vecs[ci];
                    if !need_g1 {
                        let (s0, sinf) = EF::logup_gkr_projective_chunk(
                            &tail_eq[start..end],
                            &p0v[2 * start..2 * end],
                            &p1v[2 * start..2 * end],
                            &q0v[2 * start..2 * end],
                            &q1v[2 * start..2 * end],
                            batch_alpha,
                        );
                        return (ap * s0, EF::zero(), ap * sinf);
                    }
                    let mut s0 = EF::zero();
                    let mut s1 = EF::zero();
                    let mut sinf = EF::zero();
                    for b in start..end {
                        let w = tail_eq[b];
                        let p0_0 = p0v[2 * b];
                        let dp0 = p0v[2 * b + 1];
                        let p1_0 = p1v[2 * b];
                        let dp1 = p1v[2 * b + 1];
                        let q0_0 = q0v[2 * b];
                        let dq0 = q0v[2 * b + 1];
                        let q1_0 = q1v[2 * b];
                        let dq1 = q1v[2 * b + 1];
                        let t0 = p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0);
                        let tinf = dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1);
                        s0 += w * t0;
                        sinf += w * tinf;
                        if need_g1 {
                            let p0_1 = p0_0 + dp0;
                            let p1_1 = p1_0 + dp1;
                            let q0_1 = q0_0 + dq0;
                            let q1_1 = q1_0 + dq1;
                            let t1 = p0_1 * q1_1 + q0_1 * (p1_1 + batch_alpha * q1_1);
                            s1 += w * t1;
                        }
                    }
                    (
                        ap * s0,
                        if need_g1 { ap * s1 } else { EF::zero() },
                        ap * sinf,
                    )
                }
            };
            let (g0, g1_fallback, a2) = if count * half >= 2048 {
                (0..count * num_chunks)
                    .into_par_iter()
                    .map(|task| {
                        let ci = task / num_chunks;
                        let ch = task % num_chunks;
                        let start = ch * chunk_b;
                        let end = (start + chunk_b).min(half);
                        eval_ci_chunk(ci, start, end)
                    })
                    .reduce(
                        || (EF::zero(), EF::zero(), EF::zero()),
                        |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                    )
            } else {
                (0..count).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ci| {
                    let v = eval_ci_chunk(ci, 0, half);
                    (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
                })
            };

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
                b"LogUp-GKR sumcheck poly v1",
                &(layer as u64, round as u64, &emitted),
            );
            let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
            claim = poly.eval(rho);
            masked_claim = emitted.eval(rho);
            if let Some((masks, _, _)) = zk_cfg {
                let [ma, mb, md] = masks[layer - 1].terms[round];
                mask_prefix += rho * (ma + rho * (mb + rho * md));
            }
            eq_prefix *= eq_scalar(r_j, rho);
            sumcheck.push(emitted);
            rhos.push(rho);

            if half >= 1024 {
                rayon::join(
                    || {
                        rayon::join(
                            || {
                                p0_vecs
                                    .par_iter_mut()
                                    .for_each(|v| fold_in_place_projective(v, rho, half))
                            },
                            || {
                                p1_vecs
                                    .par_iter_mut()
                                    .for_each(|v| fold_in_place_projective(v, rho, half))
                            },
                        )
                    },
                    || {
                        rayon::join(
                            || {
                                q0_vecs
                                    .par_iter_mut()
                                    .for_each(|v| fold_in_place_projective(v, rho, half))
                            },
                            || {
                                q1_vecs
                                    .par_iter_mut()
                                    .for_each(|v| fold_in_place_projective(v, rho, half))
                            },
                        )
                    },
                );
            } else {
                for v in &mut p0_vecs {
                    fold_in_place_projective(v, rho, half);
                }
                for v in &mut p1_vecs {
                    fold_in_place_projective(v, rho, half);
                }
                for ci in 0..count {
                    fold_in_place_projective(&mut q0_vecs[ci], rho, half);
                    fold_in_place_projective(&mut q1_vecs[ci], rho, half);
                }
            }
        }

        let child_evals: Vec<[EF; 4]> = (0..count)
            .map(|ci| {
                let pi = if shared_leaf_p { 0 } else { ci };
                [p0_vecs[pi][0], p1_vecs[pi][0], q0_vecs[ci][0], q1_vecs[ci][0]]
            })
            .collect();
        child.append_message(b"LogUp-GKR child evals v1", &(layer as u64, &child_evals));
        let mu: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
        let one_minus_mu = EF::one() - mu;

        let mut next_r = Vec::with_capacity(layer + 1);
        next_r.push(mu);
        next_r.extend_from_slice(&rhos);
        cur_r = next_r;
        cur_p_claims = child_evals
            .iter()
            .map(|&[p0, p1, _, _]| one_minus_mu * p0 + mu * p1)
            .collect();
        cur_q_claims = child_evals
            .iter()
            .map(|&[_, _, q0, q1]| one_minus_mu * q0 + mu * q1)
            .collect();

        layers.push(LayerProof {
            sumcheck,
            child_evals,
        });
        all_rhos.push(rhos);
    }
    drop(tree_p);
    drop(tree_q);
    drop(leaf_q);
    statistics.sumcheck += timer.elapsed();

    // 5. Terminal source evaluation at single shared point `cur_r` (length `n`).
    let timer = std::time::Instant::now();
    let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
        .map_err(convert)?;
    let raw_source_values: Vec<Vec<F>> = (0..sources.len())
        .into_par_iter()
        .map(|i| {
            if used[i] {
                witness[i].evaluate(&pulled.query).map_err(convert)
            } else {
                Ok(vec![F::zero(); k])
            }
        })
        .collect::<Result<_, _>>()?;
    let source_values: Vec<Vec<F>> = raw_source_values
        .into_iter()
        .zip(sources)
        .enumerate()
        .map(|(i, (v, s))| {
            if used[i] {
                s.parameters.normalize_values(v)
            } else {
                v
            }
        })
        .collect();

    // Self-check leaf layer claims `(p_n(r_n), q_n(r_n))` against `source_values`.
    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let expected_p = prefix(&cur_r, requests[*req_idx].config.logical_len());
        if cur_p_claims[ci] != expected_p {
            return Err(error("gkr terminal mask claim mismatch"));
        }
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
        if cur_q_claims[ci] != c.r + g_val {
            return Err(error("gkr terminal denominator claim mismatch"));
        }
    }

    child.append_message(b"LogUp-GKR terminal sources v1", &source_values);
    finish_child(parent, &mut child);
    statistics.terminal_evaluation += timer.elapsed();

    // 6. Prepare deduplicated source claims for immediate or deferred multi-root opening.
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
        (reps, vec![norm_query], values_per_root),
    ))
}

/// Convert adjacent pairs `(v[2i], v[2i+1])` into projective `{0, ∞}` pairs
/// `(v[2i], v[2i+1] - v[2i])` (`refs/2026-762.pdf`).
#[inline]
fn to_projective_pairs<EF: Field>(v: &mut [EF]) {
    for pair in v.chunks_exact_mut(2) {
        pair[1] -= pair[0];
    }
}

/// Bind a projective `{0, ∞}` buffer by `r` without subtracting inside the binding formula
/// (`v_0 + r * v_∞`, `refs/2026-762.pdf`), keeping pairs in `{0, ∞}` form when `half >= 2`.
#[inline]
fn fold_in_place_projective<EF: Field>(v: &mut Vec<EF>, r: EF, half: usize) {
    if half == 1 {
        let d = v[1];
        v[0] += r * d;
        v.truncate(1);
        return;
    }
    let pairs = half / 2;
    for j in 0..pairs {
        let base = 4 * j;
        let a = v[base] + r * v[base + 1];
        let b = v[base + 2] + r * v[base + 3];
        v[2 * j] = a;
        v[2 * j + 1] = b - a;
    }
    v.truncate(half);
}

/// Verify a batched LogUp-GKR proof (`refs/2023-1284.pdf`, Section 3.2).
pub fn verify<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    proof: &Proof<F, EF, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let _ = verify_inner::<F, EF, H, P>(parent, helper, sources, requests, &[], proof, None)?;
    Ok(())
}

/// Verify a batched LogUp-GKR proof with optional virtual affine columns.
pub fn verify_with_virtual<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    proof: &Proof<F, EF, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let _ = verify_inner::<F, EF, H, P>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        proof,
        None,
    )?;
    Ok(())
}

/// Verify a TRUE HyperPlonk-masked Zero-Knowledge LogUp-GKR proof.
pub fn verify_zk_masked<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    blowup: usize,
    initial_queries: usize,
    proof: &ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verify_zk_masked_with_virtual::<F, EF, H, P>(
        parent,
        helper,
        sources,
        requests,
        &[],
        blowup,
        initial_queries,
        proof,
    )
}

/// Verify a TRUE HyperPlonk-masked Zero-Knowledge LogUp-GKR proof with explicit `pow_bits`.
#[allow(clippy::too_many_arguments)]
pub fn verify_zk_masked_with_pow<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    proof: &ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verify_zk_masked_with_virtual_pow::<F, EF, H, P>(
        parent,
        helper,
        sources,
        requests,
        &[],
        blowup,
        initial_queries,
        pow_bits,
        proof,
    )
}

/// Verify a TRUE HyperPlonk-masked Zero-Knowledge LogUp-GKR proof with virtual affine columns.
pub fn verify_zk_masked_with_virtual<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    blowup: usize,
    initial_queries: usize,
    proof: &ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verify_zk_masked_with_virtual_pow::<F, EF, H, P>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        blowup,
        initial_queries,
        0,
        proof,
    )
}

/// Verify a TRUE HyperPlonk-masked Zero-Knowledge LogUp-GKR proof with virtual affine columns,
/// explicit `pow_bits`, and a framed child transcript linked to `parent`.
#[allow(clippy::too_many_arguments)]
pub fn verify_zk_masked_with_virtual_pow<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    proof: &ZkMaskedProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let all_rhos = verify_inner::<F, EF, H, P>(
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
                b"LogUp-GKR HyperPlonk ZK mask open v2",
                b"HyperPlonk ZK LogUp-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(
            b"LogUp-GKR HyperPlonk ZK mask root v2",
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
            .map_err(|e| error(e))
    } else {
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"LogUp-GKR HyperPlonk ZK mask seed v2", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(
            b"LogUp-GKR HyperPlonk ZK mask open v2",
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
        .map_err(|e| error(&e))
    }
}

/// Verify algebraic LogUp-GKR with optional virtual affine columns WITHOUT executing the
/// Role-0 PCS opening yet (returning `DeferredClaims<F>` for cross-stage batching).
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
    let (_, claims) = verify_inner_algebra::<F, EF, H, P, ()>(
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

/// Verify algebraic HyperPlonk-masked LogUp-GKR + its ZK mask proof WITHOUT executing the
/// Role-0 PCS opening yet (returning `DeferredClaims<F>` for cross-stage batching).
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
    let (all_rhos, claims) = verify_inner_algebra::<F, EF, H, P, ()>(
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
                b"LogUp-GKR HyperPlonk ZK mask open v2",
                b"HyperPlonk ZK LogUp-GKR",
            )
            .map_err(|e| error(e))?;
        zk_t.append_message(
            b"LogUp-GKR HyperPlonk ZK mask root v2",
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
        parent.get_challenge_bytes(b"LogUp-GKR HyperPlonk ZK mask seed v2", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(
            b"LogUp-GKR HyperPlonk ZK mask open v2",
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

fn verify_inner<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    proof: &Proof<F, EF, P::MultiRootProof>,
    zk_cfg: Option<(H::Output, &[EF], &[EF])>,
) -> Result<Vec<Vec<EF>>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (all_rhos, (reps, queries, values_per_root)) = verify_inner_algebra::<F, EF, H, P, _>(
        parent,
        helper,
        sources,
        requests,
        virtual_linear,
        proof,
        zk_cfg,
    )?;
    let pp0 = sources[reps[0]].parameters;
    let roots: Vec<_> = reps.iter().map(|&idx| sources[idx].commitment).collect();
    pp0.verify_multi_root(parent, &roots, &queries, &values_per_root, &proof.source_opening)
        .map_err(convert)?;
    Ok(all_rhos)
}

fn verify_inner_algebra<F, EF, H, P, M>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    proof: &Proof<F, EF, M>,
    zk_cfg: Option<(H::Output, &[EF], &[EF])>,
) -> Result<(Vec<Vec<EF>>, DeferredClaims<F>), Error>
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
            .ok_or_else(|| error("empty gkr registry"))?
            .parameters,
    )?;
    let requests = &requests[..];
    if !virtual_linear.is_empty() {
        if virtual_linear.len() != requests.len() {
            return Err(error("gkr virtual linear request count mismatch"));
        }
        for (req, vl_opt) in requests.iter().zip(virtual_linear) {
            if let Some(vl) = vl_opt {
                if req.config.num_columns() != 1
                    || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                {
                    return Err(error("gkr virtual linear column shape"));
                }
            }
        }
        parent.append_message(b"canonical gkr virtual linear v1", &virtual_linear);
    }
    let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, sources, requests)?;
    let used = used_slots(sources.len(), requests, virtual_linear);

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
        return Err(error("gkr lookup proof shape mismatch"));
    }
    for (m, r) in proof.multiplicities.iter().zip(requests) {
        sources[0].parameters.validate_values(m).map_err(convert)?;
        let total = m.iter().copied().fold(F::zero(), |a, b| a + b);
        let mut expected = F::zero();
        let mut bit = F::one();
        let mut rem = r.config.logical_len();
        while rem > 0 {
            if rem & 1 == 1 {
                expected += bit;
            }
            bit += bit;
            rem >>= 1;
        }
        if total != expected {
            return Err(error("gkr multiplicity sum mismatch"));
        }
    }

    let mut child = child_shared::<F, EF>(parent, &proof.multiplicities);
    let challenges = all_challenges(&mut child, requests);

    // 1. Check layer-0 projective fraction sum.
    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let [p0, p1, q0, q1] = proof.top_evals[ci];
        let denom = q0 * q1;
        let numer = p0 * q1 + p1 * q0;
        let expected_sum = table_sum::<F, EF>(c, &proof.multiplicities[*req_idx]);
        if denom == EF::zero() || numer != expected_sum * denom {
            return Err(error("gkr top projective fraction sum failed"));
        }
    }
    child.append_message(b"LogUp-GKR top evals v1", &proof.top_evals);
    let mu0: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
    let one_minus_mu0 = EF::one() - mu0;
    let mut cur_r: Vec<EF> = vec![mu0];
    let mut cur_p_claims: Vec<EF> = proof
        .top_evals
        .iter()
        .map(|&[p0, p1, _, _]| one_minus_mu0 * p0 + mu0 * p1)
        .collect();
    let mut cur_q_claims: Vec<EF> = proof
        .top_evals
        .iter()
        .map(|&[_, _, q0, q1]| one_minus_mu0 * q0 + mu0 * q1)
        .collect();

    // 2. Verify layers k = 1 .. n - 1.
    let mut all_rhos: Vec<Vec<EF>> = Vec::with_capacity(proof.layers.len());
    let zk_rho: Option<EF> = if let Some((mask_root, mask_sums, mask_evals)) = zk_cfg {
        if mask_sums.len() != proof.layers.len() || mask_evals.len() != proof.layers.len() {
            return Err(error("gkr zk mask count mismatch"));
        }
        child.append_message(b"LogUp-GKR HyperPlonk ZK mask root v1", &(mask_root, mask_sums));
        Some(child.get_challenge(b"LogUp-GKR HyperPlonk ZK mask rho"))
    } else {
        None
    };
    for (layer_idx, lp) in proof.layers.iter().enumerate() {
        let layer = layer_idx + 1;
        if lp.sumcheck.len() != layer || lp.child_evals.len() != count {
            return Err(error("gkr layer proof shape mismatch"));
        }
        let batch_alpha: EF = child.get_challenge(b"LogUp-GKR layer batch alpha");
        let mut alpha_p = Vec::with_capacity(count);
        let mut alpha_q = Vec::with_capacity(count);
        let mut cur_a = EF::one();
        let mut claim = EF::zero();
        for ci in 0..count {
            alpha_p.push(cur_a);
            claim += cur_a * cur_p_claims[ci];
            cur_a *= batch_alpha;
            alpha_q.push(cur_a);
            claim += cur_a * cur_q_claims[ci];
            cur_a *= batch_alpha;
        }
        if let (Some((_, mask_sums, _)), Some(zrho)) = (zk_cfg, zk_rho) {
            claim += zrho * mask_sums[layer_idx];
        }

        let mut rhos = Vec::with_capacity(layer);
        for (round, poly) in lp.sumcheck.iter().enumerate() {
            if poly.boolean_sum() != claim {
                return Err(error("gkr layer sumcheck recurrence failed"));
            }
            child.append_message(
                b"LogUp-GKR sumcheck poly v1",
                &(layer as u64, round as u64, poly),
            );
            let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
            claim = poly.eval(rho);
            rhos.push(rho);
        }

        // Check final sumcheck evaluation against `child_evals` (+ optional HyperPlonk mask eval).
        let eq_val = cur_r
            .iter()
            .zip(&rhos)
            .fold(EF::one(), |acc, (&a, &b)| acc * eq_scalar(a, b));
        let mut inner_val = EF::zero();
        for ci in 0..count {
            let [p0, p1, q0, q1] = lp.child_evals[ci];
            inner_val += alpha_p[ci] * (p0 * q1 + p1 * q0) + alpha_q[ci] * (q0 * q1);
        }
        let expected_final = if let (Some((_, _, mask_evals)), Some(zrho)) = (zk_cfg, zk_rho) {
            eq_val * inner_val + zrho * mask_evals[layer_idx]
        } else {
            eq_val * inner_val
        };
        if expected_final != claim {
            return Err(error("gkr layer terminal sumcheck check failed"));
        }
        all_rhos.push(rhos.clone());

        child.append_message(b"LogUp-GKR child evals v1", &(layer as u64, &lp.child_evals));
        let mu: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
        let one_minus_mu = EF::one() - mu;
        let mut next_r = Vec::with_capacity(layer + 1);
        next_r.push(mu);
        next_r.extend_from_slice(&rhos);
        cur_r = next_r;
        cur_p_claims = lp
            .child_evals
            .iter()
            .map(|&[p0, p1, _, _]| one_minus_mu * p0 + mu * p1)
            .collect();
        cur_q_claims = lp
            .child_evals
            .iter()
            .map(|&[_, _, q0, q1]| one_minus_mu * q0 + mu * q1)
            .collect();
    }

    // 3. Verify terminal claims against `source_values` and authenticate original sources.
    for (i, (v, s)) in proof.source_values.iter().zip(sources).enumerate() {
        if v.len() != k {
            return Err(error("gkr source value width mismatch"));
        }
        s.parameters.validate_values(v).map_err(convert)?;
        if !used[i] && v.iter().any(|&x| x != F::zero()) {
            return Err(error("gkr unused source value must be zero"));
        }
    }
    let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
        .map_err(convert)?;
    for (ci, (req_idx, c)) in challenges.iter().enumerate() {
        let expected_p = prefix(&cur_r, requests[*req_idx].config.logical_len());
        if cur_p_claims[ci] != expected_p {
            return Err(error("gkr terminal mask check failed"));
        }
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
        if cur_q_claims[ci] != c.r + g_val {
            return Err(error("gkr terminal denominator check failed"));
        }
    }

    child.append_message(b"LogUp-GKR terminal sources v1", &proof.source_values);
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
    Ok((all_rhos, (reps, vec![norm_query], values_per_root)))
}

/// HyperPlonk-style zero-knowledge separable sumcheck masking (`refs/2022-1355.pdf`,
/// Appendix A.3) for LogUp-GKR degree-3 layer sumchecks.
///
/// Masks each `k`-variable degree-3 sumcheck `sum_{x in {0,1}^k} F_k(x) = C_k` with a
/// uniform random separable polynomial `g_k(X_1, ..., X_k) = c0 + sum_j (a_j X_j + b_j X_j^2 + d_j X_j^3)`
/// committed in base-field coordinates via `pcs::whir::commit_zk` and opened once at the
/// batched evaluation point via `pcs::whir::prove_zk`.
pub mod zk {
    use super::CubicPoly;
    use algebra::{AbstractExtensionField, Field, NTTField};
    use helper::{FiatShamirTranscript, Transcript};
    use pcs::{
        utils::hash::Hash,
        whir::{self, Commitment, Parameters as WhirParams, ZkProof},
    };
    use rand::{CryptoRng, Rng};
    use serde::{Deserialize, Serialize};

    /// Uniform random separable degree-3 masking polynomial for a `k`-variable sumcheck.
    #[derive(Clone, Debug)]
    pub struct ZkLayerMask<EF: Field> {
        /// Constant term `c0`.
        pub c0: EF,
        /// Per-variable cubic coefficients `[a_j, b_j, d_j]` for `j in 0..k`.
        pub terms: Vec<[EF; 3]>,
    }

    // Keep the preceding power for the suffix. With no variables left its weight is zero.
    fn mask_round<T>(
        mut rem: usize,
        prefix: T,
        suffix: T,
        term: [T; 3],
        zero: T,
        one: T,
    ) -> (T, T, T, T)
    where
        T: Copy + core::ops::Add<Output = T> + core::ops::Mul<Output = T>,
    {
        let mut full = one;
        let mut half = zero;
        while rem != 0 {
            half = full;
            full = full + full;
            rem -= 1;
        }
        (
            full * prefix + half * suffix,
            full * term[0],
            full * term[1],
            full * term[2],
        )
    }

    impl<EF: Field> ZkLayerMask<EF> {
        /// Sample a fresh uniform random separable degree-3 mask over `EF`.
        pub fn random<F: NTTField, R: Rng + CryptoRng>(num_vars: usize, rng: &mut R) -> Self
        where
            EF: AbstractExtensionField<F>,
        {
            let mut sample_ef = || -> EF { EF::from_base_fn(|_| F::random(&mut *rng)) };
            let c0 = sample_ef();
            let terms = (0..num_vars)
                .map(|_| [sample_ef(), sample_ef(), sample_ef()])
                .collect();
            Self { c0, terms }
        }

        /// Number of extension-field coefficients `1 + 3 * k`.
        pub fn num_coeffs(&self) -> usize {
            1 + 3 * self.terms.len()
        }

        /// Closed-form Boolean hypercube sum `sum_{x in {0,1}^k} g(x)`.
        pub fn hypercube_sum(&self) -> EF {
            let k = self.terms.len();
            let two_pow_k = pow2_ef::<EF>(k);
            let two_pow_km1 = if k == 0 { EF::zero() } else { pow2_ef::<EF>(k - 1) };
            let mut sum_terms = EF::zero();
            for &[a, b, d] in &self.terms {
                sum_terms += a + b + d;
            }
            two_pow_k * self.c0 + two_pow_km1 * sum_terms
        }

        /// Exact univariate cubic contribution of `g` at sumcheck round `round`,
        /// given `prefix_eval = c0 + sum_{j < round} (a_j r_j + b_j r_j^2 + d_j r_j^3)`
        /// and `suffix_sum = sum_{j > round} (a_j + b_j + d_j)`.
        pub fn round_poly(&self, round: usize, prefix_eval: EF, suffix_sum: EF) -> CubicPoly<EF> {
            let (c0, c1, c2, c3) = mask_round(
                self.terms.len() - 1 - round,
                prefix_eval,
                suffix_sum,
                self.terms[round],
                EF::zero(),
                EF::one(),
            );
            CubicPoly { c0, c1, c2, c3 }
        }

        /// Evaluate `g(point)` in `O(k)` field operations.
        pub fn eval(&self, point: &[EF]) -> EF {
            assert_eq!(point.len(), self.terms.len());
            let mut acc = self.c0;
            for (&r, &[a, b, d]) in point.iter().zip(&self.terms) {
                acc += r * (a + r * (b + r * d));
            }
            acc
        }

        /// Linear evaluation weights `[1, r_0, r_0^2, r_0^3, ...]` such that `<coeffs, weights> = g(point)`.
        pub fn eval_weights(point: &[EF]) -> Vec<EF> {
            let mut w = Vec::with_capacity(1 + 3 * point.len());
            w.push(EF::one());
            for &r in point {
                let r2 = r * r;
                let r3 = r2 * r;
                w.push(r);
                w.push(r2);
                w.push(r3);
            }
            w
        }
        /// Linear hypercube-sum weights `[2^k, 2^{k-1}, 2^{k-1}, 2^{k-1}, ...]`
        /// such that `<coeffs, sum_weights(k)> = sum_{x in {0,1}^k} g(x)`.
        pub fn sum_weights(k: usize) -> Vec<EF> {
            let mut w = Vec::with_capacity(1 + 3 * k);
            w.push(pow2_ef::<EF>(k));
            let half = if k == 0 { EF::zero() } else { pow2_ef::<EF>(k - 1) };
            for _ in 0..k {
                w.push(half);
                w.push(half);
                w.push(half);
            }
            w
        }
    }

    fn pow2_ef<EF: Field>(exp: usize) -> EF {
        let mut acc = EF::one();
        for _ in 0..exp {
            acc += acc;
        }
        acc
    }

    /// Batched ZK opening proof authenticating `g_k(rho_k)` for all GKR layers `k = 1..n-1`
    /// via a single zero-knowledge WHIR proof (`refs/2022-1355.pdf`, Appendix A.3).
    #[derive(Clone, Debug, Serialize, Deserialize)]
    pub struct ZkLayerMaskProof<F: Field, EF: Field, O> {
        /// Hiding ZK-WHIR commitment root for all layer masks concatenated.
        pub mask_commitment: O,
        /// Claimed hypercube sums `S_{g,k}` for each layer.
        pub layer_sums: Vec<EF>,
        /// Claimed terminal evaluations `g_k(rho^{(k)})` for each layer.
        pub layer_evals: Vec<EF>,
        /// Single ZK-WHIR opening proving `sum_k gamma^k g_k(rho^{(k)})`.
        pub whir_zk_proof: ZkProof<F, EF, O>,
    }

    /// Flatten all `ZkLayerMask<EF>` coefficients into a base-field vector of power-of-two length.
    pub fn flatten_masks_base<F, EF>(masks: &[ZkLayerMask<EF>]) -> (Vec<F>, usize)
    where
        F: NTTField,
        EF: AbstractExtensionField<F>,
    {
        let total_ef: usize = masks.iter().map(|m| m.num_coeffs()).sum();
        let total_base = total_ef * EF::D;
        let m_vars = total_base.next_power_of_two().ilog2().max(4) as usize;
        let padded_len = 1usize << m_vars;
        let mut out = vec![F::zero(); padded_len];
        let mut pos = 0usize;
        for m in masks {
            for b in m.c0.as_base_slice() {
                out[pos] = *b;
                pos += 1;
            }
            for &[a, b, d] in &m.terms {
                for val in [a, b, d] {
                    for base in val.as_base_slice() {
                        out[pos] = *base;
                        pos += 1;
                    }
                }
            }
        }
        (out, m_vars)
    }

    /// Build the batched extension-field linear weight table authenticating BOTH
    /// `sum_k gamma^k g_k(points[k])` AND `sum_k gamma^{L + k} * (sum_{x in {0,1}^k} g_k(x))`
    /// over the base-field flattened coefficient vector (0 extra bytes!).
    pub fn batched_mask_weights<F, EF>(points: &[Vec<EF>], gamma: EF, m_vars: usize) -> Vec<EF>
    where
        F: NTTField,
        EF: AbstractExtensionField<F>,
    {
        let len = 1usize << m_vars;
        let mut weights = vec![EF::zero(); len];
        let basis: Vec<EF> = (0..EF::D)
            .map(|i| EF::from_base_fn(|j| if i == j { F::one() } else { F::zero() }))
            .collect();
        let mut gamma_l = EF::one();
        for _ in 0..points.len() {
            gamma_l *= gamma;
        }
        let mut pos = 0usize;
        let mut g_eval = EF::one();
        let mut g_sum = gamma_l;
        for pt in points {
            let lw = ZkLayerMask::<EF>::eval_weights(pt);
            let sw = ZkLayerMask::<EF>::sum_weights(pt.len());
            for (ew, hw) in lw.into_iter().zip(sw) {
                let scaled = g_eval * ew + g_sum * hw;
                for &b_i in &basis {
                    weights[pos] = scaled * b_i;
                    pos += 1;
                }
            }
            g_eval *= gamma;
            g_sum *= gamma;
        }
        weights
    }

    /// Commit a batch of separable degree-3 layer masks BEFORE running GKR sumchecks.
    pub fn commit_zk_layer_masks<F, EF, H, R>(
        masks: &[ZkLayerMask<EF>],
        blowup: usize,
        initial_queries: usize,
        rng: &mut R,
    ) -> Result<(H::Output, whir::ZkState<F, H>, Vec<EF>, usize, WhirParams<F, EF>), String>
    where
        F: NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        R: Rng + CryptoRng,
    {
        commit_zk_layer_masks_with_pow::<F, EF, H, R>(masks, blowup, initial_queries, 0, rng)
    }

    /// Commit a batch of separable degree-3 layer masks with explicit `pow_bits`.
    pub fn commit_zk_layer_masks_with_pow<F, EF, H, R>(
        masks: &[ZkLayerMask<EF>],
        blowup: usize,
        initial_queries: usize,
        pow_bits: usize,
        rng: &mut R,
    ) -> Result<(H::Output, whir::ZkState<F, H>, Vec<EF>, usize, WhirParams<F, EF>), String>
    where
        F: NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        R: Rng + CryptoRng,
    {
        if masks.is_empty() {
            return Err("empty zk masks".into());
        }
        let (base_evals, m_vars) = flatten_masks_base::<F, EF>(masks);
        let params_zk = WhirParams::<F, EF>::new_zk(m_vars, blowup, initial_queries, pow_bits)
            .map_err(|e| e.to_string())?;
        let (comm, state) =
            whir::commit_zk::<F, EF, H, R>(&params_zk, &base_evals, rng).map_err(|e| e.to_string())?;
        let layer_sums: Vec<EF> = masks.iter().map(|m| m.hypercube_sum()).collect();
        Ok((comm.root, state, layer_sums, m_vars, params_zk))
    }

    /// Open pre-committed ZK layer masks at the actual sumcheck challenge points `points`,
    /// binding `points` and WHIR parameters before deriving `gamma` (Strong Fiat-Shamir).
    #[allow(clippy::too_many_arguments)]
    pub fn open_zk_layer_masks<F, EF, H, R>(
        transcript: &mut Transcript<EF>,
        masks: &[ZkLayerMask<EF>],
        points: &[Vec<EF>],
        mask_commitment: H::Output,
        state: &whir::ZkState<F, H>,
        layer_sums: Vec<EF>,
        m_vars: usize,
        params_zk: &WhirParams<F, EF>,
        rng: &mut R,
    ) -> Result<ZkLayerMaskProof<F, EF, H::Output>, String>
    where
        F: NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        R: Rng + CryptoRng,
    {
        if masks.len() != points.len() || masks.is_empty() {
            return Err("mask/point count mismatch".into());
        }
        let layer_evals: Vec<EF> = masks
            .iter()
            .zip(points)
            .map(|(m, pt)| m.eval(pt))
            .collect();
        transcript.append_message(
            b"HyperPlonk ZK LogUp-GKR masks v2",
            &(
                mask_commitment,
                params_zk.blowup as u64,
                params_zk.queries[0] as u64,
                params_zk.pow_bits as u64,
                m_vars as u64,
                points,
                &layer_sums,
                &layer_evals,
            ),
        );
        let gamma: EF = transcript.get_challenge(b"HyperPlonk ZK mask batch gamma");
        let weights = batched_mask_weights::<F, EF>(points, gamma, m_vars);
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &ev in &layer_evals {
            claim += g_pow * ev;
            g_pow *= gamma;
        }
        for &s in &layer_sums {
            claim += g_pow * s;
            g_pow *= gamma;
        }
        let whir_zk_proof =
            whir::prove_zk::<F, EF, H, R>(params_zk, transcript, state, &weights, claim, rng)
                .map_err(|e| e.to_string())?;
        Ok(ZkLayerMaskProof {
            mask_commitment,
            layer_sums,
            layer_evals,
            whir_zk_proof,
        })
    }

    /// Prove a batch of layer masks against their evaluation points using ZK-WHIR.
    pub fn prove_zk_layer_masks<F, EF, H, R>(
        transcript: &mut Transcript<EF>,
        masks: &[ZkLayerMask<EF>],
        points: &[Vec<EF>],
        blowup: usize,
        initial_queries: usize,
        rng: &mut R,
    ) -> Result<ZkLayerMaskProof<F, EF, H::Output>, String>
    where
        F: NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        R: Rng + CryptoRng,
    {
        let (mask_root, state, layer_sums, m_vars, params_zk) =
            commit_zk_layer_masks_with_pow::<F, EF, H, R>(masks, blowup, initial_queries, 0, rng)?;
        open_zk_layer_masks::<F, EF, H, R>(
            transcript,
            masks,
            points,
            mask_root,
            &state,
            layer_sums,
            m_vars,
            &params_zk,
            rng,
        )
    }

    /// Verify a batched ZK layer-mask opening proof (zero PoW convenience wrapper).
    pub fn verify_zk_layer_masks<F, EF, H>(
        transcript: &mut Transcript<EF>,
        points: &[Vec<EF>],
        blowup: usize,
        initial_queries: usize,
        proof: &ZkLayerMaskProof<F, EF, H::Output>,
    ) -> Result<(), String>
    where
        F: NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
    {
        verify_zk_layer_masks_with_pow::<F, EF, H>(
            transcript,
            points,
            blowup,
            initial_queries,
            0,
            proof,
        )
    }

    /// Verify a batched ZK layer-mask opening proof with explicit `pow_bits`.
    pub fn verify_zk_layer_masks_with_pow<F, EF, H>(
        transcript: &mut Transcript<EF>,
        points: &[Vec<EF>],
        blowup: usize,
        initial_queries: usize,
        pow_bits: usize,
        proof: &ZkLayerMaskProof<F, EF, H::Output>,
    ) -> Result<(), String>
    where
        F: NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
    {
        if proof.layer_sums.len() != points.len()
            || proof.layer_evals.len() != points.len()
            || points.is_empty()
        {
            return Err("zk mask proof shape mismatch".into());
        }
        let total_ef: usize = points.iter().map(|pt| 1 + 3 * pt.len()).sum();
        let m_vars = (total_ef * EF::D).next_power_of_two().ilog2().max(4) as usize;
        let params_zk = WhirParams::<F, EF>::new_zk(m_vars, blowup, initial_queries, pow_bits)
            .map_err(|e| e.to_string())?;
        transcript.append_message(
            b"HyperPlonk ZK LogUp-GKR masks v2",
            &(
                proof.mask_commitment,
                params_zk.blowup as u64,
                params_zk.queries[0] as u64,
                params_zk.pow_bits as u64,
                m_vars as u64,
                points,
                &proof.layer_sums,
                &proof.layer_evals,
            ),
        );
        let gamma: EF = transcript.get_challenge(b"HyperPlonk ZK mask batch gamma");
        let weights = batched_mask_weights::<F, EF>(points, gamma, m_vars);
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &ev in &proof.layer_evals {
            claim += g_pow * ev;
            g_pow *= gamma;
        }
        for &s in &proof.layer_sums {
            claim += g_pow * s;
            g_pow *= gamma;
        }
        let comm = Commitment {
            root: proof.mask_commitment,
        };
        whir::verify_zk::<F, EF, H, _>(
            &params_zk,
            transcript,
            &comm,
            m_vars,
            claim,
            &proof.whir_zk_proof,
            |z_prefix| {
                if weights.len() != (1usize << z_prefix.len()) {
                    return Err(pcs::whir::Error("ZK layer-mask weight length mismatch"));
                }
                let mut cur = weights.clone();
                for &z in z_prefix {
                    let h = cur.len() / 2;
                    for i in 0..h {
                        cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
                    }
                    cur.truncate(h);
                }
                Ok(cur[0])
            },
        )
        .map_err(|e| e.to_string())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use algebra::{Goldilocks, GoldilocksExtension4};
        use num_traits::{One, Zero};
        use rand::{SeedableRng, rngs::StdRng};
        use sha2::Sha512;

        #[test]
        fn hyperplonk_zk_separable_mask_sumcheck_and_whir_opening() {
            type F = Goldilocks;
            type E4 = GoldilocksExtension4;
            let mut rng = StdRng::seed_from_u64(12345);
            let masks: Vec<ZkLayerMask<E4>> = (1..=6)
                .map(|k| ZkLayerMask::<E4>::random::<F, _>(k, &mut rng))
                .collect();
            let points: Vec<Vec<E4>> = (1..=6)
                .map(|k| {
                    (0..k)
                        .map(|j| E4::from_base(F::new((k * 31 + j * 17 + 5) as u64)))
                        .collect()
                })
                .collect();

            // Verify every layer's closed-form round_poly satisfies exact sumcheck recurrence!
            for (mask, pt) in masks.iter().zip(&points) {
                let mut claim = mask.hypercube_sum();
                let mut prefix_eval = mask.c0;
                let mut suffix_sum = mask
                    .terms
                    .iter()
                    .fold(E4::zero(), |acc, &[a, b, d]| acc + a + b + d);
                for (round, &r) in pt.iter().enumerate() {
                    let [a, b, d] = mask.terms[round];
                    suffix_sum -= a + b + d;
                    let poly = mask.round_poly(round, prefix_eval, suffix_sum);
                    assert_eq!(poly.boolean_sum(), claim);
                    claim = poly.eval(r);
                    prefix_eval += r * (a + r * (b + r * d));
                }
                assert_eq!(claim, mask.eval(pt));
            }

            // Prove and verify the batched ZK-WHIR opening across all 6 layers.
            let mut pt = Transcript::<E4>::new_direct_extension::<F>();
            let proof =
                prove_zk_layer_masks::<F, E4, Sha512, _>(&mut pt, &masks, &points, 4, 24, &mut rng)
                    .expect("zk mask prove");
            let mut vt = Transcript::<E4>::new_direct_extension::<F>();
            verify_zk_layer_masks::<F, E4, Sha512>(&mut vt, &points, 4, 24, &proof)
                .expect("zk mask verify");

            // Tampered eval must reject.
            let mut bad = proof.clone();
            bad.layer_evals[2] += E4::one();
            let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
            assert!(
                verify_zk_layer_masks::<F, E4, Sha512>(&mut vt_bad, &points, 4, 24, &bad).is_err()
            );
        }
    }
}

/// Committed-RHS Zero-Knowledge LogUp-GKR (`Protocol-14`):
/// - Eliminates plaintext `multiplicities` from both proof bytes and Fiat-Shamir transcript.
/// - Commits flattened multiplicities via `pcs::whir::commit_zk` BEFORE compression challenges.
/// - Proves the linear LogUp RHS `<m_vec, inv_table_weights> = sum_ci delta^ci * (p_0/q_0 + p_1/q_1)`
///   via a single batched `pcs::whir::prove_zk` opening bound with Strong Fiat-Shamir.
/// - Exploits exact half-duplication + constant-padding shortcut on Blind Rotation witnesses.
pub mod committed {
    use super::*;
    use pcs::whir::{self, Commitment as WhirCommitment, Parameters as WhirParams, ZkProof as WhirZkProof};

    /// Committed-RHS Zero-Knowledge LogUp-GKR proof with ZERO plaintext multiplicities.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    pub struct CommittedZkMaskedProof<F: Field, EF: Field, O, M> {
        /// Hiding ZK-WHIR commitment root for flattened multiplicity counts across all requests.
        pub mult_commitment: O,
        /// Top layer (`k = 1`) projective outputs `[p_1(0), p_1(1), q_1(0), q_1(1)]` per request.
        pub top_evals: Vec<[EF; 4]>,
        /// HyperPlonk-masked GKR layer proofs for `k = 1..n-1`.
        pub layers: Vec<LayerProof<EF>>,
        /// One common-query claim per original source registry slot at terminal point `r_n`.
        pub source_values: Vec<Vec<F>>,
        /// Deferred or immediate multi-root source opening.
        pub source_opening: M,
        /// Batched ZK-WHIR opening proof authenticating the HyperPlonk A.3 layer masks.
        pub mask_proof: zk::ZkLayerMaskProof<F, EF, O>,
        /// Batched ZK-WHIR opening proof authenticating `<m_vec, inv_table_weights> = claimed_rhs`.
        pub mult_opening: WhirZkProof<F, EF, O>,
    }

    fn child_committed_mult<
        F: PrimeField + Serialize,
        EF: AbstractExtensionField<F>,
        O: Serialize,
    >(
        parent: &mut Transcript<F>,
        mult_commitment: &O,
    ) -> Transcript<EF> {
        parent.append_message(b"committed-rhs zk gkr mult commitment v1", mult_commitment);
        let empty: [F; 0] = [];
        crate::packed_extension_lookup::child(parent, &empty)
    }

    fn batch_invert_ef<EF: Field>(vals: &[EF]) -> Result<Vec<EF>, Error> {
        let n = vals.len();
        if n == 0 {
            return Ok(Vec::new());
        }
        let mut prefix = Vec::with_capacity(n);
        let mut acc = EF::one();
        for &v in vals {
            if v.is_zero() {
                return Err(error("committed-rhs zero denominator in LogUp table"));
            }
            prefix.push(acc);
            acc *= v;
        }
        let mut inv_acc = acc.inv();
        let mut out = vec![EF::zero(); n];
        for i in (0..n).rev() {
            out[i] = prefix[i] * inv_acc;
            inv_acc *= vals[i];
        }
        Ok(out)
    }

    /// Deduplicate requests by identical public table `(table, repetitions)` so requests
    /// sharing the same public table (e.g. `table_lo` x 8, `table_hi` x 8, `table_z` x 2)
    /// share ONE LogUp challenge tuple and ONE merged multiplicity slice (`6154 -> 1534`
    /// entries, `mult_vars = 13 -> 11`), preserving Haböck Lemma 5 as long as the merged
    /// logical query count per table stays strictly below `char(F)`.
    fn group_unique_tables<F: PrimeField>(
        requests: &[Request<F>],
    ) -> (Vec<usize>, Vec<usize>, Vec<Vec<usize>>) {
        let mut rep_req: Vec<usize> = Vec::new();
        let mut req_to_group: Vec<usize> = Vec::with_capacity(requests.len());
        let mut group_members: Vec<Vec<usize>> = Vec::new();
        for (req_idx, req) in requests.iter().enumerate() {
            let found = rep_req.iter().position(|&rep| {
                requests[rep].config.repetitions() == req.config.repetitions()
                    && requests[rep].config.table() == req.config.table()
            });
            if let Some(g) = found {
                req_to_group.push(g);
                group_members[g].push(req_idx);
            } else {
                let g = rep_req.len();
                rep_req.push(req_idx);
                req_to_group.push(g);
                group_members.push(vec![req_idx]);
            }
        }
        (rep_req, req_to_group, group_members)
    }

    /// Sample one shared LogUp challenge per `(unique_table_group, rep)` and expand it to
    /// every member request in deterministic request order.
    fn shared_table_challenges<F: PrimeField, EF: AbstractExtensionField<F> + Serialize>(
        child: &mut Transcript<EF>,
        requests: &[Request<F>],
        rep_req: &[usize],
        req_to_group: &[usize],
    ) -> (
        Vec<(usize, crate::packed_extension_lookup::Challenge<EF>)>,
        Vec<(usize, crate::packed_extension_lookup::Challenge<EF>)>,
    ) {
        let mut group_challenges: Vec<Vec<crate::packed_extension_lookup::Challenge<EF>>> =
            Vec::with_capacity(rep_req.len());
        let mut flat_group_challenges = Vec::new();
        for (g, &rep_idx) in rep_req.iter().enumerate() {
            let cfg = &requests[rep_idx].config;
            let cs = crate::packed_extension_lookup::challenges::<F, EF>(child, cfg);
            for c in &cs {
                flat_group_challenges.push((g, c.clone()));
            }
            group_challenges.push(cs);
        }
        let mut per_req_challenges = Vec::new();
        for (req_idx, &g) in req_to_group.iter().enumerate() {
            for c in &group_challenges[g] {
                per_req_challenges.push((req_idx, c.clone()));
            }
        }
        (per_req_challenges, flat_group_challenges)
    }

    fn build_committed_mult_weights<F: PrimeField, EF: AbstractExtensionField<F>>(
        requests: &[Request<F>],
        rep_req: &[usize],
        group_challenges: &[(usize, crate::packed_extension_lookup::Challenge<EF>)],
        delta: EF,
        mult_vars: usize,
    ) -> Result<Vec<EF>, Error> {
        let mut offsets = Vec::with_capacity(rep_req.len());
        let mut total_entries = 0usize;
        for &rep_idx in rep_req {
            offsets.push(total_entries);
            total_entries += requests[rep_idx].config.table().len();
        }
        let mut denoms = Vec::with_capacity(group_challenges.len() * 256);
        let mut positions = Vec::with_capacity(group_challenges.len() * 256);
        let mut scales = Vec::with_capacity(group_challenges.len());
        let mut d_pow = EF::one();
        for &(g, ref c) in group_challenges {
            scales.push(d_pow);
            let off = offsets[g];
            for (t, row) in requests[rep_req[g]].config.table().iter().enumerate() {
                let mut d = c.r;
                for (&v, &pw) in row.iter().zip(&c.powers) {
                    d += pw * v;
                }
                denoms.push(d);
                positions.push((off + t, scales.len() - 1));
            }
            d_pow *= delta;
        }
        let invs = batch_invert_ef(&denoms)?;
        let mut weights = vec![EF::zero(); 1usize << mult_vars];
        for ((pos, ci), inv) in positions.into_iter().zip(invs) {
            weights[pos] += scales[ci] * inv;
        }
        Ok(weights)
    }

    /// Aggregate per-request LHS rational sums into per-`(unique_table_group, rep)` sums
    /// matching `group_challenges` order.
    fn aggregate_group_lhs_sums<F: PrimeField, EF: AbstractExtensionField<F>>(
        requests: &[Request<F>],
        rep_req: &[usize],
        req_to_group: &[usize],
        lhs_sums: &[EF],
    ) -> Vec<EF> {
        let mut group_offsets = Vec::with_capacity(rep_req.len());
        let mut total_gc = 0usize;
        for &rep_idx in rep_req {
            group_offsets.push(total_gc);
            total_gc += requests[rep_idx].config.repetitions();
        }
        let mut out = vec![EF::zero(); total_gc];
        let mut cursor = 0usize;
        for (req_idx, &g) in req_to_group.iter().enumerate() {
            let reps = requests[req_idx].config.repetitions();
            let base = group_offsets[g];
            for r in 0..reps {
                out[base + r] += lhs_sums[cursor + r];
            }
            cursor += reps;
        }
        out
    }

    fn eval_multilinear_ef<EF: Field>(
        weights: &[EF],
        z_prefix: &[EF],
    ) -> Result<EF, pcs::whir::Error> {
        if weights.len() != (1usize << z_prefix.len()) {
            return Err(pcs::whir::Error("ZK mult weight length mismatch"));
        }
        let mut cur = weights.to_vec();
        for &z in z_prefix {
            let h = cur.len() / 2;
            for i in 0..h {
                cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(h);
        }
        Ok(cur[0])
    }

    /// Prove deferred Committed-RHS Zero-Knowledge LogUp-GKR (`Protocol-14`) with
    /// HyperPlonk A.3 layer masks, Strong Fiat-Shamir, and half-duplicate + constant-padding
    /// prover shortcut. ZERO plaintext multiplicities appear in the proof or transcript.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_deferred_committed_zk_masked_with_virtual_pow_statistics<F, EF, H, P, R>(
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
    ) -> Result<(CommittedZkMaskedProof<F, EF, H::Output, ()>, DeferredClaims<F>), Error>
    where
        F: algebra::NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        P: CanonicalPcs<F, H>,
        R: Rng + CryptoRng,
    {
        let timer = std::time::Instant::now();
        let witness: Vec<&PackedTable<F>> = sources.iter().map(|s| s.table()).collect();
        let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
        let requests = canonical_requests::<F, H, P>(
            requests,
            sources
                .first()
                .ok_or_else(|| error("empty gkr registry"))?
                .parameters,
        )?;
        let requests = &requests[..];
        if !virtual_linear.is_empty() {
            if virtual_linear.len() != requests.len() {
                return Err(error("gkr virtual linear request count mismatch"));
            }
            for (req, vl_opt) in requests.iter().zip(virtual_linear) {
                if let Some(vl) = vl_opt {
                    if req.config.num_columns() != 1
                        || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                    {
                        return Err(error("gkr virtual linear column shape"));
                    }
                }
            }
            parent.append_message(b"canonical gkr virtual linear v1", &virtual_linear);
        }
        let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, &public, requests)?;
        let used = used_slots(sources.len(), requests, virtual_linear);
        let size = 1usize << n;
        for (table, source) in witness.iter().zip(sources) {
            table.validate().map_err(convert)?;
            if table.num_vars() != source.parameters.num_vars() || table.width() != k {
                return Err(error("gkr lookup source witness shape"));
            }
        }

        // Detect exact half-duplication + trailing-zero padding when every request covers full `size`.
        let half_n = size / 2;
        let all_full_len = requests.iter().all(|r| r.config.logical_len() == size);
        let half_dup_active: Option<usize> = if n >= 2
            && all_full_len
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

        // 1. Compute multiplicities (with 2.8x half-dup + zero-tail shortcut when applicable).
        let raw_multiplicities = compute_raw_multiplicities::<F>(
            &witness,
            requests,
            virtual_linear,
            half_n,
            half_dup_active,
        )?;

        // 2. Shared-table multiplicity compression (`6154 -> 1534`, `mult_vars: 13 -> 11`):
        //    merge multiplicities across requests sharing identical public tables, then commit
        //    via hiding ZK-WHIR BEFORE sampling compression challenges.
        let (rep_req, req_to_group, group_members) = group_unique_tables(requests);
        let mut merged_multiplicities: Vec<Vec<F>> = Vec::with_capacity(rep_req.len());
        for (g, &rep_idx) in rep_req.iter().enumerate() {
            let tlen = requests[rep_idx].config.table().len();
            let mut merged = vec![F::zero(); tlen];
            for &member in &group_members[g] {
                for (dst, &src) in merged.iter_mut().zip(&raw_multiplicities[member]) {
                    *dst += src;
                }
            }
            merged_multiplicities.push(sources[0].parameters.normalize_values(merged));
        }
        let total_entries: usize = merged_multiplicities.iter().map(|m| m.len()).sum();
        let mult_vars = total_entries.next_power_of_two().ilog2().max(4) as usize;
        let mut m_vec = vec![F::zero(); 1usize << mult_vars];
        let mut pos = 0usize;
        for counts in &merged_multiplicities {
            m_vec[pos..pos + counts.len()].copy_from_slice(counts);
            pos += counts.len();
        }
        let params_mult =
            WhirParams::<F, EF>::new_zk(mult_vars, blowup, initial_queries, pow_bits)
                .map_err(|e| error(&e.to_string()))?;
        let (mult_comm, mult_state) =
            whir::commit_zk::<F, EF, H, R>(&params_mult, &m_vec, rng)
                .map_err(|e| error(&e.to_string()))?;
        let mult_root = mult_comm.root;

        // Commit HyperPlonk A.3 layer masks before running sumchecks.
        let masks: Vec<zk::ZkLayerMask<EF>> = (1..n)
            .map(|k_layer| zk::ZkLayerMask::<EF>::random::<F, _>(k_layer, rng))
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

        let mut child = child_committed_mult::<F, EF, H::Output>(parent, &mult_root);
        let (challenges, group_challenges) =
            shared_table_challenges::<F, EF>(&mut child, requests, &rep_req, &req_to_group);

        // 3. Build projective fraction trees and run HyperPlonk-masked layer sumchecks.
        struct PlainCommittedHooks<'a, EF: Field, O> {
            mask_root: O,
            layer_sums: &'a [EF],
        }
        impl<'a, EF: Field + Serialize, O: Serialize> CommittedGkrHooks<EF>
            for PlainCommittedHooks<'a, EF, O>
        {
            fn on_top(
                &mut self,
                ch: &mut Transcript<EF>,
                top_ev: &[[EF; 4]],
            ) -> Result<(EF, EF), Error> {
                ch.append_message(b"LogUp-GKR top evals v1", &top_ev);
                let mu0: EF = ch.get_challenge(b"LogUp-GKR layer fold mu");
                ch.append_message(
                    b"LogUp-GKR HyperPlonk ZK mask root v1",
                    &(&self.mask_root, &self.layer_sums),
                );
                let zk_rho: EF = ch.get_challenge(b"LogUp-GKR HyperPlonk ZK mask rho");
                Ok((mu0, zk_rho))
            }
            fn on_layer(
                &mut self,
                ch: &mut Transcript<EF>,
                layer: usize,
                _cur_r: &[EF],
                _alpha_p: &[EF],
                _alpha_q: &[EF],
                _sumcheck: &[CubicPoly<EF>],
                _rhos: &[EF],
                child_ev: &[[EF; 4]],
            ) -> Result<(Vec<[EF; 4]>, EF), Error> {
                ch.append_message(b"LogUp-GKR child evals v1", &(layer as u64, &child_ev));
                let mu: EF = ch.get_challenge(b"LogUp-GKR layer fold mu");
                Ok((child_ev.to_vec(), mu))
            }
        }
        let mut plain_hooks = PlainCommittedHooks {
            mask_root,
            layer_sums: &layer_sums,
        };
        let (top_evals, layers, all_rhos, cur_r, cur_p_claims, cur_q_claims) =
            run_committed_tree_and_layers::<F, EF, _>(
                &witness,
                requests,
                virtual_linear,
                &challenges,
                &raw_multiplicities,
                half_dup_active,
                n,
                size,
                count,
                &masks,
                &mut child,
                timer,
                statistics,
                &mut plain_hooks,
            )?;

        // 4. Terminal source evaluation at `cur_r` via direct split-`eq` `EF::dot_base`.
        let timer = std::time::Instant::now();
        let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
            .map_err(convert)?;
        let raw_source_values: Vec<Vec<F>> = if sources[0].parameters.num_vars() >= 1 {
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
                .collect::<Result<_, _>>()?
        };
        let source_values: Vec<Vec<F>> = raw_source_values
            .into_iter()
            .zip(sources)
            .enumerate()
            .map(|(i, (v, s))| {
                if used[i] {
                    s.parameters.normalize_values(v)
                } else {
                    v
                }
            })
            .collect();

        for (ci, (req_idx, c)) in challenges.iter().enumerate() {
            let expected_p = prefix(&cur_r, requests[*req_idx].config.logical_len());
            if cur_p_claims[ci] != expected_p {
                return Err(error("committed gkr terminal mask claim mismatch"));
            }
            let mut g_val = EF::zero();
            if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                let mut lin = EF::from_base(vl.constant);
                for &(coeff, slot) in &vl.terms {
                    let applied = pulled.apply(&source_values[slot], k).map_err(convert)?;
                    lin += EF::from_base(coeff)
                        * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
                }
                g_val = c.powers[0] * lin;
            } else {
                for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                    let applied = pulled.apply(&source_values[slot], k).map_err(convert)?;
                    g_val += w * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
                }
            }
            if cur_q_claims[ci] != c.r + g_val {
                return Err(error("committed gkr terminal denominator claim mismatch"));
            }
        }
        child.append_message(b"LogUp-GKR terminal sources v1", &source_values);
        finish_child(parent, &mut child);
        statistics.terminal_evaluation += timer.elapsed();

        // 5. Open HyperPlonk A.3 layer masks via ZK-WHIR (Strong FS).
        let mask_proof = if parent.is_classical() {
            let mut zk_t = parent
                .fork_classical_extension::<F, EF>(
                    b"LogUp-GKR HyperPlonk ZK mask open v2",
                    b"HyperPlonk ZK LogUp-GKR",
                )
                .map_err(|e| error(e))?;
            zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask root v2", &mask_root);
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
            parent.get_challenge_bytes(b"LogUp-GKR HyperPlonk ZK mask seed v2", &mut seed);
            let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
            zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask open v2", &(seed, mask_root));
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

        // 6. Open compressed shared-table multiplicities against `<m_vec, inv_weights> = sum_u delta^u * group_lhs_u`
        //    via ONE ZK-WHIR proof bound with Strong Fiat-Shamir!
        let mut lhs_sums = Vec::with_capacity(count);
        for &[p0, p1, q0, q1] in &top_evals {
            let denom = q0 * q1;
            if denom.is_zero() {
                return Err(error("committed gkr zero top denominator"));
            }
            lhs_sums.push((p0 * q1 + p1 * q0) * denom.inv());
        }
        let group_lhs_sums =
            aggregate_group_lhs_sums::<F, EF>(requests, &rep_req, &req_to_group, &lhs_sums);
        let mult_opening = if parent.is_classical() {
            let mut mt = parent
                .fork_classical_extension::<F, EF>(
                    b"LogUp-GKR committed mult open v1",
                    b"Committed-RHS ZK LogUp-GKR",
                )
                .map_err(|e| error(e))?;
            mt.append_message(
                b"LogUp-GKR committed mult header v1",
                &(
                    mult_root,
                    params_mult.blowup as u64,
                    params_mult.queries[0] as u64,
                    params_mult.pow_bits as u64,
                    mult_vars as u64,
                    &top_evals,
                ),
            );
            let delta: EF = mt.get_challenge(b"LogUp-GKR committed mult batch delta");
            let inv_weights = build_committed_mult_weights::<F, EF>(
                requests,
                &rep_req,
                &group_challenges,
                delta,
                mult_vars,
            )?;
            let mut claimed_rhs = EF::zero();
            let mut d_pow = EF::one();
            for &s in &group_lhs_sums {
                claimed_rhs += d_pow * s;
                d_pow *= delta;
            }
            let opening = whir::prove_zk::<F, EF, H, R>(
                &params_mult,
                &mut mt,
                &mult_state,
                &inv_weights,
                claimed_rhs,
                rng,
            )
            .map_err(|e| error(&e.to_string()))?;
            parent
                .finish_classical_child(&mut mt)
                .map_err(|e| error(e))?;
            opening
        } else {
            let mut seed = [0u8; 32];
            parent.get_challenge_bytes(b"LogUp-GKR committed mult seed v1", &mut seed);
            let mut mt = Transcript::<EF>::new_direct_extension::<F>();
            mt.append_message(
                b"LogUp-GKR committed mult header v1",
                &(
                    seed,
                    mult_root,
                    params_mult.blowup as u64,
                    params_mult.queries[0] as u64,
                    params_mult.pow_bits as u64,
                    mult_vars as u64,
                    &top_evals,
                ),
            );
            let delta: EF = mt.get_challenge(b"LogUp-GKR committed mult batch delta");
            let inv_weights = build_committed_mult_weights::<F, EF>(
                requests,
                &rep_req,
                &group_challenges,
                delta,
                mult_vars,
            )?;
            let mut claimed_rhs = EF::zero();
            let mut d_pow = EF::one();
            for &s in &group_lhs_sums {
                claimed_rhs += d_pow * s;
                d_pow *= delta;
            }
            whir::prove_zk::<F, EF, H, R>(
                &params_mult,
                &mut mt,
                &mult_state,
                &inv_weights,
                claimed_rhs,
                rng,
            )
            .map_err(|e| error(&e.to_string()))?
        };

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
            CommittedZkMaskedProof {
                mult_commitment: mult_root,
                top_evals,
                layers,
                source_values,
                source_opening: (),
                mask_proof,
                mult_opening,
            },
            (reps, vec![norm_query], values_per_root),
        ))
    }

    /// Verify deferred Committed-RHS Zero-Knowledge LogUp-GKR (`Protocol-14`),
    /// returning the deferred source opening claims.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_deferred_committed_zk_masked_with_virtual_pow<F, EF, H, P>(
        parent: &mut Transcript<F>,
        helper: &P,
        sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
        requests: &[Request<F>],
        virtual_linear: &[Option<VirtualLinear<F>>],
        blowup: usize,
        initial_queries: usize,
        pow_bits: usize,
        proof: &CommittedZkMaskedProof<F, EF, H::Output, ()>,
    ) -> Result<DeferredClaims<F>, Error>
    where
        F: algebra::NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        P: CanonicalPcs<F, H>,
    {
        let requests = canonical_requests::<F, H, P>(
            requests,
            sources
                .first()
                .ok_or_else(|| error("empty gkr registry"))?
                .parameters,
        )?;
        let requests = &requests[..];
        if !virtual_linear.is_empty() {
            if virtual_linear.len() != requests.len() {
                return Err(error("gkr virtual linear request count mismatch"));
            }
            for (req, vl_opt) in requests.iter().zip(virtual_linear) {
                if let Some(vl) = vl_opt {
                    if req.config.num_columns() != 1
                        || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                    {
                        return Err(error("gkr virtual linear column shape"));
                    }
                }
            }
            parent.append_message(b"canonical gkr virtual linear v1", &virtual_linear);
        }
        let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, sources, requests)?;
        let used = used_slots(sources.len(), requests, virtual_linear);

        if proof.top_evals.len() != count
            || proof.layers.len() != n.saturating_sub(1)
            || proof.source_values.len() != sources.len()
            || proof.mask_proof.layer_sums.len() != proof.layers.len()
            || proof.mask_proof.layer_evals.len() != proof.layers.len()
        {
            return Err(error("committed gkr proof shape mismatch"));
        }

        let (rep_req, req_to_group, _) = group_unique_tables(requests);
        let mut child = child_committed_mult::<F, EF, H::Output>(parent, &proof.mult_commitment);
        let (challenges, group_challenges) =
            shared_table_challenges::<F, EF>(&mut child, requests, &rep_req, &req_to_group);

        // Compute LHS rational sums `p0/q0 + p1/q1` and reject any zero denominator.
        let mut lhs_sums = Vec::with_capacity(count);
        for &[p0, p1, q0, q1] in &proof.top_evals {
            let denom = q0 * q1;
            if denom == EF::zero() {
                return Err(error("committed gkr top zero denominator"));
            }
            lhs_sums.push((p0 * q1 + p1 * q0) * denom.inv());
        }

        child.append_message(b"LogUp-GKR top evals v1", &proof.top_evals);
        let mu0: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
        let one_minus_mu0 = EF::one() - mu0;
        let mut cur_r: Vec<EF> = vec![mu0];
        let mut cur_p_claims: Vec<EF> = proof
            .top_evals
            .iter()
            .map(|&[p0, p1, _, _]| one_minus_mu0 * p0 + mu0 * p1)
            .collect();
        let mut cur_q_claims: Vec<EF> = proof
            .top_evals
            .iter()
            .map(|&[_, _, q0, q1]| one_minus_mu0 * q0 + mu0 * q1)
            .collect();

        child.append_message(
            b"LogUp-GKR HyperPlonk ZK mask root v1",
            &(proof.mask_proof.mask_commitment, &proof.mask_proof.layer_sums),
        );
        let zk_rho: EF = child.get_challenge(b"LogUp-GKR HyperPlonk ZK mask rho");

        let mut all_rhos: Vec<Vec<EF>> = Vec::with_capacity(proof.layers.len());
        for (idx, layer_proof) in proof.layers.iter().enumerate() {
            let layer = idx + 1;
            if layer_proof.sumcheck.len() != layer || layer_proof.child_evals.len() != count {
                return Err(error("committed gkr layer proof shape mismatch"));
            }
            let batch_alpha: EF = child.get_challenge(b"LogUp-GKR layer batch alpha");
            let mut alpha_p = Vec::with_capacity(count);
            let mut alpha_q = Vec::with_capacity(count);
            let mut cur_a = EF::one();
            let mut claim = EF::zero();
            for ci in 0..count {
                alpha_p.push(cur_a);
                claim += cur_a * cur_p_claims[ci];
                cur_a *= batch_alpha;
                alpha_q.push(cur_a);
                claim += cur_a * cur_q_claims[ci];
                cur_a *= batch_alpha;
            }
            let mut cur_claim = claim + zk_rho * proof.mask_proof.layer_sums[idx];
            let mut rhos = Vec::with_capacity(layer);
            for (round, poly) in layer_proof.sumcheck.iter().enumerate() {
                if poly.boolean_sum() != cur_claim {
                    return Err(error("committed gkr sumcheck round check failed"));
                }
                child.append_message(
                    b"LogUp-GKR sumcheck poly v1",
                    &(layer as u64, round as u64, poly),
                );
                let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                cur_claim = poly.eval(rho);
                rhos.push(rho);
            }
            let mut eq_val = EF::one();
            for (&a, &b) in cur_r.iter().zip(&rhos) {
                eq_val *= eq_scalar(a, b);
            }
            let mut rhs_inner = EF::zero();
            for ci in 0..count {
                let [p0, p1, q0, q1] = layer_proof.child_evals[ci];
                rhs_inner += alpha_p[ci] * (p0 * q1 + p1 * q0) + alpha_q[ci] * (q0 * q1);
            }
            let expected_final = eq_val * rhs_inner + zk_rho * proof.mask_proof.layer_evals[idx];
            if cur_claim != expected_final {
                return Err(error("committed gkr sumcheck final gate mismatch"));
            }
            child.append_message(
                b"LogUp-GKR child evals v1",
                &(layer as u64, &layer_proof.child_evals),
            );
            let mu: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
            let one_minus_mu = EF::one() - mu;
            let mut next_r = Vec::with_capacity(layer + 1);
            next_r.push(mu);
            next_r.extend_from_slice(&rhos);
            cur_r = next_r;
            cur_p_claims = layer_proof
                .child_evals
                .iter()
                .map(|&[p0, p1, _, _]| one_minus_mu * p0 + mu * p1)
                .collect();
            cur_q_claims = layer_proof
                .child_evals
                .iter()
                .map(|&[_, _, q0, q1]| one_minus_mu * q0 + mu * q1)
                .collect();
            all_rhos.push(rhos);
        }

        let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
            .map_err(convert)?;
        for (i, (v, source)) in proof.source_values.iter().zip(sources).enumerate() {
            if v.len() != k {
                return Err(error("committed gkr source value width mismatch"));
            }
            if used[i] {
                source.parameters.validate_values(v).map_err(convert)?;
            } else if v.iter().any(|x| !x.is_zero()) {
                return Err(error("committed gkr unused source value non-zero"));
            }
        }
        for (ci, (req_idx, c)) in challenges.iter().enumerate() {
            let expected_p = prefix(&cur_r, requests[*req_idx].config.logical_len());
            if cur_p_claims[ci] != expected_p {
                return Err(error("committed gkr terminal mask verification failed"));
            }
            let mut g_val = EF::zero();
            if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                let mut lin = EF::from_base(vl.constant);
                for &(coeff, slot) in &vl.terms {
                    let applied = pulled.apply(&proof.source_values[slot], k).map_err(convert)?;
                    lin += EF::from_base(coeff)
                        * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
                }
                g_val = c.powers[0] * lin;
            } else {
                for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                    let applied = pulled.apply(&proof.source_values[slot], k).map_err(convert)?;
                    g_val += w * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
                }
            }
            if cur_q_claims[ci] != c.r + g_val {
                return Err(error("committed gkr terminal denominator verification failed"));
            }
        }
        child.append_message(b"LogUp-GKR terminal sources v1", &proof.source_values);
        finish_child(parent, &mut child);

        // Verify HyperPlonk A.3 layer masks.
        if parent.is_classical() {
            let mut zk_t = parent
                .fork_classical_extension::<F, EF>(
                    b"LogUp-GKR HyperPlonk ZK mask open v2",
                    b"HyperPlonk ZK LogUp-GKR",
                )
                .map_err(|e| error(e))?;
            zk_t.append_message(
                b"LogUp-GKR HyperPlonk ZK mask root v2",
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
            parent.get_challenge_bytes(b"LogUp-GKR HyperPlonk ZK mask seed v2", &mut seed);
            let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
            zk_t.append_message(
                b"LogUp-GKR HyperPlonk ZK mask open v2",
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

        // Verify compressed shared-table committed multiplicity ZK-WHIR opening.
        let total_entries: usize = rep_req
            .iter()
            .map(|&rep_idx| requests[rep_idx].config.table().len())
            .sum();
        let mult_vars = total_entries.next_power_of_two().ilog2().max(4) as usize;
        let group_lhs_sums =
            aggregate_group_lhs_sums::<F, EF>(requests, &rep_req, &req_to_group, &lhs_sums);
        let params_mult =
            WhirParams::<F, EF>::new_zk(mult_vars, blowup, initial_queries, pow_bits)
                .map_err(|e| error(&e.to_string()))?;
        let mult_comm = WhirCommitment {
            root: proof.mult_commitment,
        };
        if parent.is_classical() {
            let mut mt = parent
                .fork_classical_extension::<F, EF>(
                    b"LogUp-GKR committed mult open v1",
                    b"Committed-RHS ZK LogUp-GKR",
                )
                .map_err(|e| error(e))?;
            mt.append_message(
                b"LogUp-GKR committed mult header v1",
                &(
                    proof.mult_commitment,
                    params_mult.blowup as u64,
                    params_mult.queries[0] as u64,
                    params_mult.pow_bits as u64,
                    mult_vars as u64,
                    &proof.top_evals,
                ),
            );
            let delta: EF = mt.get_challenge(b"LogUp-GKR committed mult batch delta");
            let inv_weights = build_committed_mult_weights::<F, EF>(
                requests,
                &rep_req,
                &group_challenges,
                delta,
                mult_vars,
            )?;
            let mut claimed_rhs = EF::zero();
            let mut d_pow = EF::one();
            for &s in &group_lhs_sums {
                claimed_rhs += d_pow * s;
                d_pow *= delta;
            }
            whir::verify_zk::<F, EF, H, _>(
                &params_mult,
                &mut mt,
                &mult_comm,
                mult_vars,
                claimed_rhs,
                &proof.mult_opening,
                |z_prefix| eval_multilinear_ef(&inv_weights, z_prefix),
            )
            .map_err(|e| error(&e.to_string()))?;
            parent
                .finish_classical_child(&mut mt)
                .map_err(|e| error(e))?;
        } else {
            let mut seed = [0u8; 32];
            parent.get_challenge_bytes(b"LogUp-GKR committed mult seed v1", &mut seed);
            let mut mt = Transcript::<EF>::new_direct_extension::<F>();
            mt.append_message(
                b"LogUp-GKR committed mult header v1",
                &(
                    seed,
                    proof.mult_commitment,
                    params_mult.blowup as u64,
                    params_mult.queries[0] as u64,
                    params_mult.pow_bits as u64,
                    mult_vars as u64,
                    &proof.top_evals,
                ),
            );
            let delta: EF = mt.get_challenge(b"LogUp-GKR committed mult batch delta");
            let inv_weights = build_committed_mult_weights::<F, EF>(
                requests,
                &rep_req,
                &group_challenges,
                delta,
                mult_vars,
            )?;
            let mut claimed_rhs = EF::zero();
            let mut d_pow = EF::one();
            for &s in &group_lhs_sums {
                claimed_rhs += d_pow * s;
                d_pow *= delta;
            }
            whir::verify_zk::<F, EF, H, _>(
                &params_mult,
                &mut mt,
                &mult_comm,
                mult_vars,
                claimed_rhs,
                &proof.mult_opening,
                |z_prefix| eval_multilinear_ef(&inv_weights, z_prefix),
            )
            .map_err(|e| error(&e.to_string()))?;
        }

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
        Ok((reps, vec![norm_query], values_per_root))
    }
    fn compute_raw_multiplicities<F: PrimeField>(
        witness: &[&PackedTable<F>],
        requests: &[Request<F>],
        virtual_linear: &[Option<VirtualLinear<F>>],
        half_n: usize,
        half_dup_active: Option<usize>,
    ) -> Result<Vec<Vec<F>>, Error> {
        requests
            .par_iter()
            .enumerate()
            .map(|(req_idx, request)| {
                let table = request.config.table();
                let slots = &request.source_slots;
                let logical_len = request.config.logical_len();
                let (scan_len, mult_factor, pad_count) = if let Some(ah) = half_dup_active {
                    (ah, 2u64, (2 * (half_n - ah)) as u64)
                } else {
                    (logical_len, 1u64, 0u64)
                };
                let mut counts_u64 = vec![0u64; table.len()];
                if let Some(Some(vl)) = virtual_linear.get(req_idx) {
                    let slices: Vec<(F, &[F])> = vl
                        .terms
                        .iter()
                        .map(|&(coeff, slot)| (coeff, witness[slot].values()))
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
                        for row in 0..scan_len {
                            let mut acc = vl.constant;
                            for &(coeff, sl) in &slices {
                                if coeff == F::one() {
                                    acc += sl[row];
                                } else if coeff == -F::one() {
                                    acc -= sl[row];
                                } else {
                                    acc += coeff * sl[row];
                                }
                            }
                            let v: u128 = acc.canonicalized().value().as_into();
                            let idx = if v < 2048 { lut[v as usize] } else { u16::MAX };
                            if idx == u16::MAX {
                                return Err(error("gkr virtual linear value outside public table"));
                            }
                            counts_u64[idx as usize] += mult_factor;
                        }
                        if pad_count > 0 {
                            let pv: u128 = vl.constant.canonicalized().value().as_into();
                            let pidx = if pv < 2048 { lut[pv as usize] } else { u16::MAX };
                            if pidx == u16::MAX {
                                return Err(error("gkr virtual padding value outside public table"));
                            }
                            counts_u64[pidx as usize] += pad_count;
                        }
                    } else {
                        let index: HashMap<F, usize> = table
                            .iter()
                            .enumerate()
                            .map(|(i, t)| (t[0].canonicalized(), i))
                            .collect();
                        for row in 0..scan_len {
                            let mut acc = vl.constant;
                            for &(coeff, sl) in &slices {
                                acc += coeff * sl[row];
                            }
                            let at = *index
                                .get(&acc.canonicalized())
                                .ok_or_else(|| error("gkr virtual linear value outside public table"))?;
                            counts_u64[at] += mult_factor;
                        }
                        if pad_count > 0 {
                            let at = *index
                                .get(&vl.constant.canonicalized())
                                .ok_or_else(|| error("gkr virtual padding value outside public table"))?;
                            counts_u64[at] += pad_count;
                        }
                    }
                    return Ok(counts_u64
                        .into_iter()
                        .map(|c| F::new((c as usize).as_into()))
                        .collect());
                }
                let can_lut = !slots.is_empty()
                    && slots.len() <= 3
                    && table.len() <= 1024
                    && table.iter().all(|row| {
                        let d0: u128 = row[0].value().as_into();
                        d0 < 256
                            && row[1..].iter().all(|&b| {
                                let bv: u128 = b.value().as_into();
                                bv < 2
                            })
                    });
                if can_lut {
                    let mut lut = [u16::MAX; 1024];
                    for (i, row) in table.iter().enumerate() {
                        let d0: u128 = row[0].value().as_into();
                        let b1: u128 = if slots.len() >= 2 { row[1].value().as_into() } else { 0 };
                        let b2: u128 = if slots.len() >= 3 { row[2].value().as_into() } else { 0 };
                        let key = ((d0 as usize) << 2) | ((b1 as usize) << 1) | (b2 as usize);
                        lut[key] = i as u16;
                    }
                    match slots.len() {
                        1 => {
                            let s0 = witness[slots[0]].values();
                            for &v0 in &s0[..scan_len] {
                                let d0: u128 = v0.value().as_into();
                                let idx = if d0 < 256 { lut[(d0 as usize) << 2] } else { u16::MAX };
                                if idx == u16::MAX {
                                    return Err(error("gkr lookup tuple outside public table"));
                                }
                                counts_u64[idx as usize] += mult_factor;
                            }
                        }
                        2 => {
                            let s0 = witness[slots[0]].values();
                            let s1 = witness[slots[1]].values();
                            for row in 0..scan_len {
                                let d0: u128 = s0[row].value().as_into();
                                let b1: u128 = s1[row].value().as_into();
                                let idx = if d0 < 256 && b1 < 2 {
                                    lut[((d0 as usize) << 2) | ((b1 as usize) << 1)]
                                } else {
                                    u16::MAX
                                };
                                if idx == u16::MAX {
                                    return Err(error("gkr lookup tuple outside public table"));
                                }
                                counts_u64[idx as usize] += mult_factor;
                            }
                        }
                        _ => {
                            let s0 = witness[slots[0]].values();
                            let s1 = witness[slots[1]].values();
                            let s2 = witness[slots[2]].values();
                            for row in 0..scan_len {
                                let d0: u128 = s0[row].value().as_into();
                                let b1: u128 = s1[row].value().as_into();
                                let b2: u128 = s2[row].value().as_into();
                                let idx = if d0 < 256 && b1 < 2 && b2 < 2 {
                                    lut[((d0 as usize) << 2) | ((b1 as usize) << 1) | (b2 as usize)]
                                } else {
                                    u16::MAX
                                };
                                if idx == u16::MAX {
                                    return Err(error("gkr lookup tuple outside public table"));
                                }
                                counts_u64[idx as usize] += mult_factor;
                            }
                        }
                    }
                    if pad_count > 0 {
                        let pidx = lut[0];
                        if pidx == u16::MAX {
                            return Err(error("gkr zero padding tuple outside public table"));
                        }
                        counts_u64[pidx as usize] += pad_count;
                    }
                    Ok(counts_u64
                        .into_iter()
                        .map(|c| F::new((c as usize).as_into()))
                        .collect())
                } else {
                    let index: HashMap<_, _> = table
                        .iter()
                        .cloned()
                        .enumerate()
                        .map(|(i, t)| (t, i))
                        .collect();
                    let mut counts = vec![F::zero(); table.len()];
                    let mut tuple = vec![F::zero(); slots.len()];
                    let mf = F::new((mult_factor as usize).as_into());
                    for row in 0..scan_len {
                        for (value, &slot) in tuple.iter_mut().zip(slots) {
                            *value = witness[slot].values()[row];
                        }
                        let at = *index
                            .get(tuple.as_slice())
                            .ok_or_else(|| error("gkr lookup tuple outside public table"))?;
                        counts[at] += mf;
                    }
                    if pad_count > 0 {
                        let zero_tuple = vec![F::zero(); slots.len()];
                        let at = *index
                            .get(zero_tuple.as_slice())
                            .ok_or_else(|| error("gkr zero padding tuple outside public table"))?;
                        counts[at] += F::new((pad_count as usize).as_into());
                    }
                    Ok(counts)
                }
            })
            .collect::<Result<Vec<_>, Error>>()
    }

    trait CommittedGkrHooks<EF: Field> {
        fn on_top(
            &mut self,
            child: &mut Transcript<EF>,
            top_ev: &[[EF; 4]],
        ) -> Result<(EF, EF), Error>;
        #[allow(clippy::too_many_arguments)]
        fn on_layer(
            &mut self,
            child: &mut Transcript<EF>,
            layer: usize,
            cur_r: &[EF],
            alpha_p: &[EF],
            alpha_q: &[EF],
            sumcheck: &[CubicPoly<EF>],
            rhos: &[EF],
            child_ev: &[[EF; 4]],
        ) -> Result<(Vec<[EF; 4]>, EF), Error>;
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn run_committed_tree_and_layers<F, EF, Hooks>(
        witness: &[&PackedTable<F>],
        requests: &[Request<F>],
        virtual_linear: &[Option<VirtualLinear<F>>],
        challenges: &[(usize, crate::packed_extension_lookup::Challenge<EF>)],
        raw_multiplicities: &[Vec<F>],
        half_dup_active: Option<usize>,
        n: usize,
        size: usize,
        count: usize,
        masks: &[zk::ZkLayerMask<EF>],
        child: &mut Transcript<EF>,
        prep_timer: std::time::Instant,
        statistics: &mut ProverStatistics,
        hooks: &mut Hooks,
    ) -> Result<
        (
            Vec<[EF; 4]>,
            Vec<LayerProof<EF>>,
            Vec<Vec<EF>>,
            Vec<EF>,
            Vec<EF>,
            Vec<EF>,
        ),
        Error,
    >
    where
        F: PrimeField,
        EF: AbstractExtensionField<F> + Serialize,
        Hooks: CommittedGkrHooks<EF>,
    {
        let leaf_len = half_dup_active.unwrap_or(size);
        let leaf_pad_q: Vec<EF> = challenges
            .iter()
            .map(|(req_idx, c)| {
                if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                    c.r + c.powers[0] * vl.constant
                } else {
                    c.r
                }
            })
            .collect();

        // Zero-allocation streaming leaf oracle (`430-648 MiB` `leaf_q` is NEVER materialized
        // in `half_dup` mode — neither during `prep` nor at `layer = n - 1`!).
        enum LeafQKind<'a, F: Field, EF: Field> {
            VirtualLinear {
                constant: F,
                terms: Vec<(F, &'a [F])>,
                p0: EF,
                r: EF,
                z_lut: Box<[EF; 2048]>,
            },
            Slots1 {
                s0: &'a [F],
                p0: EF,
                r: EF,
                digit_lut: Box<[EF; 256]>,
            },
            Slots2 {
                s0: &'a [F],
                s1: &'a [F],
                p0: EF,
                p1: EF,
                r: EF,
                digit_lut: Box<[EF; 256]>,
            },
            Slots3 {
                s0: &'a [F],
                s1: &'a [F],
                s2: &'a [F],
                p0: EF,
                p1: EF,
                p2: EF,
                r: EF,
                digit_lut: Box<[EF; 256]>,
            },
            General {
                slices: Vec<&'a [F]>,
                powers: &'a [EF],
                r: EF,
            },
        }
        impl<'a, F: PrimeField, EF: AbstractExtensionField<F>> LeafQKind<'a, F, EF> {
            #[inline(always)]
            fn eval_virtual_base(constant: F, terms: &[(F, &[F])], j: usize) -> F {
                let mut acc = constant;
                for &(coeff, sl) in terms {
                    if coeff == F::one() {
                        acc += sl[j];
                    } else if coeff == -F::one() {
                        acc -= sl[j];
                    } else {
                        acc += coeff * sl[j];
                    }
                }
                acc
            }

            #[inline(always)]
            fn small_coeffs(&self) -> (EF, EF, EF, EF, EF, EF) {
                match self {
                    LeafQKind::VirtualLinear { p0, r, .. } | LeafQKind::Slots1 { p0, r, .. } => {
                        (*r * *r, *r * *p0, *p0 * *p0, EF::zero(), EF::zero(), EF::zero())
                    }
                    LeafQKind::Slots2 { p0, p1, r, .. } => (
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

            /// Small-Value Sum-Check (`refs/2026-587.pdf`) pairwise leaf `(q0 + q1, q0 * q1)`
            /// with ZERO `EF*EF` multiplications for `Slots1`, `VirtualLinear`, and `Slots2`!
            #[inline(always)]
            fn eval_pair_sum_prod(
                &self,
                j0: usize,
                j1: usize,
                r2: EF,
                rp0: EF,
                p02: EF,
                rp1: EF,
                p0p1: EF,
                p12: EF,
            ) -> (EF, EF) {
                match self {
                    LeafQKind::VirtualLinear { constant, terms, p0, r, .. } => {
                        let x0 = Self::eval_virtual_base(*constant, terms, j0);
                        let x1 = Self::eval_virtual_base(*constant, terms, j1);
                        let xs = x0 + x1;
                        ((*r + *r) + *p0 * xs, r2 + rp0 * xs + p02 * (x0 * x1))
                    }
                    LeafQKind::Slots1 { s0, p0, r, .. } => {
                        let x0 = s0[j0];
                        let x1 = s0[j1];
                        let xs = x0 + x1;
                        ((*r + *r) + *p0 * xs, r2 + rp0 * xs + p02 * (x0 * x1))
                    }
                    LeafQKind::Slots2 { s0, s1, p0, p1, r, .. } => {
                        let x0 = s0[j0];
                        let x1 = s0[j1];
                        let b0 = s1[j0];
                        let b1 = s1[j1];
                        let xs = x0 + x1;
                        let mut sum = (*r + *r) + *p0 * xs;
                        let bs = b0 + b1;
                        if bs == F::one() {
                            sum += *p1;
                        } else if !bs.is_zero() {
                            sum += *p1 * bs;
                        }
                        let mut prod = r2 + rp0 * xs + p02 * (x0 * x1);
                        if !b0.is_zero() {
                            let t = rp1 + p0p1 * x1;
                            prod += if b0 == F::one() { t } else { t * b0 };
                        }
                        if !b1.is_zero() {
                            let t = rp1 + p0p1 * x0;
                            prod += if b1 == F::one() { t } else { t * b1 };
                        }
                        if !b0.is_zero() && !b1.is_zero() {
                            prod += if b0 == F::one() && b1 == F::one() {
                                p12
                            } else {
                                p12 * (b0 * b1)
                            };
                        }
                        (sum, prod)
                    }
                    _ => {
                        let q0 = self.eval_at(j0);
                        let q1 = self.eval_at(j1);
                        (q0 + q1, q0 * q1)
                    }
                }
            }

            #[inline(always)]
            fn eval_at(&self, j: usize) -> EF {
                match self {
                    LeafQKind::VirtualLinear { constant, terms, p0, r, z_lut } => {
                        let mut acc = *constant;
                        for &(coeff, sl) in terms {
                            if coeff == F::one() {
                                acc += sl[j];
                            } else if coeff == -F::one() {
                                acc -= sl[j];
                            } else {
                                acc += coeff * sl[j];
                            }
                        }
                        let v: u128 = acc.canonicalized().value().as_into();
                        if v < 2048 {
                            z_lut[v as usize]
                        } else {
                            *r + *p0 * acc
                        }
                    }
                    LeafQKind::Slots1 { s0, p0, r, digit_lut } => {
                        let d0: u128 = s0[j].value().as_into();
                        if d0 < 256 {
                            digit_lut[d0 as usize]
                        } else {
                            *r + *p0 * s0[j]
                        }
                    }
                    LeafQKind::Slots2 { s0, s1, p0, p1, r, digit_lut } => {
                        let d0: u128 = s0[j].value().as_into();
                        let b1: u128 = s1[j].value().as_into();
                        let mut acc = if d0 < 256 {
                            digit_lut[d0 as usize]
                        } else {
                            *r + *p0 * s0[j]
                        };
                        if b1 == 1 {
                            acc += *p1;
                        } else if b1 != 0 {
                            acc += *p1 * s1[j];
                        }
                        acc
                    }
                    LeafQKind::Slots3 { s0, s1, s2, p0, p1, p2, r, digit_lut } => {
                        let d0: u128 = s0[j].value().as_into();
                        let b1: u128 = s1[j].value().as_into();
                        let b2: u128 = s2[j].value().as_into();
                        let mut acc = if d0 < 256 {
                            digit_lut[d0 as usize]
                        } else {
                            *r + *p0 * s0[j]
                        };
                        if b1 == 1 {
                            acc += *p1;
                        } else if b1 != 0 {
                            acc += *p1 * s1[j];
                        }
                        if b2 == 1 {
                            acc += *p2;
                        } else if b2 != 0 {
                            acc += *p2 * s2[j];
                        }
                        acc
                    }
                    LeafQKind::General { slices, powers, r } => {
                        let mut acc = *r;
                        for (sl, &pw) in slices.iter().zip(*powers) {
                            acc += pw * sl[j];
                        }
                        acc
                    }
                }
            }
        }
        let leaf_q_oracles: Vec<LeafQKind<'_, F, EF>> = (0..count)
            .map(|ci| {
                let (req_idx, ref c) = challenges[ci];
                let powers = &c.powers;
                let r = c.r;
                if let Some(Some(vl)) = virtual_linear.get(req_idx) {
                    let p0 = powers[0];
                    let terms: Vec<(F, &[F])> = vl
                        .terms
                        .iter()
                        .map(|&(coeff, slot)| (coeff, witness[slot].values()))
                        .collect();
                    let mut z_lut = Box::new([EF::zero(); 2048]);
                    let mut cur = r;
                    for slot in z_lut.iter_mut() {
                        *slot = cur;
                        cur += p0;
                    }
                    return LeafQKind::VirtualLinear {
                        constant: vl.constant,
                        terms,
                        p0,
                        r,
                        z_lut,
                    };
                }
                let slots = &requests[req_idx].source_slots;
                let slices: Vec<&[F]> = slots.iter().map(|&s| witness[s].values()).collect();
                if !slots.is_empty() && slots.len() <= 3 {
                    let p0 = powers[0];
                    let mut digit_lut = Box::new([EF::zero(); 256]);
                    let mut cur = r;
                    for slot in digit_lut.iter_mut() {
                        *slot = cur;
                        cur += p0;
                    }
                    match slots.len() {
                        1 => LeafQKind::Slots1 {
                            s0: slices[0],
                            p0,
                            r,
                            digit_lut,
                        },
                        2 => LeafQKind::Slots2 {
                            s0: slices[0],
                            s1: slices[1],
                            p0,
                            p1: powers[1],
                            r,
                            digit_lut,
                        },
                        _ => LeafQKind::Slots3 {
                            s0: slices[0],
                            s1: slices[1],
                            s2: slices[2],
                            p0,
                            p1: powers[1],
                            p2: powers[2],
                            r,
                            digit_lut,
                        },
                    }
                } else {
                    LeafQKind::General { slices, powers, r }
                }
            })
            .collect();
        let build_leaf_q_one = |ci: usize| -> Vec<EF> {
            let lo = &leaf_q_oracles[ci];
            (0..leaf_len).map(|j| lo.eval_at(j)).collect()
        };

        let mut leaf_q: Vec<Vec<EF>> = if n == 1 {
            (0..count).into_par_iter().map(build_leaf_q_one).collect()
        } else {
            Vec::new()
        };

        let mut tree_p: Vec<Vec<Vec<EF>>> = vec![Vec::new(); n];
        let mut tree_q: Vec<Vec<Vec<EF>>> = vec![Vec::new(); n];
        let mut pad_p: Vec<Vec<EF>> = vec![Vec::new(); n + 1];
        let mut pad_q: Vec<Vec<EF>> = vec![Vec::new(); n + 1];
        pad_p[n] = vec![EF::one(); count];
        pad_q[n] = leaf_pad_q;

        if n >= 2 {
            if half_dup_active.is_some() {
                // Compact half-dup tree: stream `tree_p[n-1], tree_q[n-1]` directly from `leaf_q_oracles`!
                let next_pad_p: Vec<EF> = pad_q[n].iter().map(|&q| q + q).collect();
                let next_pad_q: Vec<EF> = pad_q[n].iter().map(|&q| q * q).collect();
                let (p_prev, q_prev): (Vec<Vec<EF>>, Vec<Vec<EF>>) = (0..count)
                    .into_par_iter()
                    .map(|ci| {
                        let lo = &leaf_q_oracles[ci];
                        let (r2, rp0, p02, rp1, p0p1, p12) = lo.small_coeffs();
                        let pq = pad_q[n][ci];
                        let active_k = leaf_len.div_ceil(2);
                        let full_pairs = leaf_len / 2;
                        let mut p_out = vec![EF::zero(); active_k];
                        let mut q_out = vec![EF::zero(); active_k];
                        for x in 0..full_pairs {
                            let (ps, qp) = lo.eval_pair_sum_prod(
                                2 * x,
                                2 * x + 1,
                                r2,
                                rp0,
                                p02,
                                rp1,
                                p0p1,
                                p12,
                            );
                            p_out[x] = ps;
                            q_out[x] = qp;
                        }
                        if active_k > full_pairs {
                            let q0 = lo.eval_at(2 * full_pairs);
                            p_out[full_pairs] = q0 + pq;
                            q_out[full_pairs] = q0 * pq;
                        }
                        (p_out, q_out)
                    })
                    .unzip();
                pad_p[n - 1] = next_pad_p;
                pad_q[n - 1] = next_pad_q;
                tree_p[n - 1] = p_prev;
                tree_q[n - 1] = q_prev;

                for layer in (1..n - 1).rev() {
                    let cp = &pad_p[layer + 1];
                    let cq = &pad_q[layer + 1];
                    let next_pp: Vec<EF> = cp
                        .iter()
                        .zip(cq)
                        .map(|(&p, &q)| {
                            let pq = p * q;
                            pq + pq
                        })
                        .collect();
                    let next_pq: Vec<EF> = cq.iter().map(|&q| q * q).collect();
                    let (p_cur, q_cur): (Vec<Vec<EF>>, Vec<Vec<EF>>) = (0..count)
                        .into_par_iter()
                        .map(|ci| {
                            let pc = &tree_p[layer + 1][ci];
                            let qc = &tree_q[layer + 1][ci];
                            let pp = cp[ci];
                            let pq = cq[ci];
                            let active_k = pc.len().div_ceil(2);
                            let full_pairs = pc.len() / 2;
                            let mut p_out = vec![EF::zero(); active_k];
                            let mut q_out = vec![EF::zero(); active_k];
                            for x in 0..full_pairs {
                                let p0 = pc[2 * x];
                                let p1 = pc[2 * x + 1];
                                let q0 = qc[2 * x];
                                let q1 = qc[2 * x + 1];
                                p_out[x] = p0 * q1 + p1 * q0;
                                q_out[x] = q0 * q1;
                            }
                            if active_k > full_pairs {
                                let p0 = pc[2 * full_pairs];
                                let q0 = qc[2 * full_pairs];
                                p_out[full_pairs] = p0 * pq + pp * q0;
                                q_out[full_pairs] = q0 * pq;
                            }
                            (p_out, q_out)
                        })
                        .unzip();
                    pad_p[layer] = next_pp;
                    pad_q[layer] = next_pq;
                    tree_p[layer] = p_cur;
                    tree_q[layer] = q_cur;
                }
            } else {
                let half = 1usize << (n - 1);
                let (p_prev, q_prev): (Vec<Vec<EF>>, Vec<Vec<EF>>) = challenges
                    .par_iter()
                    .enumerate()
                    .map(|(ci, (req_idx, _))| {
                        let logical_len = requests[*req_idx].config.logical_len();
                        let qn = build_leaf_q_one(ci);
                        let mut p_out = vec![EF::zero(); half];
                        let mut q_out = vec![EF::zero(); half];
                        for x in 0..half {
                            let q0 = qn[2 * x];
                            let q1 = qn[2 * x + 1];
                            q_out[x] = q0 * q1;
                            let idx0 = 2 * x;
                            let idx1 = idx0 + 1;
                            if idx1 < logical_len {
                                p_out[x] = q1 + q0;
                            } else if idx0 < logical_len {
                                p_out[x] = q1;
                            }
                        }
                        (p_out, q_out)
                    })
                    .unzip();
                tree_p[n - 1] = p_prev;
                tree_q[n - 1] = q_prev;

                for layer in (1..n - 1).rev() {
                    let cur_len = 1usize << layer;
                    let (p_cur, q_cur): (Vec<Vec<EF>>, Vec<Vec<EF>>) = (0..count)
                        .into_par_iter()
                        .map(|ci| {
                            let pc = &tree_p[layer + 1][ci];
                            let qc = &tree_q[layer + 1][ci];
                            let mut p_out = vec![EF::zero(); cur_len];
                            let mut q_out = vec![EF::zero(); cur_len];
                            for x in 0..cur_len {
                                let p0 = pc[2 * x];
                                let p1 = pc[2 * x + 1];
                                let q0 = qc[2 * x];
                                let q1 = qc[2 * x + 1];
                                p_out[x] = p0 * q1 + p1 * q0;
                                q_out[x] = q0 * q1;
                            }
                            (p_out, q_out)
                        })
                        .unzip();
                    tree_p[layer] = p_cur;
                    tree_q[layer] = q_cur;
                }
            }
        }
        statistics.preparation += prep_timer.elapsed();

        let timer = std::time::Instant::now();
        let top_evals: Vec<[EF; 4]> = if n == 1 {
            challenges
                .iter()
                .enumerate()
                .map(|(ci, (req_idx, _))| {
                    let logical_len = requests[*req_idx].config.logical_len();
                    let p0 = if 0 < logical_len { EF::one() } else { EF::zero() };
                    let p1 = if 1 < logical_len { EF::one() } else { EF::zero() };
                    [p0, p1, leaf_q[ci][0], leaf_q[ci][1]]
                })
                .collect()
        } else if half_dup_active.is_some() {
            (0..count)
                .map(|ci| {
                    let p0 = tree_p[1][ci][0];
                    let q0 = tree_q[1][ci][0];
                    [p0, p0, q0, q0]
                })
                .collect()
        } else {
            (0..count)
                .map(|ci| {
                    [
                        tree_p[1][ci][0],
                        tree_p[1][ci][1],
                        tree_q[1][ci][0],
                        tree_q[1][ci][1],
                    ]
                })
                .collect()
        };

        for (ci, (req_idx, c)) in challenges.iter().enumerate() {
            let [p0, p1, q0, q1] = top_evals[ci];
            let denom = q0 * q1;
            let numer = p0 * q1 + p1 * q0;
            let expected_sum = table_sum::<F, EF>(c, &raw_multiplicities[*req_idx]);
            if denom == EF::zero() || numer != expected_sum * denom {
                return Err(error("committed gkr top projective fraction sum mismatch"));
            }
        }
        let (mu0, zk_rho) = hooks.on_top(child, &top_evals)?;
        let one_minus_mu0 = EF::one() - mu0;
        let mut cur_r: Vec<EF> = vec![mu0];
        let mut cur_p_claims: Vec<EF> = top_evals
            .iter()
            .map(|&[p0, p1, _, _]| one_minus_mu0 * p0 + mu0 * p1)
            .collect();
        let mut cur_q_claims: Vec<EF> = top_evals
            .iter()
            .map(|&[_, _, q0, q1]| one_minus_mu0 * q0 + mu0 * q1)
            .collect();

        let req_logical_lens: Vec<usize> = challenges
            .iter()
            .map(|(req_idx, _)| requests[*req_idx].config.logical_len())
            .collect();

        let mut layers = Vec::with_capacity(n.saturating_sub(1));
        let mut all_rhos: Vec<Vec<EF>> = Vec::with_capacity(n.saturating_sub(1));
        let is_half_dup = half_dup_active.is_some();

        for layer in 1..n {
            if layer + 1 == n && !is_half_dup && leaf_q.is_empty() {
                // Small non-half-dup fallback (Key Switch): materialize `leaf_q` once.
                leaf_q = (0..count).into_par_iter().map(build_leaf_q_one).collect();
            }
            let batch_alpha: EF = child.get_challenge(b"LogUp-GKR layer batch alpha");
            let fold_alpha = !batch_alpha.is_zero();
            let mut alpha_p = Vec::with_capacity(count);
            let mut alpha_q = Vec::with_capacity(count);
            let mut cur_a = EF::one();
            let mut claim = EF::zero();
            for ci in 0..count {
                alpha_p.push(cur_a);
                claim += cur_a * cur_p_claims[ci];
                cur_a *= batch_alpha;
                alpha_q.push(cur_a);
                claim += cur_a * cur_q_claims[ci];
                cur_a *= batch_alpha;
            }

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

            let mk = &masks[layer - 1];
            let mut mask_prefix = mk.c0;
            let mut mask_suffix = mk
                .terms
                .iter()
                .fold(EF::zero(), |acc, &[a, b, d]| acc + a + b + d);
            let mut masked_claim = claim + zk_rho * mk.hypercube_sum();

            let child_evals: Vec<[EF; 4]> = if main_rounds == 0 {
                // `is_half_dup && layer == 1`: second half equals first half (`dp = dq = 0`).
                let r_j0 = cur_r[0];
                let l0_0 = eq_prefix * (EF::one() - r_j0);
                let l1_at_1_0 = eq_prefix * r_j0;
                let l1_0 = l1_at_1_0 - l0_0;
                let mut a0_0 = EF::zero();
                let mut evals = Vec::with_capacity(count);
                for ci in 0..count {
                    let (p0, p1, q0, q1) = if layer + 1 == n {
                        let qv = &leaf_q[ci];
                        let pq = pad_q[n][ci];
                        (
                            EF::one(),
                            EF::one(),
                            qv.first().copied().unwrap_or(pq),
                            qv.get(1).copied().unwrap_or(pq),
                        )
                    } else {
                        let pv = &tree_p[layer + 1][ci];
                        let qv = &tree_q[layer + 1][ci];
                        let pp = pad_p[layer + 1][ci];
                        let pq = pad_q[layer + 1][ci];
                        (
                            pv.first().copied().unwrap_or(pp),
                            pv.get(1).copied().unwrap_or(pp),
                            qv.first().copied().unwrap_or(pq),
                            qv.get(1).copied().unwrap_or(pq),
                        )
                    };
                    a0_0 += alpha_p[ci] * (p0 * q1 + q0 * (p1 + batch_alpha * q1));
                    evals.push([p0, p1, q0, q1]);
                }
                let poly0 = CubicPoly {
                    c0: l0_0 * a0_0,
                    c1: l1_0 * a0_0,
                    c2: EF::zero(),
                    c3: EF::zero(),
                };
                debug_assert_eq!(poly0.boolean_sum(), claim);
                let [ma, mb, md] = mk.terms[0];
                mask_suffix -= ma + mb + md;
                let mp = mk.round_poly(0, mask_prefix, mask_suffix);
                let emitted0 = CubicPoly {
                    c0: poly0.c0 + zk_rho * mp.c0,
                    c1: poly0.c1 + zk_rho * mp.c1,
                    c2: poly0.c2 + zk_rho * mp.c2,
                    c3: poly0.c3 + zk_rho * mp.c3,
                };
                debug_assert_eq!(emitted0.boolean_sum(), masked_claim);
                child.append_message(
                    b"LogUp-GKR sumcheck poly v1",
                    &(layer as u64, 0u64, &emitted0),
                );
                let rho0: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                let _ = poly0.eval(rho0);
                let _ = emitted0.eval(rho0);
                sumcheck.push(emitted0);
                rhos.push(rho0);
                evals
            } else if is_half_dup {
                // Compact half-dup + constant-padding LogUp-GKR sumcheck!
                let half0 = 1usize << (main_rounds - 1);
                let tail_eq0 = &eq_tables[main_rounds - 1];
                let r_j0 = cur_r[0];
                let l0_0 = eq_prefix * (EF::one() - r_j0);
                let l1_at_1_0 = eq_prefix * r_j0;
                let need_g1_0 = l1_at_1_0.is_zero();
                let is_leaf = layer + 1 == n;
                let cp_pads = &pad_p[layer + 1];
                let cq_pads = &pad_q[layer + 1];

                let active_b0_per_ci: Vec<usize> = (0..count)
                    .map(|ci| {
                        let len = if is_leaf {
                            leaf_len
                        } else {
                            tree_q[layer + 1][ci].len()
                        };
                        len.div_ceil(4).min(half0)
                    })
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
                let num_chunks0 = max_active_b0.div_ceil(chunk_b).max(1);
                let eval_ci_r0 = |ci: usize, start: usize, end: usize| -> (EF, EF, EF) {
                    let active_b0 = active_b0_per_ci[ci];
                    let end_clamped = end.min(active_b0);
                    if start >= end_clamped {
                        return (EF::zero(), EF::zero(), EF::zero());
                    }
                    let ap = alpha_p[ci];
                    let aq = alpha_q[ci];
                    if is_leaf {
                        let lo = &leaf_q_oracles[ci];
                        let pq = cq_pads[ci];
                        let full_b0 = (leaf_len / 4).min(end_clamped);
                        let mut sp0 = EF::zero();
                        let mut sq0 = EF::zero();
                        let mut sp1 = EF::zero();
                        let mut sq1 = EF::zero();
                        let mut sqinf = EF::zero();
                        let parent_pq = if layer < tree_p.len()
                            && ci < tree_p[layer].len()
                            && ci < tree_q[layer].len()
                        {
                            Some((tree_p[layer][ci].as_slice(), tree_q[layer][ci].as_slice()))
                        } else {
                            None
                        };
                        if start < full_b0 {
                            if let Some((pp_v, pq_v)) = parent_pq {
                                for b in start..full_b0 {
                                    let w = tail_eq0[b];
                                    sp0 += w * pp_v[2 * b];
                                    sq0 += w * pq_v[2 * b];
                                    if need_g1_0 {
                                        sp1 += w * pp_v[2 * b + 1];
                                        sq1 += w * pq_v[2 * b + 1];
                                    }
                                }
                                match lo {
                                    LeafQKind::Slots1 { s0: sl0, p0, .. } => {
                                        let mut acc00 = EF::zero();
                                        for b in start..full_b0 {
                                            let base = 4 * b;
                                            let dx0 = sl0[base + 2] - sl0[base];
                                            let dx1 = sl0[base + 3] - sl0[base + 1];
                                            if !dx0.is_zero() && !dx1.is_zero() {
                                                acc00 += tail_eq0[b] * (dx0 * dx1);
                                            }
                                        }
                                        sqinf += (*p0 * *p0) * acc00;
                                    }
                                    LeafQKind::VirtualLinear { constant, terms, p0, .. } => {
                                        let mut acc00 = EF::zero();
                                        for b in start..full_b0 {
                                            let base = 4 * b;
                                            let dx0 = LeafQKind::<F, EF>::eval_virtual_base(
                                                *constant,
                                                terms,
                                                base + 2,
                                            ) - LeafQKind::<F, EF>::eval_virtual_base(
                                                *constant,
                                                terms,
                                                base,
                                            );
                                            let dx1 = LeafQKind::<F, EF>::eval_virtual_base(
                                                *constant,
                                                terms,
                                                base + 3,
                                            ) - LeafQKind::<F, EF>::eval_virtual_base(
                                                *constant,
                                                terms,
                                                base + 1,
                                            );
                                            if !dx0.is_zero() && !dx1.is_zero() {
                                                acc00 += tail_eq0[b] * (dx0 * dx1);
                                            }
                                        }
                                        sqinf += (*p0 * *p0) * acc00;
                                    }
                                    LeafQKind::Slots2 { s0: sl0, s1: sl1, p0, p1, .. } => {
                                        let mut acc00 = EF::zero();
                                        let mut acc01 = EF::zero();
                                        let mut acc11 = EF::zero();
                                        for b in start..full_b0 {
                                            let base = 4 * b;
                                            let w = tail_eq0[b];
                                            let dx0 = sl0[base + 2] - sl0[base];
                                            let dx1 = sl0[base + 3] - sl0[base + 1];
                                            let db0 = sl1[base + 2] - sl1[base];
                                            let db1 = sl1[base + 3] - sl1[base + 1];
                                            if !dx0.is_zero() && !dx1.is_zero() {
                                                acc00 += w * (dx0 * dx1);
                                            }
                                            let cross = dx0 * db1 + db0 * dx1;
                                            if !cross.is_zero() {
                                                acc01 += w * cross;
                                            }
                                            if !db0.is_zero() && !db1.is_zero() {
                                                acc11 += w * (db0 * db1);
                                            }
                                        }
                                        sqinf += (*p0 * *p0) * acc00
                                            + (*p0 * *p1) * acc01
                                            + (*p1 * *p1) * acc11;
                                    }
                                    _ => {
                                        for b in start..full_b0 {
                                            let base = 4 * b;
                                            let dq0 = lo.eval_at(base + 2) - lo.eval_at(base);
                                            let dq1 = lo.eval_at(base + 3) - lo.eval_at(base + 1);
                                            sqinf += tail_eq0[b] * (dq0 * dq1);
                                        }
                                    }
                                }
                            } else {
                                for b in start..full_b0 {
                                    let w = tail_eq0[b];
                                    let base = 4 * b;
                                    let q0_0 = lo.eval_at(base);
                                    let q1_0 = lo.eval_at(base + 1);
                                    let q0_1 = lo.eval_at(base + 2);
                                    let q1_1 = lo.eval_at(base + 3);
                                    let dq0 = q0_1 - q0_0;
                                    let dq1 = q1_1 - q1_0;
                                    sp0 += w * (q1_0 + q0_0);
                                    sq0 += w * (q0_0 * q1_0);
                                    sqinf += w * (dq0 * dq1);
                                    if need_g1_0 {
                                        sp1 += w * (q1_1 + q0_1);
                                        sq1 += w * (q0_1 * q1_1);
                                    }
                                }
                            }
                        }
                        for b in start.max(full_b0)..end_clamped {
                            let w = tail_eq0[b];
                            let get_q = |idx: usize| if idx < leaf_len { lo.eval_at(idx) } else { pq };
                            let q0_0 = get_q(4 * b);
                            let q1_0 = get_q(4 * b + 1);
                            let q0_1 = get_q(4 * b + 2);
                            let q1_1 = get_q(4 * b + 3);
                            let dq0 = q0_1 - q0_0;
                            let dq1 = q1_1 - q1_0;
                            sp0 += w * (q1_0 + q0_0);
                            sq0 += w * (q0_0 * q1_0);
                            sqinf += w * (dq0 * dq1);
                            if need_g1_0 {
                                sp1 += w * (q1_1 + q0_1);
                                sq1 += w * (q0_1 * q1_1);
                            }
                        }
                        (
                            ap * sp0 + aq * sq0,
                            if need_g1_0 { ap * sp1 + aq * sq1 } else { EF::zero() },
                            aq * sqinf,
                        )
                    } else {
                        let pc = &tree_p[layer + 1][ci];
                        let qc = &tree_q[layer + 1][ci];
                        let pp = cp_pads[ci];
                        let pq = cq_pads[ci];
                        let full_b0 = (qc.len() / 4).min(end_clamped);
                        let mut s0 = EF::zero();
                        let mut s1 = EF::zero();
                        let mut sinf = EF::zero();
                        let parent_pq = if layer < tree_p.len()
                            && ci < tree_p[layer].len()
                            && ci < tree_q[layer].len()
                        {
                            Some((tree_p[layer][ci].as_slice(), tree_q[layer][ci].as_slice()))
                        } else {
                            None
                        };
                        if start < full_b0 {
                            if let Some((pp_v, pq_v)) = parent_pq {
                                if !need_g1_0 {
                                    let (sp0, sq0, b_sinf) =
                                        EF::logup_gkr_internal_round0_with_parent_chunk(
                                            &tail_eq0[start..full_b0],
                                            &pp_v[2 * start..2 * full_b0],
                                            &pq_v[2 * start..2 * full_b0],
                                            &pc[4 * start..4 * full_b0],
                                            &qc[4 * start..4 * full_b0],
                                            batch_alpha,
                                        );
                                    s0 += sp0 + batch_alpha * sq0;
                                    sinf += b_sinf;
                                } else {
                                    let mut sp0 = EF::zero();
                                    let mut sq0 = EF::zero();
                                    let mut sp1 = EF::zero();
                                    let mut sq1 = EF::zero();
                                    for b in start..full_b0 {
                                        let w = tail_eq0[b];
                                        let base = 4 * b;
                                        sp0 += w * pp_v[2 * b];
                                        sq0 += w * pq_v[2 * b];
                                        let dp0 = pc[base + 2] - pc[base];
                                        let dp1 = pc[base + 3] - pc[base + 1];
                                        let dq0 = qc[base + 2] - qc[base];
                                        let dq1 = qc[base + 3] - qc[base + 1];
                                        sinf += w * (dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1));
                                        sp1 += w * pp_v[2 * b + 1];
                                        sq1 += w * pq_v[2 * b + 1];
                                    }
                                    s0 += sp0 + batch_alpha * sq0;
                                    s1 += sp1 + batch_alpha * sq1;
                                }
                            } else if !need_g1_0 {
                                let (b_s0, b_sinf) = EF::logup_gkr_internal_round0_chunk(
                                    &tail_eq0[start..full_b0],
                                    &pc[4 * start..4 * full_b0],
                                    &qc[4 * start..4 * full_b0],
                                    batch_alpha,
                                );
                                s0 += b_s0;
                                sinf += b_sinf;
                            } else {
                                for b in start..full_b0 {
                                    let w = tail_eq0[b];
                                    let base = 4 * b;
                                    let p0_0 = pc[base];
                                    let p1_0 = pc[base + 1];
                                    let p0_1 = pc[base + 2];
                                    let p1_1 = pc[base + 3];
                                    let q0_0 = qc[base];
                                    let q1_0 = qc[base + 1];
                                    let q0_1 = qc[base + 2];
                                    let q1_1 = qc[base + 3];
                                    let dp0 = p0_1 - p0_0;
                                    let dp1 = p1_1 - p1_0;
                                    let dq0 = q0_1 - q0_0;
                                    let dq1 = q1_1 - q1_0;
                                    s0 += w * (p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0));
                                    sinf += w * (dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1));
                                    s1 += w * (p0_1 * q1_1 + q0_1 * (p1_1 + batch_alpha * q1_1));
                                }
                            }
                        }
                        for b in start.max(full_b0)..end_clamped {
                            let w = tail_eq0[b];
                            let get_p = |idx: usize| if idx < pc.len() { pc[idx] } else { pp };
                            let get_q = |idx: usize| if idx < qc.len() { qc[idx] } else { pq };
                            let p0_0 = get_p(4 * b);
                            let p1_0 = get_p(4 * b + 1);
                            let p0_1 = get_p(4 * b + 2);
                            let p1_1 = get_p(4 * b + 3);
                            let q0_0 = get_q(4 * b);
                            let q1_0 = get_q(4 * b + 1);
                            let q0_1 = get_q(4 * b + 2);
                            let q1_1 = get_q(4 * b + 3);
                            let dp0 = p0_1 - p0_0;
                            let dp1 = p1_1 - p1_0;
                            let dq0 = q0_1 - q0_0;
                            let dq1 = q1_1 - q1_0;
                            s0 += w * (p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0));
                            sinf += w * (dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1));
                            if need_g1_0 {
                                s1 += w * (p0_1 * q1_1 + q0_1 * (p1_1 + batch_alpha * q1_1));
                            }
                        }
                        (
                            ap * s0,
                            if need_g1_0 { ap * s1 } else { EF::zero() },
                            ap * sinf,
                        )
                    }
                };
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

                for ci in 0..count {
                    let b0 = active_b0_per_ci[ci];
                    if b0 < half0 {
                        let eq_sum = shared_pad_eq_sum0.unwrap_or_else(|| {
                            tail_eq0[b0..half0]
                                .iter()
                                .copied()
                                .fold(EF::zero(), |a, b| a + b)
                        });
                        let pp = cp_pads[ci];
                        let pq = cq_pads[ci];
                        let pad_val = pp * pq + pq * (pp + batch_alpha * pq);
                        let contrib = alpha_p[ci] * pad_val * eq_sum;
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
                let [ma, mb, md] = mk.terms[0];
                mask_suffix -= ma + mb + md;
                let mp = mk.round_poly(0, mask_prefix, mask_suffix);
                let emitted0 = CubicPoly {
                    c0: poly0.c0 + zk_rho * mp.c0,
                    c1: poly0.c1 + zk_rho * mp.c1,
                    c2: poly0.c2 + zk_rho * mp.c2,
                    c3: poly0.c3 + zk_rho * mp.c3,
                };
                debug_assert_eq!(emitted0.boolean_sum(), masked_claim);
                child.append_message(
                    b"LogUp-GKR sumcheck poly v1",
                    &(layer as u64, 0u64, &emitted0),
                );
                let rho0: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                claim = poly0.eval(rho0);
                masked_claim = emitted0.eval(rho0);
                mask_prefix += rho0 * (ma + rho0 * (mb + rho0 * md));
                eq_prefix *= eq_scalar(r_j0, rho0);
                sumcheck.push(emitted0);
                rhos.push(rho0);

                // Fold round 0 into compact working buffers:
                // - On leaf layer (`scale_leaf`): fold `alpha_q[ci]` into `q0_vecs` so rounds `1..`
                //   run a `b`-outer loop with ONLY 2 `EF*EF` muls per `(ci, b)` (vs 5)!
                // - On interior layers (`scale_interior`): fold `alpha_p[ci]` into `(p0, q0)` AND
                //   pre-fold `p1_tilde = p1 + batch_alpha * q1` so rounds `1..` drop `6 -> 4` muls!
                let scale_leaf = is_leaf && fold_alpha && !batch_alpha.is_zero();
                let scale_interior = !is_leaf && fold_alpha;
                let inv_ba = if scale_leaf { batch_alpha.inv() } else { EF::zero() };
                let p0_pads: Vec<EF> = (0..count)
                    .map(|ci| if scale_interior { alpha_p[ci] * cp_pads[ci] } else { cp_pads[ci] })
                    .collect();
                let p1_pads: Vec<EF> = (0..count)
                    .map(|ci| {
                        if scale_interior {
                            cp_pads[ci] + batch_alpha * cq_pads[ci]
                        } else {
                            cp_pads[ci]
                        }
                    })
                    .collect();
                let q0_pads: Vec<EF> = (0..count)
                    .map(|ci| {
                        if scale_interior {
                            alpha_p[ci] * cq_pads[ci]
                        } else if scale_leaf {
                            alpha_q[ci] * cq_pads[ci]
                        } else {
                            cq_pads[ci]
                        }
                    })
                    .collect();
                let (mut p0_vecs, mut p1_vecs, mut q0_vecs, mut q1_vecs): (
                    Vec<Vec<EF>>,
                    Vec<Vec<EF>>,
                    Vec<Vec<EF>>,
                    Vec<Vec<EF>>,
                ) = if is_leaf {
                    let (q0s, q1s): (Vec<Vec<EF>>, Vec<Vec<EF>>) = (0..count)
                        .into_par_iter()
                        .map(|ci| {
                            let lo = &leaf_q_oracles[ci];
                            let pq = cq_pads[ci];
                            let q0_scale = if scale_leaf { alpha_q[ci] } else { EF::one() };
                            let active_b0 = active_b0_per_ci[ci];
                            let full_b0 = (leaf_len / 4).min(active_b0);
                            let mut q0_out = vec![EF::zero(); active_b0];
                            let mut q1_out = vec![EF::zero(); active_b0];
                            match lo {
                                LeafQKind::Slots1 { s0: sl0, p0, r, .. } => {
                                    let a_r = q0_scale * *r;
                                    let a_p0 = q0_scale * *p0;
                                    let a_rho_p0 = a_p0 * rho0;
                                    let rho_p0 = *p0 * rho0;
                                    let mut a_lut = [EF::zero(); 256];
                                    let mut cur = a_r;
                                    for slot in &mut a_lut {
                                        *slot = cur;
                                        cur += a_p0;
                                    }
                                    for b in 0..full_b0 {
                                        let base = 4 * b;
                                        let x0 = sl0[base];
                                        let x1 = sl0[base + 1];
                                        let x2 = sl0[base + 2];
                                        let x3 = sl0[base + 3];
                                        let d0: u128 = x0.value().as_into();
                                        let a0s = if d0 < 256 {
                                            a_lut[d0 as usize]
                                        } else {
                                            a_r + a_p0 * x0
                                        };
                                        let dx0 = x2 - x0;
                                        q0_out[b] = if dx0.is_zero() {
                                            a0s
                                        } else {
                                            a0s + a_rho_p0 * dx0
                                        };
                                        let b0s = lo.eval_at(base + 1);
                                        let dx1 = x3 - x1;
                                        q1_out[b] = if dx1.is_zero() {
                                            b0s
                                        } else {
                                            b0s + rho_p0 * dx1
                                        };
                                    }
                                }
                                LeafQKind::Slots2 { s0: sl0, s1: sl1, p0, p1, r, .. } => {
                                    let a_r = q0_scale * *r;
                                    let a_p0 = q0_scale * *p0;
                                    let a_p1 = q0_scale * *p1;
                                    let a_rho_p0 = a_p0 * rho0;
                                    let a_rho_p1 = a_p1 * rho0;
                                    let rho_p0 = *p0 * rho0;
                                    let rho_p1 = *p1 * rho0;
                                    let mut a_lut = [EF::zero(); 256];
                                    let mut cur = a_r;
                                    for slot in &mut a_lut {
                                        *slot = cur;
                                        cur += a_p0;
                                    }
                                    for b in 0..full_b0 {
                                        let base = 4 * b;
                                        let x0 = sl0[base];
                                        let x1 = sl0[base + 1];
                                        let x2 = sl0[base + 2];
                                        let x3 = sl0[base + 3];
                                        let f0 = sl1[base];
                                        let f1 = sl1[base + 1];
                                        let f2 = sl1[base + 2];
                                        let f3 = sl1[base + 3];
                                        let d0: u128 = x0.value().as_into();
                                        let mut a0s = if d0 < 256 {
                                            a_lut[d0 as usize]
                                        } else {
                                            a_r + a_p0 * x0
                                        };
                                        if f0 == F::one() {
                                            a0s += a_p1;
                                        } else if !f0.is_zero() {
                                            a0s += a_p1 * f0;
                                        }
                                        let dx0 = x2 - x0;
                                        if !dx0.is_zero() {
                                            a0s += a_rho_p0 * dx0;
                                        }
                                        let df0 = f2 - f0;
                                        if df0 == F::one() {
                                            a0s += a_rho_p1;
                                        } else if df0 == -F::one() {
                                            a0s -= a_rho_p1;
                                        } else if !df0.is_zero() {
                                            a0s += a_rho_p1 * df0;
                                        }
                                        q0_out[b] = a0s;

                                        let mut b0s = lo.eval_at(base + 1);
                                        let dx1 = x3 - x1;
                                        if !dx1.is_zero() {
                                            b0s += rho_p0 * dx1;
                                        }
                                        let df1 = f3 - f1;
                                        if df1 == F::one() {
                                            b0s += rho_p1;
                                        } else if df1 == -F::one() {
                                            b0s -= rho_p1;
                                        } else if !df1.is_zero() {
                                            b0s += rho_p1 * df1;
                                        }
                                        q1_out[b] = b0s;
                                    }
                                }
                                _ => {
                                    for b in 0..full_b0 {
                                        let a0 = lo.eval_at(4 * b);
                                        let b0 = lo.eval_at(4 * b + 1);
                                        let a1 = lo.eval_at(4 * b + 2);
                                        let b1 = lo.eval_at(4 * b + 3);
                                        q0_out[b] = q0_scale * (a0 + rho0 * (a1 - a0));
                                        q1_out[b] = b0 + rho0 * (b1 - b0);
                                    }
                                }
                            }
                            for b in full_b0..active_b0 {
                                let get_q = |idx: usize| if idx < leaf_len { lo.eval_at(idx) } else { pq };
                                let a0 = get_q(4 * b);
                                let b0 = get_q(4 * b + 1);
                                let a1 = get_q(4 * b + 2);
                                let b1 = get_q(4 * b + 3);
                                q0_out[b] = q0_scale * (a0 + rho0 * (a1 - a0));
                                q1_out[b] = b0 + rho0 * (b1 - b0);
                            }
                            (q0_out, q1_out)
                        })
                        .unzip();
                    (Vec::new(), Vec::new(), q0s, q1s)
                } else {
                    let folded: Vec<(Vec<EF>, Vec<EF>, Vec<EF>, Vec<EF>)> = (0..count)
                        .into_par_iter()
                        .map(|ci| {
                            let pc = &tree_p[layer + 1][ci];
                            let qc = &tree_q[layer + 1][ci];
                            let pp = cp_pads[ci];
                            let pq = cq_pads[ci];
                            let ap = if scale_interior { alpha_p[ci] } else { EF::one() };
                            let active_b0 = active_b0_per_ci[ci];
                            let full_b0 = (qc.len() / 4).min(active_b0);
                            let mut p0_out = vec![EF::zero(); active_b0];
                            let mut p1_out = vec![EF::zero(); active_b0];
                            let mut q0_out = vec![EF::zero(); active_b0];
                            let mut q1_out = vec![EF::zero(); active_b0];
                            for b in 0..full_b0 {
                                let pa0 = pc[4 * b];
                                let pb0 = pc[4 * b + 1];
                                let pa1 = pc[4 * b + 2];
                                let pb1 = pc[4 * b + 3];
                                let qa0 = qc[4 * b];
                                let qb0 = qc[4 * b + 1];
                                let qa1 = qc[4 * b + 2];
                                let qb1 = qc[4 * b + 3];
                                let q1_f = qb0 + rho0 * (qb1 - qb0);
                                let p1_f = pb0 + rho0 * (pb1 - pb0);
                                p0_out[b] = ap * (pa0 + rho0 * (pa1 - pa0));
                                p1_out[b] = if scale_interior { p1_f + batch_alpha * q1_f } else { p1_f };
                                q0_out[b] = ap * (qa0 + rho0 * (qa1 - qa0));
                                q1_out[b] = q1_f;
                            }
                            for b in full_b0..active_b0 {
                                let get_p = |idx: usize| if idx < pc.len() { pc[idx] } else { pp };
                                let get_q = |idx: usize| if idx < qc.len() { qc[idx] } else { pq };
                                let pa0 = get_p(4 * b);
                                let pb0 = get_p(4 * b + 1);
                                let pa1 = get_p(4 * b + 2);
                                let pb1 = get_p(4 * b + 3);
                                let qa0 = get_q(4 * b);
                                let qb0 = get_q(4 * b + 1);
                                let qa1 = get_q(4 * b + 2);
                                let qb1 = get_q(4 * b + 3);
                                let q1_f = qb0 + rho0 * (qb1 - qb0);
                                let p1_f = pb0 + rho0 * (pb1 - pb0);
                                p0_out[b] = ap * (pa0 + rho0 * (pa1 - pa0));
                                p1_out[b] = if scale_interior { p1_f + batch_alpha * q1_f } else { p1_f };
                                q0_out[b] = ap * (qa0 + rho0 * (qa1 - qa0));
                                q1_out[b] = q1_f;
                            }
                            (p0_out, p1_out, q0_out, q1_out)
                        })
                        .collect();
                    let mut p0s = Vec::with_capacity(count);
                    let mut p1s = Vec::with_capacity(count);
                    let mut q0s = Vec::with_capacity(count);
                    let mut q1s = Vec::with_capacity(count);
                    for (a, b, c, d) in folded {
                        p0s.push(a);
                        p1s.push(b);
                        q0s.push(c);
                        q1s.push(d);
                    }
                    (p0s, p1s, q0s, q1s)
                };

                for round in 1..main_rounds {
                    let half = 1usize << (main_rounds - 1 - round);
                    let tail_eq = &eq_tables[main_rounds - 1 - round];
                    let r_j = cur_r[round];
                    let l0 = eq_prefix * (EF::one() - r_j);
                    let l1_at_1 = eq_prefix * r_j;
                    let need_g1 = l1_at_1.is_zero();

                    let active_b_per_ci: Vec<usize> = (0..count)
                        .map(|ci| q0_vecs[ci].len().div_ceil(2).min(half))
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

                    let (mut g0, mut g1_fallback, a2) = if scale_leaf && max_active_b > 0 {
                        // Tiled `b`-outer leaf loop: `q0_vecs[ci]` stores `u0 = alpha_q[ci] * q0`,
                        // cutting `5 -> 2` `EF*EF` muls per `(ci, b)` and 2 `w`-muls per `b`!
                        let min_full_b = (0..count)
                            .map(|ci| (q0_vecs[ci].len() / 2).min(active_b_per_ci[ci]))
                            .min()
                            .unwrap_or(0);
                        let tile_b = 512usize;
                        let num_tiles = max_active_b.div_ceil(tile_b);
                        let eval_tile = |tile_idx: usize| -> (EF, EF, EF) {
                            let start = tile_idx * tile_b;
                            let end = (start + tile_b).min(max_active_b);
                            let fast_end = end.min(min_full_b);
                            let mut s0 = EF::zero();
                            let mut s0_u = EF::zero();
                            let mut s1 = EF::zero();
                            let mut s1_u = EF::zero();
                            let mut sinf = EF::zero();
                            if !need_g1 && start < fast_end {
                                let u0_slices: Vec<&[EF]> = q0_vecs
                                    .iter()
                                    .map(|v| &v[2 * start..2 * fast_end])
                                    .collect();
                                let q1_slices: Vec<&[EF]> = q1_vecs
                                    .iter()
                                    .map(|v| &v[2 * start..2 * fast_end])
                                    .collect();
                                let (b_s0_u, b_s0, b_sinf) = EF::logup_gkr_scaled_leaf_tile(
                                    &tail_eq[start..fast_end],
                                    &alpha_p,
                                    &u0_slices,
                                    &q1_slices,
                                );
                                s0_u += b_s0_u;
                                s0 += b_s0;
                                sinf += b_sinf;
                            } else {
                                for b in start..fast_end {
                                    let w = tail_eq[b];
                                    let mut acc_u0 = EF::zero();
                                    let mut acc0 = EF::zero();
                                    let mut acc_u1 = EF::zero();
                                    let mut acc1 = EF::zero();
                                    let mut accinf = EF::zero();
                                    for ci in 0..count {
                                        let ap = alpha_p[ci];
                                        let u0v = &q0_vecs[ci];
                                        let q1v = &q1_vecs[ci];
                                        let u0_0 = u0v[2 * b];
                                        let u0_1 = u0v[2 * b + 1];
                                        let q1_0 = q1v[2 * b];
                                        let q1_1 = q1v[2 * b + 1];
                                        let du0 = u0_1 - u0_0;
                                        let dq1 = q1_1 - q1_0;
                                        acc_u0 += u0_0;
                                        acc0 += (ap + u0_0) * q1_0;
                                        accinf += du0 * dq1;
                                        if need_g1 {
                                            acc_u1 += u0_1;
                                            acc1 += (ap + u0_1) * q1_1;
                                        }
                                    }
                                    s0_u += w * acc_u0;
                                    s0 += w * acc0;
                                    sinf += w * accinf;
                                    if need_g1 {
                                        s1_u += w * acc_u1;
                                        s1 += w * acc1;
                                    }
                                }
                            }
                            for b in start.max(fast_end)..end {
                                let w = tail_eq[b];
                                let mut acc_u0 = EF::zero();
                                let mut acc0 = EF::zero();
                                let mut acc_u1 = EF::zero();
                                let mut acc1 = EF::zero();
                                let mut accinf = EF::zero();
                                for ci in 0..count {
                                    if b >= active_b_per_ci[ci] {
                                        continue;
                                    }
                                    let ap = alpha_p[ci];
                                    let u0v = &q0_vecs[ci];
                                    let q1v = &q1_vecs[ci];
                                    let pu0 = q0_pads[ci];
                                    let pq1 = cq_pads[ci];
                                    let u0_0 = if 2 * b < u0v.len() { u0v[2 * b] } else { pu0 };
                                    let u0_1 = if 2 * b + 1 < u0v.len() { u0v[2 * b + 1] } else { pu0 };
                                    let q1_0 = if 2 * b < q1v.len() { q1v[2 * b] } else { pq1 };
                                    let q1_1 = if 2 * b + 1 < q1v.len() { q1v[2 * b + 1] } else { pq1 };
                                    let du0 = u0_1 - u0_0;
                                    let dq1 = q1_1 - q1_0;
                                    acc_u0 += u0_0;
                                    acc0 += (ap + u0_0) * q1_0;
                                    accinf += du0 * dq1;
                                    if need_g1 {
                                        acc_u1 += u0_1;
                                        acc1 += (ap + u0_1) * q1_1;
                                    }
                                }
                                s0_u += w * acc_u0;
                                s0 += w * acc0;
                                sinf += w * accinf;
                                if need_g1 {
                                    s1_u += w * acc_u1;
                                    s1 += w * acc1;
                                }
                            }
                            (
                                inv_ba * s0_u + s0,
                                if need_g1 { inv_ba * s1_u + s1 } else { EF::zero() },
                                sinf,
                            )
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
                    } else if scale_interior && max_active_b > 0 {
                        // Tiled `b`-outer interior loop: `alpha_p[ci]` folded into `(p0, q0)` and
                        // `p1_vecs` stores `p1_tilde = p1 + batch_alpha * q1` -> `4` muls per `(ci, b)`!
                        let min_full_b = (0..count)
                            .map(|ci| (q0_vecs[ci].len() / 2).min(active_b_per_ci[ci]))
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
                            if !need_g1 && start < fast_end {
                                let p0_slices: Vec<&[EF]> = p0_vecs
                                    .iter()
                                    .map(|v| &v[2 * start..2 * fast_end])
                                    .collect();
                                let p1_slices: Vec<&[EF]> = p1_vecs
                                    .iter()
                                    .map(|v| &v[2 * start..2 * fast_end])
                                    .collect();
                                let q0_slices: Vec<&[EF]> = q0_vecs
                                    .iter()
                                    .map(|v| &v[2 * start..2 * fast_end])
                                    .collect();
                                let q1_slices: Vec<&[EF]> = q1_vecs
                                    .iter()
                                    .map(|v| &v[2 * start..2 * fast_end])
                                    .collect();
                                let (b_s0, b_sinf) = EF::logup_gkr_scaled_interior_tile(
                                    &tail_eq[start..fast_end],
                                    &p0_slices,
                                    &p1_slices,
                                    &q0_slices,
                                    &q1_slices,
                                );
                                s0 += b_s0;
                                sinf += b_sinf;
                            } else {
                                for b in start..fast_end {
                                    let w = tail_eq[b];
                                    let mut acc0 = EF::zero();
                                    let mut acc1 = EF::zero();
                                    let mut accinf = EF::zero();
                                    for ci in 0..count {
                                        let p0v = &p0_vecs[ci];
                                        let p1v = &p1_vecs[ci];
                                        let q0v = &q0_vecs[ci];
                                        let q1v = &q1_vecs[ci];
                                        let p0_0 = p0v[2 * b];
                                        let p0_1 = p0v[2 * b + 1];
                                        let p1_0 = p1v[2 * b];
                                        let p1_1 = p1v[2 * b + 1];
                                        let q0_0 = q0v[2 * b];
                                        let q0_1 = q0v[2 * b + 1];
                                        let q1_0 = q1v[2 * b];
                                        let q1_1 = q1v[2 * b + 1];
                                        let dp0 = p0_1 - p0_0;
                                        let dp1 = p1_1 - p1_0;
                                        let dq0 = q0_1 - q0_0;
                                        let dq1 = q1_1 - q1_0;
                                        acc0 += p0_0 * q1_0 + q0_0 * p1_0;
                                        accinf += dp0 * dq1 + dq0 * dp1;
                                        if need_g1 {
                                            acc1 += p0_1 * q1_1 + q0_1 * p1_1;
                                        }
                                    }
                                    s0 += w * acc0;
                                    sinf += w * accinf;
                                    if need_g1 {
                                        s1 += w * acc1;
                                    }
                                }
                            }
                            for b in start.max(fast_end)..end {
                                let w = tail_eq[b];
                                let mut acc0 = EF::zero();
                                let mut acc1 = EF::zero();
                                let mut accinf = EF::zero();
                                for ci in 0..count {
                                    if b >= active_b_per_ci[ci] {
                                        continue;
                                    }
                                    let p0v = &p0_vecs[ci];
                                    let p1v = &p1_vecs[ci];
                                    let q0v = &q0_vecs[ci];
                                    let q1v = &q1_vecs[ci];
                                    let pp0 = p0_pads[ci];
                                    let pp1 = p1_pads[ci];
                                    let pq0 = q0_pads[ci];
                                    let pq1 = cq_pads[ci];
                                    let p0_0 = if 2 * b < p0v.len() { p0v[2 * b] } else { pp0 };
                                    let p0_1 = if 2 * b + 1 < p0v.len() { p0v[2 * b + 1] } else { pp0 };
                                    let p1_0 = if 2 * b < p1v.len() { p1v[2 * b] } else { pp1 };
                                    let p1_1 = if 2 * b + 1 < p1v.len() { p1v[2 * b + 1] } else { pp1 };
                                    let q0_0 = if 2 * b < q0v.len() { q0v[2 * b] } else { pq0 };
                                    let q0_1 = if 2 * b + 1 < q0v.len() { q0v[2 * b + 1] } else { pq0 };
                                    let q1_0 = if 2 * b < q1v.len() { q1v[2 * b] } else { pq1 };
                                    let q1_1 = if 2 * b + 1 < q1v.len() { q1v[2 * b + 1] } else { pq1 };
                                    let dp0 = p0_1 - p0_0;
                                    let dp1 = p1_1 - p1_0;
                                    let dq0 = q0_1 - q0_0;
                                    let dq1 = q1_1 - q1_0;
                                    acc0 += p0_0 * q1_0 + q0_0 * p1_0;
                                    accinf += dp0 * dq1 + dq0 * dp1;
                                    if need_g1 {
                                        acc1 += p0_1 * q1_1 + q0_1 * p1_1;
                                    }
                                }
                                s0 += w * acc0;
                                sinf += w * accinf;
                                if need_g1 {
                                    s1 += w * acc1;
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
                            let active_b = active_b_per_ci[ci];
                            let end_clamped = end.min(active_b);
                            if start >= end_clamped {
                                return (EF::zero(), EF::zero(), EF::zero());
                            }
                            let ap = alpha_p[ci];
                            let aq = alpha_q[ci];
                            let q0v = &q0_vecs[ci];
                            let q1v = &q1_vecs[ci];
                            let pq = cq_pads[ci];
                            let full_b = (q0v.len() / 2).min(end_clamped);
                            if is_leaf {
                                let mut sp0 = EF::zero();
                                let mut sq0 = EF::zero();
                                let mut sp1 = EF::zero();
                                let mut sq1 = EF::zero();
                                let mut sqinf = EF::zero();
                                if start < full_b {
                                    for b in start..full_b {
                                        let w = tail_eq[b];
                                        let q0_0 = q0v[2 * b];
                                        let q0_1 = q0v[2 * b + 1];
                                        let q1_0 = q1v[2 * b];
                                        let q1_1 = q1v[2 * b + 1];
                                        let dq0 = q0_1 - q0_0;
                                        let dq1 = q1_1 - q1_0;
                                        sp0 += w * (q1_0 + q0_0);
                                        sq0 += w * (q0_0 * q1_0);
                                        sqinf += w * (dq0 * dq1);
                                        if need_g1 {
                                            sp1 += w * (q1_1 + q0_1);
                                            sq1 += w * (q0_1 * q1_1);
                                        }
                                    }
                                }
                                for b in start.max(full_b)..end_clamped {
                                    let w = tail_eq[b];
                                    let q0_0 = if 2 * b < q0v.len() { q0v[2 * b] } else { pq };
                                    let q0_1 = if 2 * b + 1 < q0v.len() { q0v[2 * b + 1] } else { pq };
                                    let q1_0 = if 2 * b < q1v.len() { q1v[2 * b] } else { pq };
                                    let q1_1 = if 2 * b + 1 < q1v.len() { q1v[2 * b + 1] } else { pq };
                                    let dq0 = q0_1 - q0_0;
                                    let dq1 = q1_1 - q1_0;
                                    sp0 += w * (q1_0 + q0_0);
                                    sq0 += w * (q0_0 * q1_0);
                                    sqinf += w * (dq0 * dq1);
                                    if need_g1 {
                                        sp1 += w * (q1_1 + q0_1);
                                        sq1 += w * (q0_1 * q1_1);
                                    }
                                }
                                (
                                    ap * sp0 + aq * sq0,
                                    if need_g1 { ap * sp1 + aq * sq1 } else { EF::zero() },
                                    aq * sqinf,
                                )
                            } else {
                                let p0v = &p0_vecs[ci];
                                let p1v = &p1_vecs[ci];
                                let pp = cp_pads[ci];
                                let mut s0 = EF::zero();
                                let mut s1 = EF::zero();
                                let mut sinf = EF::zero();
                                for b in start..end_clamped {
                                    let w = tail_eq[b];
                                    let p0_0 = if 2 * b < p0v.len() { p0v[2 * b] } else { pp };
                                    let p0_1 = if 2 * b + 1 < p0v.len() { p0v[2 * b + 1] } else { pp };
                                    let p1_0 = if 2 * b < p1v.len() { p1v[2 * b] } else { pp };
                                    let p1_1 = if 2 * b + 1 < p1v.len() { p1v[2 * b + 1] } else { pp };
                                    let q0_0 = if 2 * b < q0v.len() { q0v[2 * b] } else { pq };
                                    let q0_1 = if 2 * b + 1 < q0v.len() { q0v[2 * b + 1] } else { pq };
                                    let q1_0 = if 2 * b < q1v.len() { q1v[2 * b] } else { pq };
                                    let q1_1 = if 2 * b + 1 < q1v.len() { q1v[2 * b + 1] } else { pq };
                                    let dp0 = p0_1 - p0_0;
                                    let dp1 = p1_1 - p1_0;
                                    let dq0 = q0_1 - q0_0;
                                    let dq1 = q1_1 - q1_0;
                                    s0 += w * (p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0));
                                    sinf += w * (dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1));
                                    if need_g1 {
                                        s1 += w * (p0_1 * q1_1 + q0_1 * (p1_1 + batch_alpha * q1_1));
                                    }
                                }
                                (
                                    ap * s0,
                                    if need_g1 { ap * s1 } else { EF::zero() },
                                    ap * sinf,
                                )
                            }
                        };
                        let num_chunks = max_active_b.div_ceil(chunk_b).max(1);
                        if count * max_active_b >= 2048 {
                            (0..count * num_chunks)
                                .into_par_iter()
                                .map(|task| {
                                    let ci = task / num_chunks;
                                    let ch = task % num_chunks;
                                    let start = ch * chunk_b;
                                    let end = (start + chunk_b).min(max_active_b);
                                    eval_ci_chunk(ci, start, end)
                                })
                                .reduce(
                                    || (EF::zero(), EF::zero(), EF::zero()),
                                    |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                                )
                        } else {
                            (0..count).fold((EF::zero(), EF::zero(), EF::zero()), |acc, ci| {
                                let v = eval_ci_chunk(ci, 0, active_b_per_ci[ci]);
                                (acc.0 + v.0, acc.1 + v.1, acc.2 + v.2)
                            })
                        }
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
                            let pp = cp_pads[ci];
                            let pq = cq_pads[ci];
                            let pad_val = pp * pq + pq * (pp + batch_alpha * pq);
                            let contrib = alpha_p[ci] * pad_val * eq_sum;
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
                    let [ma, mb, md] = mk.terms[round];
                    mask_suffix -= ma + mb + md;
                    let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                    let emitted = CubicPoly {
                        c0: poly.c0 + zk_rho * mp.c0,
                        c1: poly.c1 + zk_rho * mp.c1,
                        c2: poly.c2 + zk_rho * mp.c2,
                        c3: poly.c3 + zk_rho * mp.c3,
                    };
                    debug_assert_eq!(emitted.boolean_sum(), masked_claim);
                    child.append_message(
                        b"LogUp-GKR sumcheck poly v1",
                        &(layer as u64, round as u64, &emitted),
                    );
                    let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                    claim = poly.eval(rho);
                    masked_claim = emitted.eval(rho);
                    mask_prefix += rho * (ma + rho * (mb + rho * md));
                    eq_prefix *= eq_scalar(r_j, rho);
                    sumcheck.push(emitted);
                    rhos.push(rho);

                    if is_leaf {
                        let fold_q = |(ci, (q0v, q1v)): (usize, (&mut Vec<EF>, &mut Vec<EF>))| {
                            let pq0 = q0_pads[ci];
                            let pq1 = cq_pads[ci];
                            let prev_len = q0v.len();
                            let active_b = active_b_per_ci[ci];
                            let full_b = (prev_len / 2).min(active_b);
                            EF::fold_pairs_linear_inplace(q0v, full_b, rho);
                            EF::fold_pairs_linear_inplace(q1v, full_b, rho);
                            for b in full_b..active_b {
                                let a0 = if 2 * b < prev_len { q0v[2 * b] } else { pq0 };
                                let a1 = if 2 * b + 1 < prev_len { q0v[2 * b + 1] } else { pq0 };
                                q0v[b] = a0 + rho * (a1 - a0);
                                let b0 = if 2 * b < prev_len { q1v[2 * b] } else { pq1 };
                                let b1 = if 2 * b + 1 < prev_len { q1v[2 * b + 1] } else { pq1 };
                                q1v[b] = b0 + rho * (b1 - b0);
                            }
                            q0v.truncate(active_b);
                            q1v.truncate(active_b);
                        };
                        if count * max_active_b >= 2048 {
                            q0_vecs
                                .par_iter_mut()
                                .zip(q1_vecs.par_iter_mut())
                                .enumerate()
                                .for_each(fold_q);
                        } else {
                            q0_vecs
                                .iter_mut()
                                .zip(q1_vecs.iter_mut())
                                .enumerate()
                                .for_each(fold_q);
                        }
                    } else {
                        let fold_pq = |(ci, (((p0v, p1v), q0v), q1v)): (
                            usize,
                            (((&mut Vec<EF>, &mut Vec<EF>), &mut Vec<EF>), &mut Vec<EF>),
                        )| {
                            let pp0 = p0_pads[ci];
                            let pp1 = p1_pads[ci];
                            let pq0 = q0_pads[ci];
                            let pq1 = cq_pads[ci];
                            let prev_len = q0v.len();
                            let active_b = active_b_per_ci[ci];
                            let full_b = (prev_len / 2).min(active_b);
                            EF::fold_pairs_linear_inplace(p0v, full_b, rho);
                            EF::fold_pairs_linear_inplace(p1v, full_b, rho);
                            EF::fold_pairs_linear_inplace(q0v, full_b, rho);
                            EF::fold_pairs_linear_inplace(q1v, full_b, rho);
                            for b in full_b..active_b {
                                let pa0 = if 2 * b < prev_len { p0v[2 * b] } else { pp0 };
                                let pa1 = if 2 * b + 1 < prev_len { p0v[2 * b + 1] } else { pp0 };
                                p0v[b] = pa0 + rho * (pa1 - pa0);
                                let pb0 = if 2 * b < prev_len { p1v[2 * b] } else { pp1 };
                                let pb1 = if 2 * b + 1 < prev_len { p1v[2 * b + 1] } else { pp1 };
                                p1v[b] = pb0 + rho * (pb1 - pb0);
                                let qa0 = if 2 * b < prev_len { q0v[2 * b] } else { pq0 };
                                let qa1 = if 2 * b + 1 < prev_len { q0v[2 * b + 1] } else { pq0 };
                                q0v[b] = qa0 + rho * (qa1 - qa0);
                                let qb0 = if 2 * b < prev_len { q1v[2 * b] } else { pq1 };
                                let qb1 = if 2 * b + 1 < prev_len { q1v[2 * b + 1] } else { pq1 };
                                q1v[b] = qb0 + rho * (qb1 - qb0);
                            }
                            p0v.truncate(active_b);
                            p1v.truncate(active_b);
                            q0v.truncate(active_b);
                            q1v.truncate(active_b);
                        };
                        if count * max_active_b >= 2048 {
                            p0_vecs
                                .par_iter_mut()
                                .zip(p1_vecs.par_iter_mut())
                                .zip(q0_vecs.par_iter_mut())
                                .zip(q1_vecs.par_iter_mut())
                                .enumerate()
                                .for_each(fold_pq);
                        } else {
                            p0_vecs
                                .iter_mut()
                                .zip(p1_vecs.iter_mut())
                                .zip(q0_vecs.iter_mut())
                                .zip(q1_vecs.iter_mut())
                                .enumerate()
                                .for_each(fold_pq);
                        }
                    }
                }

                // Final round `round = layer - 1`: second half equals first half (`dp = dq = 0`)!
                let round = layer - 1;
                let r_j = cur_r[round];
                let l0 = eq_prefix * (EF::one() - r_j);
                let l1_at_1 = eq_prefix * r_j;
                let l1 = l1_at_1 - l0;
                let mut a0 = EF::zero();
                let mut evals = Vec::with_capacity(count);
                for ci in 0..count {
                    let pp0 = p0_pads[ci];
                    let pp1 = p1_pads[ci];
                    let pq0 = q0_pads[ci];
                    let pq1 = cq_pads[ci];
                    let p0_raw = if is_leaf {
                        EF::one()
                    } else {
                        p0_vecs[ci].first().copied().unwrap_or(pp0)
                    };
                    let p1_raw = if is_leaf {
                        EF::one()
                    } else {
                        p1_vecs[ci].first().copied().unwrap_or(pp1)
                    };
                    let q0_raw = q0_vecs[ci].first().copied().unwrap_or(pq0);
                    let q1 = q1_vecs[ci].first().copied().unwrap_or(pq1);
                    if scale_interior {
                        a0 += p0_raw * q1 + q0_raw * p1_raw;
                        let inv_ap = alpha_p[ci].inv();
                        let p1 = p1_raw - batch_alpha * q1;
                        evals.push([p0_raw * inv_ap, p1, q0_raw * inv_ap, q1]);
                    } else if scale_leaf {
                        a0 += alpha_p[ci] * q1 + q0_raw * (inv_ba + q1);
                        let inv_aq = alpha_q[ci].inv();
                        evals.push([EF::one(), EF::one(), q0_raw * inv_aq, q1]);
                    } else {
                        a0 += alpha_p[ci] * (p0_raw * q1 + q0_raw * (p1_raw + batch_alpha * q1));
                        evals.push([p0_raw, p1_raw, q0_raw, q1]);
                    }
                }
                let poly = CubicPoly {
                    c0: l0 * a0,
                    c1: l1 * a0,
                    c2: EF::zero(),
                    c3: EF::zero(),
                };
                debug_assert_eq!(poly.boolean_sum(), claim);
                let [ma, mb, md] = mk.terms[round];
                mask_suffix -= ma + mb + md;
                let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                let emitted = CubicPoly {
                    c0: poly.c0 + zk_rho * mp.c0,
                    c1: poly.c1 + zk_rho * mp.c1,
                    c2: poly.c2 + zk_rho * mp.c2,
                    c3: poly.c3 + zk_rho * mp.c3,
                };
                debug_assert_eq!(emitted.boolean_sum(), masked_claim);
                child.append_message(
                    b"LogUp-GKR sumcheck poly v1",
                    &(layer as u64, round as u64, &emitted),
                );
                let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                let _ = poly.eval(rho);
                let _ = emitted.eval(rho);
                sumcheck.push(emitted);
                rhos.push(rho);
                evals
            } else {
                // General non-half-dup fallback (e.g. Key Switch, size = 2^15).
                let is_leaf = layer + 1 == n;
                let mut p0_vecs: Vec<Vec<EF>> = Vec::with_capacity(count);
                let mut p1_vecs: Vec<Vec<EF>> = Vec::with_capacity(count);
                let mut q0_vecs: Vec<Vec<EF>> = Vec::with_capacity(count);
                let mut q1_vecs: Vec<Vec<EF>> = Vec::with_capacity(count);
                let half_len = 1usize << layer;
                for ci in 0..count {
                    let mut p0 = vec![EF::zero(); half_len];
                    let mut p1 = vec![EF::zero(); half_len];
                    let mut q0 = vec![EF::zero(); half_len];
                    let mut q1 = vec![EF::zero(); half_len];
                    if is_leaf {
                        let qn = &leaf_q[ci];
                        let llen = req_logical_lens[ci];
                        for x in 0..half_len {
                            if 2 * x < llen {
                                p0[x] = EF::one();
                            }
                            if 2 * x + 1 < llen {
                                p1[x] = EF::one();
                            }
                            q0[x] = qn[2 * x];
                            q1[x] = qn[2 * x + 1];
                        }
                    } else {
                        let pc = &tree_p[layer + 1][ci];
                        let qc = &tree_q[layer + 1][ci];
                        for x in 0..half_len {
                            p0[x] = pc[2 * x];
                            p1[x] = pc[2 * x + 1];
                            q0[x] = qc[2 * x];
                            q1[x] = qc[2 * x + 1];
                        }
                    }
                    p0_vecs.push(p0);
                    p1_vecs.push(p1);
                    q0_vecs.push(q0);
                    q1_vecs.push(q1);
                }
                for round in 0..layer {
                    let half = 1usize << (layer - 1 - round);
                    let tail_eq = &eq_tables[layer - 1 - round];
                    let r_j = cur_r[round];
                    let l0 = eq_prefix * (EF::one() - r_j);
                    let l1_at_1 = eq_prefix * r_j;
                    let need_g1 = l1_at_1.is_zero();
                    let (g0, g1_fallback, a2) = (0..count)
                        .into_par_iter()
                        .map(|ci| {
                            let p0v = &p0_vecs[ci];
                            let p1v = &p1_vecs[ci];
                            let q0v = &q0_vecs[ci];
                            let q1v = &q1_vecs[ci];
                            let ap = alpha_p[ci];
                            let mut s0 = EF::zero();
                            let mut s1 = EF::zero();
                            let mut sinf = EF::zero();
                            for b in 0..half {
                                let w = tail_eq[b];
                                let p0_0 = p0v[2 * b];
                                let p0_1 = p0v[2 * b + 1];
                                let p1_0 = p1v[2 * b];
                                let p1_1 = p1v[2 * b + 1];
                                let q0_0 = q0v[2 * b];
                                let q0_1 = q0v[2 * b + 1];
                                let q1_0 = q1v[2 * b];
                                let q1_1 = q1v[2 * b + 1];
                                let dp0 = p0_1 - p0_0;
                                let dp1 = p1_1 - p1_0;
                                let dq0 = q0_1 - q0_0;
                                let dq1 = q1_1 - q1_0;
                                s0 += w * (p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0));
                                sinf += w * (dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1));
                                if need_g1 {
                                    s1 += w * (p0_1 * q1_1 + q0_1 * (p1_1 + batch_alpha * q1_1));
                                }
                            }
                            (
                                ap * s0,
                                if need_g1 { ap * s1 } else { EF::zero() },
                                ap * sinf,
                            )
                        })
                        .reduce(
                            || (EF::zero(), EF::zero(), EF::zero()),
                            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                        );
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
                    let [ma, mb, md] = mk.terms[round];
                    mask_suffix -= ma + mb + md;
                    let mp = mk.round_poly(round, mask_prefix, mask_suffix);
                    let emitted = CubicPoly {
                        c0: poly.c0 + zk_rho * mp.c0,
                        c1: poly.c1 + zk_rho * mp.c1,
                        c2: poly.c2 + zk_rho * mp.c2,
                        c3: poly.c3 + zk_rho * mp.c3,
                    };
                    debug_assert_eq!(emitted.boolean_sum(), masked_claim);
                    child.append_message(
                        b"LogUp-GKR sumcheck poly v1",
                        &(layer as u64, round as u64, &emitted),
                    );
                    let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                    claim = poly.eval(rho);
                    masked_claim = emitted.eval(rho);
                    mask_prefix += rho * (ma + rho * (mb + rho * md));
                    eq_prefix *= eq_scalar(r_j, rho);
                    sumcheck.push(emitted);
                    rhos.push(rho);
                    for ci in 0..count {
                        for b in 0..half {
                            p0_vecs[ci][b] = p0_vecs[ci][2 * b] + rho * (p0_vecs[ci][2 * b + 1] - p0_vecs[ci][2 * b]);
                            p1_vecs[ci][b] = p1_vecs[ci][2 * b] + rho * (p1_vecs[ci][2 * b + 1] - p1_vecs[ci][2 * b]);
                            q0_vecs[ci][b] = q0_vecs[ci][2 * b] + rho * (q0_vecs[ci][2 * b + 1] - q0_vecs[ci][2 * b]);
                            q1_vecs[ci][b] = q1_vecs[ci][2 * b] + rho * (q1_vecs[ci][2 * b + 1] - q1_vecs[ci][2 * b]);
                        }
                        p0_vecs[ci].truncate(half);
                        p1_vecs[ci].truncate(half);
                        q0_vecs[ci].truncate(half);
                        q1_vecs[ci].truncate(half);
                    }
                }
                (0..count)
                    .map(|ci| [p0_vecs[ci][0], p1_vecs[ci][0], q0_vecs[ci][0], q1_vecs[ci][0]])
                    .collect()
            };

            let (stored_child_evals, mu) = hooks.on_layer(
                child,
                layer,
                &cur_r,
                &alpha_p,
                &alpha_q,
                &sumcheck,
                &rhos,
                &child_evals,
            )?;
            let one_minus_mu = EF::one() - mu;
            let mut next_r = Vec::with_capacity(layer + 1);
            next_r.push(mu);
            next_r.extend_from_slice(&rhos);
            cur_r = next_r;
            cur_p_claims = child_evals
                .iter()
                .map(|&[p0, p1, _, _]| one_minus_mu * p0 + mu * p1)
                .collect();
            cur_q_claims = child_evals
                .iter()
                .map(|&[_, _, q0, q1]| one_minus_mu * q0 + mu * q1)
                .collect();
            layers.push(LayerProof {
                sumcheck,
                child_evals: stored_child_evals,
            });
            all_rhos.push(rhos);
            // Keep `tree[layer + 1]` alive for 1 iteration (Parent-Reuse in Round 0 of `layer + 1`);
            // free consumed `tree[layer]` immediately!
            if layer < tree_p.len() {
                tree_p[layer] = Vec::new();
                tree_q[layer] = Vec::new();
            }
            if layer + 1 >= n {
                leaf_q = Vec::new();
            }
        }
        drop(tree_p);
        drop(tree_q);
        drop(leaf_q);
        statistics.sumcheck += timer.elapsed();

        Ok((top_evals, layers, all_rhos, cur_r, cur_p_claims, cur_q_claims))
    }

    /// Full-transcript HVZK (`z_IP = 0`) Committed-RHS LogUp-GKR proof (`Protocol-14` Step 6):
    /// blinds ALL top evaluations, rational sums, layer child evaluations, and terminal source
    /// evaluations with OTPs from `aux_mask`, eliminates standalone `mask_proof` and `mult_opening`
    /// WHIR proofs, and authenticates everything inside the single 4-root `AuxBatchProof`.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    pub struct HvzkCommittedProof<F: Field, EF: Field, O> {
        /// Commitment root of `tilde_mult = mult + r_mult` (opened in the single 4-root Aux WHIR).
        pub mult_commitment: O,
        /// Unconditionally uniform `<tilde_mult, ext_inv_weights>` claim.
        pub mult_tilde_claim: EF,
        /// OTP-blinded top projective fractions `[p0, p1, q0, q1]` per challenge.
        pub masked_top_evals: Vec<[EF; 4]>,
        /// OTP-blinded top rational sums `s_ci = p0/q0 + p1/q1`.
        pub masked_top_sums: Vec<EF>,
        /// OTP-blinded top denominators `den_ci = q0 * q1`.
        pub masked_top_dens: Vec<EF>,
        /// OTP-blinded top denominator inverses `den_inv_ci = (q0 * q1)^{-1}`.
        pub masked_top_den_invs: Vec<EF>,
        /// Per-layer HyperPlonk-masked sumcheck polynomials & OTP-blinded `child_evals`.
        pub layers: Vec<LayerProof<EF>>,
        /// OTP-blinded terminal source evaluations (`sources.len()` vectors; unused slots are zero).
        pub masked_source_values: Vec<Vec<F>>,
    }

    /// Prover-side blinded deferred LogUp-GKR claims: `(reps, queries, real_per_rep, masked_per_rep, otp_offsets_per_rep)`.
    pub type ProverBlindedGkrClaims<F> = (
        Vec<usize>,
        Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>,
        Vec<Vec<Vec<F>>>,
        Vec<Vec<Vec<F>>>,
        Vec<Vec<usize>>,
    );

    /// Verifier-side blinded deferred LogUp-GKR claims: `(reps, queries, masked_per_rep, otp_offsets_per_rep)`.
    pub type VerifierBlindedGkrClaims<F> = (
        Vec<usize>,
        Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>,
        Vec<Vec<Vec<F>>>,
        Vec<Vec<usize>>,
    );

    fn add_pulled_source_elem<F: PrimeField, EF: AbstractExtensionField<F>>(
        expr: &mut crate::zk_aux::AuxExpr<EF>,
        scale: EF,
        pulled: &bridge::Query<F>,
        k: usize,
        slot: &crate::zk_aux::BaseOtpSlot<F>,
    ) {
        if let Some(ref m) = pulled.post_matrix {
            let mv = m.values();
            for col in 0..k {
                let mut coeff = EF::zero();
                for row in 0..EF::D {
                    coeff += EF::from_base(mv[row * k + col]) * EF::monomial(row);
                }
                expr.add_unmasked_base(scale * coeff, slot.masked[col], slot.offset + col);
            }
        } else {
            for d in 0..EF::D {
                expr.add_unmasked_base(scale * EF::monomial(d), slot.masked[d], slot.offset + d);
            }
        }
    }

    fn emit_pulled_projection_zeros<F: PrimeField, EF: AbstractExtensionField<F>>(
        pulled: &bridge::Query<F>,
        k: usize,
        slot: &crate::zk_aux::BaseOtpSlot<F>,
        push_eq: &mut dyn FnMut(crate::zk_aux::AuxExpr<EF>),
    ) {
        use crate::zk_aux::AuxExpr;
        if let Some(ref m) = pulled.post_matrix {
            let mv = m.values();
            for row in EF::D..k {
                let mut z = AuxExpr::zero();
                for col in 0..k {
                    z.add_unmasked_base(
                        EF::from_base(mv[row * k + col]),
                        slot.masked[col],
                        slot.offset + col,
                    );
                }
                push_eq(z);
            }
        } else {
            for row in EF::D..k {
                let mut z = AuxExpr::zero();
                z.add_unmasked_base(EF::one(), slot.masked[row], slot.offset + row);
                push_eq(z);
            }
        }
    }

    fn unique_used_sources_public<F, H, P>(
        sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
        used: &[bool],
    ) -> Result<(Vec<usize>, Vec<Option<usize>>), Error>
    where
        F: PrimeField + Serialize,
        H: Hash + Send + Sync,
        P: CanonicalPcs<F, H>,
    {
        let mut representatives: Vec<(usize, H::Output)> = Vec::new();
        let mut alias_of: Vec<Option<usize>> = vec![None; sources.len()];
        let mut base_context: Option<H::Output> = None;
        for (i, source) in sources.iter().enumerate() {
            if !used[i] {
                continue;
            }
            let context = source.parameters.context().map_err(convert)?;
            if let Some(bc) = base_context {
                if bc != context {
                    return Err(error("gkr multi-root requires uniform source parameters"));
                }
            } else {
                base_context = Some(context);
            }
            if let Some((j, _)) = representatives
                .iter()
                .find(|(j, c)| *c == context && sources[*j].commitment.root == source.commitment.root)
            {
                alias_of[i] = Some(*j);
            } else {
                representatives.push((i, context));
            }
        }
        if representatives.is_empty() {
            return Err(error("gkr lookup has no used sources"));
        }
        Ok((representatives.into_iter().map(|(i, _)| i).collect(), alias_of))
    }

    trait AuxGateSink<EF: Field> {
        fn add_mul_gate_sink(
            &mut self,
            a: crate::zk_aux::AuxExpr<EF>,
            b: crate::zk_aux::AuxExpr<EF>,
        ) -> Result<crate::zk_aux::GateOutSlot, Error>;
        fn add_zero_eq_sink(&mut self, eq: crate::zk_aux::AuxExpr<EF>);
    }

    impl<F, EF, H> AuxGateSink<EF> for crate::zk_aux::AuxZkProver<F, EF, H>
    where
        F: algebra::NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
    {
        fn add_mul_gate_sink(
            &mut self,
            a: crate::zk_aux::AuxExpr<EF>,
            b: crate::zk_aux::AuxExpr<EF>,
        ) -> Result<crate::zk_aux::GateOutSlot, Error> {
            self.add_mul_gate(a, b).map_err(convert)
        }
        fn add_zero_eq_sink(&mut self, eq: crate::zk_aux::AuxExpr<EF>) {
            self.add_zero_eq(eq);
        }
    }

    impl<F, EF, H> AuxGateSink<EF> for crate::zk_aux::AuxZkVerifier<F, EF, H>
    where
        F: algebra::NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
    {
        fn add_mul_gate_sink(
            &mut self,
            a: crate::zk_aux::AuxExpr<EF>,
            b: crate::zk_aux::AuxExpr<EF>,
        ) -> Result<crate::zk_aux::GateOutSlot, Error> {
            self.add_mul_gate(a, b).map_err(convert)
        }
        fn add_zero_eq_sink(&mut self, eq: crate::zk_aux::AuxExpr<EF>) {
            self.add_zero_eq(eq);
        }
    }

    fn emit_top_fraction_gates<F, EF, S>(
        top_slots: &[[crate::zk_aux::ExtOtpSlot<EF>; 4]],
        sum_slots: &[crate::zk_aux::ExtOtpSlot<EF>],
        den_slots: &[crate::zk_aux::ExtOtpSlot<EF>],
        den_inv_slots: &[crate::zk_aux::ExtOtpSlot<EF>],
        sink: &mut S,
    ) -> Result<(), Error>
    where
        F: Field,
        EF: AbstractExtensionField<F>,
        S: AuxGateSink<EF>,
    {
        use crate::zk_aux::AuxExpr;
        for ci in 0..top_slots.len() {
            let [p0, p1, q0, q1] = top_slots[ci];
            let s_ci = sum_slots[ci];
            let den = den_slots[ci];
            let den_inv = den_inv_slots[ci];

            let ext_expr = |slot: crate::zk_aux::ExtOtpSlot<EF>| {
                let mut e = AuxExpr::zero();
                e.add_unmasked_ext::<F>(EF::one(), slot);
                e
            };
            let g_p0q1 = sink.add_mul_gate_sink(ext_expr(p0), ext_expr(q1))?;
            let g_p1q0 = sink.add_mul_gate_sink(ext_expr(p1), ext_expr(q0))?;
            let g_q0q1 = sink.add_mul_gate_sink(ext_expr(q0), ext_expr(q1))?;
            let mut eq_den = AuxExpr::zero();
            eq_den.add_gate_out::<F>(EF::one(), g_q0q1);
            eq_den.add_unmasked_ext::<F>(-EF::one(), den);
            sink.add_zero_eq_sink(eq_den);

            let g_inv = sink.add_mul_gate_sink(ext_expr(den), ext_expr(den_inv))?;
            let mut eq_inv = AuxExpr::constant(-EF::one());
            eq_inv.add_gate_out::<F>(EF::one(), g_inv);
            sink.add_zero_eq_sink(eq_inv);

            let g_sden = sink.add_mul_gate_sink(ext_expr(s_ci), ext_expr(den))?;
            let mut eq_sum = AuxExpr::zero();
            eq_sum.add_gate_out::<F>(EF::one(), g_sden);
            eq_sum.add_gate_out::<F>(-EF::one(), g_p0q1);
            eq_sum.add_gate_out::<F>(-EF::one(), g_p1q0);
            sink.add_zero_eq_sink(eq_sum);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_mult_rhs_eq<F, EF>(
        requests: &[Request<F>],
        rep_req: &[usize],
        req_to_group: &[usize],
        sum_slots: &[crate::zk_aux::ExtOtpSlot<EF>],
        delta: EF,
        inv_weights: &[EF],
        r_mult_off: usize,
        mult_tilde_claim: EF,
        push_eq: &mut dyn FnMut(crate::zk_aux::AuxExpr<EF>),
    ) where
        F: PrimeField,
        EF: AbstractExtensionField<F>,
    {
        use crate::zk_aux::AuxExpr;
        let mut group_offsets = Vec::with_capacity(rep_req.len());
        let mut total_gc = 0usize;
        for &rep_idx in rep_req {
            group_offsets.push(total_gc);
            total_gc += requests[rep_idx].config.repetitions();
        }
        let mut delta_pows = Vec::with_capacity(total_gc);
        // Start at `delta^1` (NOT `delta^0 = 1`) so unverified offsets on `r_extra` / `B_s`
        // land strictly on the isolated `delta^0` slot and cannot collide with lookup group 0!
        let mut dp = delta;
        for _ in 0..total_gc {
            delta_pows.push(dp);
            dp *= delta;
        }
        let mut eq = AuxExpr::constant(-mult_tilde_claim);
        let mut cursor = 0usize;
        for (req_idx, &g) in req_to_group.iter().enumerate() {
            let reps = requests[req_idx].config.repetitions();
            let base = group_offsets[g];
            for r in 0..reps {
                eq.add_unmasked_ext::<F>(delta_pows[base + r], sum_slots[cursor + r]);
            }
            cursor += reps;
        }
        for (i, &w) in inv_weights.iter().enumerate() {
            eq.add_raw_aux(w, r_mult_off + i);
        }
        let total_entries = inv_weights.len();
        eq.add_raw_aux_ext::<F>(EF::one(), r_mult_off + total_entries);
        push_eq(eq);
    }

    /// Prove deferred full-transcript HVZK (`z_IP = 0`) Committed-RHS LogUp-GKR (`Protocol-14` Step 6),
    /// committing `tilde_mult` and verifying all layer masks, top/layer fraction gates, and terminal
    /// equations through the single shared `AuxZkProver`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_deferred_hvzk_with_virtual_statistics<F, EF, H, P, R>(
        parent: &mut Transcript<F>,
        helper: &P,
        sources: &[&CanonicalProverOracle<'_, F, H, P>],
        requests: &[Request<F>],
        virtual_linear: &[Option<VirtualLinear<F>>],
        mult_stage: usize,
        aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
        statistics: &mut ProverStatistics,
        rng: &mut R,
    ) -> Result<(HvzkCommittedProof<F, EF, H::Output>, ProverBlindedGkrClaims<F>), Error>
    where
        F: algebra::NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        P: CanonicalPcs<F, H>,
        R: Rng + CryptoRng,
    {
        use crate::zk_aux::{
            AuxExpr, ExtOtpSlot, add_gkr_layer_mask_eval, add_gkr_layer_mask_sum,
        };
        let timer = std::time::Instant::now();
        let witness: Vec<&PackedTable<F>> = sources.iter().map(|s| s.table()).collect();
        let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
        let requests = canonical_requests::<F, H, P>(
            requests,
            sources
                .first()
                .ok_or_else(|| error("empty gkr registry"))?
                .parameters,
        )?;
        let requests = &requests[..];
        if !virtual_linear.is_empty() {
            if virtual_linear.len() != requests.len() {
                return Err(error("gkr virtual linear request count mismatch"));
            }
            for (req, vl_opt) in requests.iter().zip(virtual_linear) {
                if let Some(vl) = vl_opt {
                    if req.config.num_columns() != 1
                        || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                    {
                        return Err(error("gkr virtual linear column shape"));
                    }
                }
            }
            parent.append_message(b"canonical gkr virtual linear v1", &virtual_linear);
        }
        let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, &public, requests)?;
        let used = used_slots(sources.len(), requests, virtual_linear);
        let size = 1usize << n;
        for (table, source) in witness.iter().zip(sources) {
            table.validate().map_err(convert)?;
            if table.num_vars() != source.parameters.num_vars() || table.width() != k {
                return Err(error("gkr lookup source witness shape"));
            }
        }

        let half_n = size / 2;
        let all_full_len = requests.iter().all(|r| r.config.logical_len() == size);
        let half_dup_active: Option<usize> = if n >= 2
            && all_full_len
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

        let raw_multiplicities = compute_raw_multiplicities::<F>(
            &witness,
            requests,
            virtual_linear,
            half_n,
            half_dup_active,
        )?;
        let (rep_req, req_to_group, group_members) = group_unique_tables(requests);
        let mut mult_base = Vec::new();
        for (g, &rep_idx) in rep_req.iter().enumerate() {
            let tlen = requests[rep_idx].config.table().len();
            let mut merged = vec![F::zero(); tlen];
            for &member in &group_members[g] {
                for (dst, &src) in merged.iter_mut().zip(&raw_multiplicities[member]) {
                    *dst += src;
                }
            }
            mult_base.extend(sources[0].parameters.normalize_values(merged));
        }
        let total_entries = mult_base.len();
        let (mult_root, r_mult_off) = aux
            .commit_masked_mult(mult_stage, &mult_base, rng)
            .map_err(convert)?;

        let (masks_off, masks) = aux
            .alloc_gkr_layer_masks(n.saturating_sub(1))
            .map_err(convert)?;

        let mut child = child_committed_mult::<F, EF, H::Output>(parent, &mult_root);
        let (challenges, group_challenges) =
            shared_table_challenges::<F, EF>(&mut child, requests, &rep_req, &req_to_group);

        struct HvzkHooks<'a, F: Field, EF: Field, H: Hash + Send + Sync> {
            aux: &'a mut crate::zk_aux::AuxZkProver<F, EF, H>,
            count: usize,
            masks_off: usize,
            masked_top_evals: Vec<[EF; 4]>,
            masked_top_sums: Vec<EF>,
            masked_top_dens: Vec<EF>,
            masked_top_den_invs: Vec<EF>,
            sum_slots: Vec<ExtOtpSlot<EF>>,
            cur_p_exprs: Vec<AuxExpr<EF>>,
            cur_q_exprs: Vec<AuxExpr<EF>>,
            zk_rho: EF,
        }
        impl<'a, F, EF, H> CommittedGkrHooks<EF> for HvzkHooks<'a, F, EF, H>
        where
            F: algebra::NTTField + Serialize,
            EF: AbstractExtensionField<F> + Serialize,
            H: Hash + Send + Sync,
        {
            fn on_top(
                &mut self,
                ch: &mut Transcript<EF>,
                top_ev: &[[EF; 4]],
            ) -> Result<(EF, EF), Error> {
                let mut top_slots: Vec<[ExtOtpSlot<EF>; 4]> = Vec::with_capacity(self.count);
                let mut den_slots: Vec<ExtOtpSlot<EF>> = Vec::with_capacity(self.count);
                let mut den_inv_slots: Vec<ExtOtpSlot<EF>> = Vec::with_capacity(self.count);
                for &[p0, p1, q0, q1] in top_ev {
                    let den = q0 * q1;
                    if den.is_zero() {
                        return Err(error("hvzk gkr zero top denominator"));
                    }
                    let den_inv = den.inv();
                    let s_ci = (p0 * q1 + p1 * q0) * den_inv;
                    let sp0 = self.aux.blind_ext(p0).map_err(convert)?;
                    let sp1 = self.aux.blind_ext(p1).map_err(convert)?;
                    let sq0 = self.aux.blind_ext(q0).map_err(convert)?;
                    let sq1 = self.aux.blind_ext(q1).map_err(convert)?;
                    let ss = self.aux.blind_ext(s_ci).map_err(convert)?;
                    let sd = self.aux.blind_ext(den).map_err(convert)?;
                    let sdi = self.aux.blind_ext(den_inv).map_err(convert)?;
                    self.masked_top_evals
                        .push([sp0.masked, sp1.masked, sq0.masked, sq1.masked]);
                    self.masked_top_sums.push(ss.masked);
                    self.masked_top_dens.push(sd.masked);
                    self.masked_top_den_invs.push(sdi.masked);
                    top_slots.push([sp0, sp1, sq0, sq1]);
                    self.sum_slots.push(ss);
                    den_slots.push(sd);
                    den_inv_slots.push(sdi);
                }
                emit_top_fraction_gates::<F, EF, _>(
                    &top_slots,
                    &self.sum_slots,
                    &den_slots,
                    &den_inv_slots,
                    self.aux,
                )?;
                ch.append_message(
                    b"LogUp-GKR hvzk top evals v1",
                    &(
                        &self.masked_top_evals,
                        &self.masked_top_sums,
                        &self.masked_top_dens,
                        &self.masked_top_den_invs,
                    ),
                );
                let mu0: EF = ch.get_challenge(b"LogUp-GKR layer fold mu");
                let one_minus_mu0 = EF::one() - mu0;
                self.cur_p_exprs = top_slots
                    .iter()
                    .map(|&[p0, p1, _, _]| {
                        let mut e = AuxExpr::zero();
                        e.add_unmasked_ext::<F>(one_minus_mu0, p0);
                        e.add_unmasked_ext::<F>(mu0, p1);
                        e
                    })
                    .collect();
                self.cur_q_exprs = top_slots
                    .iter()
                    .map(|&[_, _, q0, q1]| {
                        let mut e = AuxExpr::zero();
                        e.add_unmasked_ext::<F>(one_minus_mu0, q0);
                        e.add_unmasked_ext::<F>(mu0, q1);
                        e
                    })
                    .collect();
                ch.append_message(
                    b"LogUp-GKR hvzk layer masks offset v1",
                    &(self.masks_off as u64),
                );
                let zk_rho: EF = ch.get_challenge(b"LogUp-GKR HyperPlonk ZK mask rho");
                self.zk_rho = zk_rho;
                Ok((mu0, zk_rho))
            }

            fn on_layer(
                &mut self,
                ch: &mut Transcript<EF>,
                layer: usize,
                layer_r: &[EF],
                alpha_p: &[EF],
                alpha_q: &[EF],
                sumcheck: &[CubicPoly<EF>],
                rhos: &[EF],
                child_ev: &[[EF; 4]],
            ) -> Result<(Vec<[EF; 4]>, EF), Error> {
                let idx = layer - 1;
                let claim_start = sumcheck[0].boolean_sum();
                let mut start_eq = AuxExpr::constant(-claim_start);
                for ci in 0..self.count {
                    start_eq.add_scaled(alpha_p[ci], &self.cur_p_exprs[ci]);
                    start_eq.add_scaled(alpha_q[ci], &self.cur_q_exprs[ci]);
                }
                add_gkr_layer_mask_sum::<F, EF>(&mut start_eq, self.zk_rho, self.masks_off, idx);
                self.aux.add_zero_eq(start_eq);

                let mut eq_val = EF::one();
                for (&a, &b) in layer_r.iter().zip(rhos) {
                    eq_val *= eq_scalar(a, b);
                }
                let claim_end = sumcheck.last().unwrap().eval(*rhos.last().unwrap());
                let mut end_eq = AuxExpr::constant(-claim_end);
                let mut child_slots: Vec<[ExtOtpSlot<EF>; 4]> = Vec::with_capacity(self.count);
                let mut masked_child: Vec<[EF; 4]> = Vec::with_capacity(self.count);
                for ci in 0..self.count {
                    let [p0, p1, q0, q1] = child_ev[ci];
                    let sp0 = self.aux.blind_ext(p0).map_err(convert)?;
                    let sp1 = self.aux.blind_ext(p1).map_err(convert)?;
                    let sq0 = self.aux.blind_ext(q0).map_err(convert)?;
                    let sq1 = self.aux.blind_ext(q1).map_err(convert)?;
                    masked_child.push([sp0.masked, sp1.masked, sq0.masked, sq1.masked]);
                    child_slots.push([sp0, sp1, sq0, sq1]);

                    let ext_expr = |slot: ExtOtpSlot<EF>| {
                        let mut e = AuxExpr::zero();
                        e.add_unmasked_ext::<F>(EF::one(), slot);
                        e
                    };
                    let g1 = self
                        .aux
                        .add_mul_gate(ext_expr(sp0), ext_expr(sq1))
                        .map_err(convert)?;
                    let g2 = self
                        .aux
                        .add_mul_gate(ext_expr(sp1), ext_expr(sq0))
                        .map_err(convert)?;
                    let g3 = self
                        .aux
                        .add_mul_gate(ext_expr(sq0), ext_expr(sq1))
                        .map_err(convert)?;
                    end_eq.add_gate_out::<F>(eq_val * alpha_p[ci], g1);
                    end_eq.add_gate_out::<F>(eq_val * alpha_p[ci], g2);
                    end_eq.add_gate_out::<F>(eq_val * alpha_q[ci], g3);
                }
                add_gkr_layer_mask_eval::<F, EF>(
                    &mut end_eq,
                    self.zk_rho,
                    self.masks_off,
                    idx,
                    rhos,
                );
                self.aux.add_zero_eq(end_eq);

                ch.append_message(
                    b"LogUp-GKR hvzk child evals v1",
                    &(layer as u64, &masked_child),
                );
                let mu: EF = ch.get_challenge(b"LogUp-GKR layer fold mu");
                let one_minus_mu = EF::one() - mu;
                self.cur_p_exprs = child_slots
                    .iter()
                    .map(|&[p0, p1, _, _]| {
                        let mut e = AuxExpr::zero();
                        e.add_unmasked_ext::<F>(one_minus_mu, p0);
                        e.add_unmasked_ext::<F>(mu, p1);
                        e
                    })
                    .collect();
                self.cur_q_exprs = child_slots
                    .iter()
                    .map(|&[_, _, q0, q1]| {
                        let mut e = AuxExpr::zero();
                        e.add_unmasked_ext::<F>(one_minus_mu, q0);
                        e.add_unmasked_ext::<F>(mu, q1);
                        e
                    })
                    .collect();
                Ok((masked_child, mu))
            }
        }
        let mut hvzk_hooks = HvzkHooks {
            aux,
            count,
            masks_off,
            masked_top_evals: Vec::new(),
            masked_top_sums: Vec::new(),
            masked_top_dens: Vec::new(),
            masked_top_den_invs: Vec::new(),
            sum_slots: Vec::new(),
            cur_p_exprs: Vec::new(),
            cur_q_exprs: Vec::new(),
            zk_rho: EF::zero(),
        };

        let (_top_evals, layers, _all_rhos, cur_r, _cur_p_claims, _cur_q_claims) =
            run_committed_tree_and_layers::<F, EF, _>(
                &witness,
                requests,
                virtual_linear,
                &challenges,
                &raw_multiplicities,
                half_dup_active,
                n,
                size,
                count,
                &masks,
                &mut child,
                timer,
                statistics,
                &mut hvzk_hooks,
            )?;
        let HvzkHooks {
            aux,
            masked_top_evals,
            masked_top_sums,
            masked_top_dens,
            masked_top_den_invs,
            sum_slots,
            cur_p_exprs,
            cur_q_exprs,
            ..
        } = hvzk_hooks;

        let timer = std::time::Instant::now();
        let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
            .map_err(convert)?;
        let raw_source_values: Vec<Vec<F>> = if sources[0].parameters.num_vars() >= 1 {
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
                .collect::<Result<_, _>>()?
        };
        let source_values: Vec<Vec<F>> = raw_source_values
            .into_iter()
            .zip(sources)
            .enumerate()
            .map(|(i, (v, s))| {
                if used[i] {
                    s.parameters.normalize_values(v)
                } else {
                    v
                }
            })
            .collect();

        let (reps, alias_of) = unique_used_sources_public::<F, H, P>(&public, &used)?;
        let mut src_slots: Vec<Option<crate::zk_aux::BaseOtpSlot<F>>> =
            Vec::with_capacity(sources.len());
        let mut masked_source_values: Vec<Vec<F>> = Vec::with_capacity(sources.len());
        for i in 0..sources.len() {
            if used[i] {
                let sl = aux.blind_base_vec(&source_values[i]).map_err(convert)?;
                masked_source_values.push(sl.masked.clone());
                src_slots.push(Some(sl));
            } else {
                masked_source_values.push(vec![F::zero(); k]);
                src_slots.push(None);
            }
        }
        for i in 0..sources.len() {
            if let Some(ref sl) = src_slots[i] {
                emit_pulled_projection_zeros::<F, EF>(&pulled, k, sl, &mut |eq| {
                    aux.add_zero_eq(eq)
                });
                if let Some(j) = alias_of[i] {
                    let sl_j = src_slots[j].as_ref().unwrap();
                    for l in 0..k {
                        let mut eq = AuxExpr::zero();
                        eq.add_unmasked_base(EF::one(), sl.masked[l], sl.offset + l);
                        eq.add_unmasked_base(-EF::one(), sl_j.masked[l], sl_j.offset + l);
                        aux.add_zero_eq(eq);
                    }
                }
            }
        }
        for (ci, (req_idx, c)) in challenges.iter().enumerate() {
            let expected_p = prefix(&cur_r, requests[*req_idx].config.logical_len());
            let mut p_eq = cur_p_exprs[ci].clone();
            p_eq.constant -= expected_p;
            aux.add_zero_eq(p_eq);

            let mut q_eq = cur_q_exprs[ci].clone();
            q_eq.constant -= c.r;
            if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                q_eq.constant -= c.powers[0] * EF::from_base(vl.constant);
                for &(coeff, slot) in &vl.terms {
                    add_pulled_source_elem::<F, EF>(
                        &mut q_eq,
                        -(c.powers[0] * EF::from_base(coeff)),
                        &pulled,
                        k,
                        src_slots[slot].as_ref().unwrap(),
                    );
                }
            } else {
                for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                    add_pulled_source_elem::<F, EF>(
                        &mut q_eq,
                        -w,
                        &pulled,
                        k,
                        src_slots[slot].as_ref().unwrap(),
                    );
                }
            }
            aux.add_zero_eq(q_eq);
        }
        child.append_message(b"LogUp-GKR hvzk terminal sources v1", &masked_source_values);

        let delta: EF = child.get_challenge(b"LogUp-GKR hvzk committed mult batch delta");
        let mult_vars = total_entries.next_power_of_two().ilog2().max(4) as usize;
        let mut inv_weights = build_committed_mult_weights::<F, EF>(
            requests,
            &rep_req,
            &group_challenges,
            delta,
            mult_vars,
        )?;
        inv_weights.truncate(total_entries);
        for w in &mut inv_weights {
            *w *= delta;
        }
        let mult_tilde_claim = aux
            .set_mult_weights(mult_stage, inv_weights.clone())
            .map_err(convert)?;
        child.append_message(b"LogUp-GKR hvzk mult tilde claim v1", &mult_tilde_claim);
        emit_mult_rhs_eq::<F, EF>(
            requests,
            &rep_req,
            &req_to_group,
            &sum_slots,
            delta,
            &inv_weights,
            r_mult_off,
            mult_tilde_claim,
            &mut |eq| aux.add_zero_eq(eq),
        );
        finish_child(parent, &mut child);
        statistics.terminal_evaluation += timer.elapsed();

        let pp0 = sources[reps[0]].parameters;
        let mut norm_query_opt = None;
        let mut real_per_rep = Vec::with_capacity(reps.len());
        let mut masked_per_rep = Vec::with_capacity(reps.len());
        let mut offsets_per_rep = Vec::with_capacity(reps.len());
        for &idx in &reps {
            let (q, v) = pp0
                .normalize_claim(pulled.query.clone(), source_values[idx].clone())
                .map_err(convert)?;
            if norm_query_opt.is_none() {
                norm_query_opt = Some(q);
            }
            let sl = src_slots[idx].as_ref().unwrap();
            real_per_rep.push(vec![v]);
            masked_per_rep.push(vec![sl.masked.clone()]);
            offsets_per_rep.push(vec![sl.offset]);
        }
        let norm_query = norm_query_opt.unwrap();

        Ok((
            HvzkCommittedProof {
                mult_commitment: mult_root,
                mult_tilde_claim,
                masked_top_evals,
                masked_top_sums,
                masked_top_dens,
                masked_top_den_invs,
                layers,
                masked_source_values,
            },
            (reps, vec![norm_query], real_per_rep, masked_per_rep, offsets_per_rep),
        ))
    }

    /// Verify deferred full-transcript HVZK (`z_IP = 0`) Committed-RHS LogUp-GKR (`Protocol-14` Step 6)
    /// against the shared `AuxZkVerifier`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_deferred_hvzk_with_virtual<F, EF, H, P>(
        parent: &mut Transcript<F>,
        helper: &P,
        sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
        requests: &[Request<F>],
        virtual_linear: &[Option<VirtualLinear<F>>],
        mult_stage: usize,
        aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
        proof: &HvzkCommittedProof<F, EF, H::Output>,
    ) -> Result<VerifierBlindedGkrClaims<F>, Error>
    where
        F: algebra::NTTField + Serialize,
        EF: AbstractExtensionField<F> + Serialize,
        H: Hash + Send + Sync,
        P: CanonicalPcs<F, H>,
    {
        use crate::zk_aux::{
            AuxExpr, ExtOtpSlot, add_gkr_layer_mask_eval, add_gkr_layer_mask_sum,
        };
        let requests = canonical_requests::<F, H, P>(
            requests,
            sources
                .first()
                .ok_or_else(|| error("empty gkr registry"))?
                .parameters,
        )?;
        let requests = &requests[..];
        if !virtual_linear.is_empty() {
            if virtual_linear.len() != requests.len() {
                return Err(error("gkr virtual linear request count mismatch"));
            }
            for (req, vl_opt) in requests.iter().zip(virtual_linear) {
                if let Some(vl) = vl_opt {
                    if req.config.num_columns() != 1
                        || vl.terms.iter().any(|&(_, slot)| slot >= sources.len())
                    {
                        return Err(error("gkr virtual linear column shape"));
                    }
                }
            }
            parent.append_message(b"canonical gkr virtual linear v1", &virtual_linear);
        }
        let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, sources, requests)?;
        let used = used_slots(sources.len(), requests, virtual_linear);

        if proof.masked_top_evals.len() != count
            || proof.masked_top_sums.len() != count
            || proof.masked_top_dens.len() != count
            || proof.masked_top_den_invs.len() != count
            || proof.layers.len() != n.saturating_sub(1)
            || proof.masked_source_values.len() != sources.len()
        {
            return Err(error("hvzk committed gkr proof shape mismatch"));
        }

        let (rep_req, req_to_group, _) = group_unique_tables(requests);
        let total_entries: usize = rep_req
            .iter()
            .map(|&rep_idx| requests[rep_idx].config.table().len())
            .sum();
        let r_mult_off = aux
            .register_masked_mult(mult_stage, proof.mult_commitment, total_entries)
            .map_err(convert)?;
        let masks_off = aux
            .alloc_gkr_layer_masks(n.saturating_sub(1))
            .map_err(convert)?;

        let mut child = child_committed_mult::<F, EF, H::Output>(parent, &proof.mult_commitment);
        let (challenges, group_challenges) =
            shared_table_challenges::<F, EF>(&mut child, requests, &rep_req, &req_to_group);

        let mut top_slots: Vec<[ExtOtpSlot<EF>; 4]> = Vec::with_capacity(count);
        let mut sum_slots: Vec<ExtOtpSlot<EF>> = Vec::with_capacity(count);
        let mut den_slots: Vec<ExtOtpSlot<EF>> = Vec::with_capacity(count);
        let mut den_inv_slots: Vec<ExtOtpSlot<EF>> = Vec::with_capacity(count);
        for ci in 0..count {
            let [mp0, mp1, mq0, mq1] = proof.masked_top_evals[ci];
            let sp0 = aux.register_blinded_ext(mp0).map_err(convert)?;
            let sp1 = aux.register_blinded_ext(mp1).map_err(convert)?;
            let sq0 = aux.register_blinded_ext(mq0).map_err(convert)?;
            let sq1 = aux.register_blinded_ext(mq1).map_err(convert)?;
            let ss = aux
                .register_blinded_ext(proof.masked_top_sums[ci])
                .map_err(convert)?;
            let sd = aux
                .register_blinded_ext(proof.masked_top_dens[ci])
                .map_err(convert)?;
            let sdi = aux
                .register_blinded_ext(proof.masked_top_den_invs[ci])
                .map_err(convert)?;
            top_slots.push([sp0, sp1, sq0, sq1]);
            sum_slots.push(ss);
            den_slots.push(sd);
            den_inv_slots.push(sdi);
        }
        emit_top_fraction_gates::<F, EF, _>(
            &top_slots,
            &sum_slots,
            &den_slots,
            &den_inv_slots,
            aux,
        )?;

        child.append_message(
            b"LogUp-GKR hvzk top evals v1",
            &(
                &proof.masked_top_evals,
                &proof.masked_top_sums,
                &proof.masked_top_dens,
                &proof.masked_top_den_invs,
            ),
        );
        let mu0: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
        let one_minus_mu0 = EF::one() - mu0;
        let mut cur_r: Vec<EF> = vec![mu0];
        let mut cur_p_exprs: Vec<AuxExpr<EF>> = top_slots
            .iter()
            .map(|&[p0, p1, _, _]| {
                let mut e = AuxExpr::zero();
                e.add_unmasked_ext::<F>(one_minus_mu0, p0);
                e.add_unmasked_ext::<F>(mu0, p1);
                e
            })
            .collect();
        let mut cur_q_exprs: Vec<AuxExpr<EF>> = top_slots
            .iter()
            .map(|&[_, _, q0, q1]| {
                let mut e = AuxExpr::zero();
                e.add_unmasked_ext::<F>(one_minus_mu0, q0);
                e.add_unmasked_ext::<F>(mu0, q1);
                e
            })
            .collect();

        child.append_message(b"LogUp-GKR hvzk layer masks offset v1", &(masks_off as u64));
        let zk_rho: EF = child.get_challenge(b"LogUp-GKR HyperPlonk ZK mask rho");

        for (idx, layer_proof) in proof.layers.iter().enumerate() {
            let layer = idx + 1;
            if layer_proof.sumcheck.len() != layer || layer_proof.child_evals.len() != count {
                return Err(error("hvzk gkr layer proof shape mismatch"));
            }
            let batch_alpha: EF = child.get_challenge(b"LogUp-GKR layer batch alpha");
            let mut alpha_p = Vec::with_capacity(count);
            let mut alpha_q = Vec::with_capacity(count);
            let mut cur_a = EF::one();
            for _ in 0..count {
                alpha_p.push(cur_a);
                cur_a *= batch_alpha;
                alpha_q.push(cur_a);
                cur_a *= batch_alpha;
            }
            let claim_start = layer_proof.sumcheck[0].boolean_sum();
            let mut cur_claim = claim_start;
            let mut rhos = Vec::with_capacity(layer);
            for (round, poly) in layer_proof.sumcheck.iter().enumerate() {
                if poly.boolean_sum() != cur_claim {
                    return Err(error("hvzk gkr sumcheck round check failed"));
                }
                child.append_message(
                    b"LogUp-GKR sumcheck poly v1",
                    &(layer as u64, round as u64, poly),
                );
                let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
                cur_claim = poly.eval(rho);
                rhos.push(rho);
            }

            let mut start_eq = AuxExpr::constant(-claim_start);
            for ci in 0..count {
                start_eq.add_scaled(alpha_p[ci], &cur_p_exprs[ci]);
                start_eq.add_scaled(alpha_q[ci], &cur_q_exprs[ci]);
            }
            add_gkr_layer_mask_sum::<F, EF>(&mut start_eq, zk_rho, masks_off, idx);
            aux.add_zero_eq(start_eq);

            let mut eq_val = EF::one();
            for (&a, &b) in cur_r.iter().zip(&rhos) {
                eq_val *= eq_scalar(a, b);
            }
            let mut end_eq = AuxExpr::constant(-cur_claim);
            let mut child_slots: Vec<[ExtOtpSlot<EF>; 4]> = Vec::with_capacity(count);
            for ci in 0..count {
                let [mp0, mp1, mq0, mq1] = layer_proof.child_evals[ci];
                let sp0 = aux.register_blinded_ext(mp0).map_err(convert)?;
                let sp1 = aux.register_blinded_ext(mp1).map_err(convert)?;
                let sq0 = aux.register_blinded_ext(mq0).map_err(convert)?;
                let sq1 = aux.register_blinded_ext(mq1).map_err(convert)?;
                child_slots.push([sp0, sp1, sq0, sq1]);

                let ext_expr = |slot: ExtOtpSlot<EF>| {
                    let mut e = AuxExpr::zero();
                    e.add_unmasked_ext::<F>(EF::one(), slot);
                    e
                };
                let g1 = aux.add_mul_gate(ext_expr(sp0), ext_expr(sq1)).map_err(convert)?;
                let g2 = aux.add_mul_gate(ext_expr(sp1), ext_expr(sq0)).map_err(convert)?;
                let g3 = aux.add_mul_gate(ext_expr(sq0), ext_expr(sq1)).map_err(convert)?;
                end_eq.add_gate_out::<F>(eq_val * alpha_p[ci], g1);
                end_eq.add_gate_out::<F>(eq_val * alpha_p[ci], g2);
                end_eq.add_gate_out::<F>(eq_val * alpha_q[ci], g3);
            }
            add_gkr_layer_mask_eval::<F, EF>(&mut end_eq, zk_rho, masks_off, idx, &rhos);
            aux.add_zero_eq(end_eq);

            child.append_message(
                b"LogUp-GKR hvzk child evals v1",
                &(layer as u64, &layer_proof.child_evals),
            );
            let mu: EF = child.get_challenge(b"LogUp-GKR layer fold mu");
            let one_minus_mu = EF::one() - mu;
            let mut next_r = Vec::with_capacity(layer + 1);
            next_r.push(mu);
            next_r.extend_from_slice(&rhos);
            cur_r = next_r;
            cur_p_exprs = child_slots
                .iter()
                .map(|&[p0, p1, _, _]| {
                    let mut e = AuxExpr::zero();
                    e.add_unmasked_ext::<F>(one_minus_mu, p0);
                    e.add_unmasked_ext::<F>(mu, p1);
                    e
                })
                .collect();
            cur_q_exprs = child_slots
                .iter()
                .map(|&[_, _, q0, q1]| {
                    let mut e = AuxExpr::zero();
                    e.add_unmasked_ext::<F>(one_minus_mu, q0);
                    e.add_unmasked_ext::<F>(mu, q1);
                    e
                })
                .collect();
        }

        let pulled = bridge::scalar_query::<F, EF>(sources[0].parameters.num_vars(), k, &cur_r)
            .map_err(convert)?;
        for (i, (v, source)) in proof.masked_source_values.iter().zip(sources).enumerate() {
            if v.len() != k {
                return Err(error("hvzk gkr source value width mismatch"));
            }
            if used[i] {
                source.parameters.validate_values(v).map_err(convert)?;
            } else if v.iter().any(|x| !x.is_zero()) {
                return Err(error("hvzk gkr unused source value non-zero"));
            }
        }
        let (reps, alias_of) = unique_used_sources_public::<F, H, P>(sources, &used)?;
        let mut src_slots: Vec<Option<crate::zk_aux::BaseOtpSlot<F>>> =
            Vec::with_capacity(sources.len());
        for i in 0..sources.len() {
            if used[i] {
                let sl = aux
                    .register_blinded_base_vec(proof.masked_source_values[i].clone())
                    .map_err(convert)?;
                src_slots.push(Some(sl));
            } else {
                src_slots.push(None);
            }
        }
        for i in 0..sources.len() {
            if let Some(ref sl) = src_slots[i] {
                emit_pulled_projection_zeros::<F, EF>(&pulled, k, sl, &mut |eq| {
                    aux.add_zero_eq(eq)
                });
                if let Some(j) = alias_of[i] {
                    let sl_j = src_slots[j].as_ref().unwrap();
                    for l in 0..k {
                        let mut eq = AuxExpr::zero();
                        eq.add_unmasked_base(EF::one(), sl.masked[l], sl.offset + l);
                        eq.add_unmasked_base(-EF::one(), sl_j.masked[l], sl_j.offset + l);
                        aux.add_zero_eq(eq);
                    }
                }
            }
        }
        for (ci, (req_idx, c)) in challenges.iter().enumerate() {
            let expected_p = prefix(&cur_r, requests[*req_idx].config.logical_len());
            let mut p_eq = cur_p_exprs[ci].clone();
            p_eq.constant -= expected_p;
            aux.add_zero_eq(p_eq);

            let mut q_eq = cur_q_exprs[ci].clone();
            q_eq.constant -= c.r;
            if let Some(Some(vl)) = virtual_linear.get(*req_idx) {
                q_eq.constant -= c.powers[0] * EF::from_base(vl.constant);
                for &(coeff, slot) in &vl.terms {
                    add_pulled_source_elem::<F, EF>(
                        &mut q_eq,
                        -(c.powers[0] * EF::from_base(coeff)),
                        &pulled,
                        k,
                        src_slots[slot].as_ref().unwrap(),
                    );
                }
            } else {
                for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                    add_pulled_source_elem::<F, EF>(
                        &mut q_eq,
                        -w,
                        &pulled,
                        k,
                        src_slots[slot].as_ref().unwrap(),
                    );
                }
            }
            aux.add_zero_eq(q_eq);
        }
        child.append_message(
            b"LogUp-GKR hvzk terminal sources v1",
            &proof.masked_source_values,
        );

        let delta: EF = child.get_challenge(b"LogUp-GKR hvzk committed mult batch delta");
        let mult_vars = total_entries.next_power_of_two().ilog2().max(4) as usize;
        let mut inv_weights = build_committed_mult_weights::<F, EF>(
            requests,
            &rep_req,
            &group_challenges,
            delta,
            mult_vars,
        )?;
        inv_weights.truncate(total_entries);
        for w in &mut inv_weights {
            *w *= delta;
        }
        aux.set_mult_weights(mult_stage, inv_weights.clone(), proof.mult_tilde_claim)
            .map_err(convert)?;
        child.append_message(
            b"LogUp-GKR hvzk mult tilde claim v1",
            &proof.mult_tilde_claim,
        );
        emit_mult_rhs_eq::<F, EF>(
            requests,
            &rep_req,
            &req_to_group,
            &sum_slots,
            delta,
            &inv_weights,
            r_mult_off,
            proof.mult_tilde_claim,
            &mut |eq| aux.add_zero_eq(eq),
        );
        finish_child(parent, &mut child);

        let pp0 = sources[reps[0]].parameters;
        let mut norm_query_opt = None;
        let mut masked_per_rep = Vec::with_capacity(reps.len());
        let mut offsets_per_rep = Vec::with_capacity(reps.len());
        for &idx in &reps {
            let (q, v) = pp0
                .normalize_claim(pulled.query.clone(), proof.masked_source_values[idx].clone())
                .map_err(convert)?;
            if norm_query_opt.is_none() {
                norm_query_opt = Some(q);
            }
            let sl = src_slots[idx].as_ref().unwrap();
            masked_per_rep.push(vec![v]);
            offsets_per_rep.push(vec![sl.offset]);
        }
        Ok((
            reps,
            vec![norm_query_opt.unwrap()],
            masked_per_rep,
            offsets_per_rep,
        ))
    }
}
