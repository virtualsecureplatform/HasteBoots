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
    prove_zk_masked_with_virtual_statistics::<F, EF, H, P, R>(
        parent,
        helper,
        sources,
        requests,
        &[],
        blowup,
        initial_queries,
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
    let n = helper.num_vars();
    let masks: Vec<zk::ZkLayerMask<EF>> = (1..n)
        .map(|k| zk::ZkLayerMask::<EF>::random::<F, _>(k, rng))
        .collect();
    let (mask_root, mask_state, layer_sums, m_vars, params_zk) =
        zk::commit_zk_layer_masks::<F, EF, H, R>(&masks, blowup, initial_queries, rng)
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
    let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
    zk_t.append_message(b"LogUp-GKR HyperPlonk ZK mask open v1", &mask_root);
    let mask_proof = zk::open_zk_layer_masks::<F, EF, H, R>(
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
    Ok(ZkMaskedProof { inner, mask_proof })
}

fn prove_inner<F, EF, H, P, R>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    requests: &[Request<F>],
    virtual_linear: &[Option<VirtualLinear<F>>],
    statistics: &mut ProverStatistics,
    _rng: &mut R,
    zk_cfg: Option<(&[zk::ZkLayerMask<EF>], &[EF], H::Output)>,
) -> Result<(Proof<F, EF, P::MultiRootProof>, Vec<Vec<EF>>), Error>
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
                for b in start..end {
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
                        for b in start..mid1 {
                            let w = tail_eq[b];
                            let q0_0 = q0v[2 * b];
                            let dq0 = q0v[2 * b + 1];
                            let q1_0 = q1v[2 * b];
                            let dq1 = q1v[2 * b + 1];
                            sp0 += w * (q1_0 + q0_0);
                            sq0 += w * (q0_0 * q1_0);
                            sqinf += w * (dq0 * dq1);
                            if need_g1 {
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

    // 6. Authenticate all used original source tables in ONE multi-root opening at `pulled.query`.
    let timer = std::time::Instant::now();
    let reps = unique_used_sources::<F, H, P>(&public, &used, &source_values)?;
    let pp0 = sources[reps[0]].parameters;
    let mut norm_query_opt = None;
    let mut roots = Vec::with_capacity(reps.len());
    let mut states = Vec::with_capacity(reps.len());
    let mut values_per_root = Vec::with_capacity(reps.len());
    for &idx in &reps {
        let (q, v) = pp0
            .normalize_claim(pulled.query.clone(), source_values[idx].clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        roots.push(sources[idx].commitment);
        states.push(sources[idx].state);
        values_per_root.push(vec![v]);
    }
    let norm_query = norm_query_opt.unwrap();
    let source_opening = pp0
        .open_multi_root(parent, &roots, &states, &[norm_query], &values_per_root)
        .map_err(convert)?;
    statistics.openings += timer.elapsed();

    Ok((
        Proof {
            multiplicities,
            top_evals,
            layers,
            source_values,
            source_opening,
        },
        all_rhos,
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
    let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
    zk_t.append_message(
        b"LogUp-GKR HyperPlonk ZK mask open v1",
        &proof.mask_proof.mask_commitment,
    );
    zk::verify_zk_layer_masks::<F, EF, H>(
        &mut zk_t,
        &all_rhos,
        blowup,
        initial_queries,
        &proof.mask_proof,
    )
    .map_err(|e| error(&e))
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
    let mut roots = Vec::with_capacity(reps.len());
    let mut values_per_root = Vec::with_capacity(reps.len());
    for &idx in &reps {
        let (q, v) = pp0
            .normalize_claim(pulled.query.clone(), proof.source_values[idx].clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        roots.push(sources[idx].commitment);
        values_per_root.push(vec![v]);
    }
    let norm_query = norm_query_opt.unwrap();
    pp0.verify_multi_root(
        parent,
        &roots,
        &[norm_query],
        &values_per_root,
        &proof.source_opening,
    )
    .map_err(convert)?;
    Ok(all_rhos)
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

    impl<EF: Field> ZkLayerMask<EF> {
        /// Sample a fresh uniform random separable degree-3 mask over `EF`.
        pub fn random<F: NTTField, R: Rng + CryptoRng>(num_vars: usize, rng: &mut R) -> Self
        where
            EF: AbstractExtensionField<F>,
        {
            let mut sample_ef = || -> EF {
                EF::from_base_fn(|_| {
                    let v: u64 = rng.random();
                    F::from(v as usize)
                })
            };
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

        /// Exact `O(1)` univariate cubic contribution of `g` at sumcheck round `round`,
        /// given `prefix_eval = c0 + sum_{j < round} (a_j r_j + b_j r_j^2 + d_j r_j^3)`
        /// and `suffix_sum = sum_{j > round} (a_j + b_j + d_j)`.
        pub fn round_poly(&self, round: usize, prefix_eval: EF, suffix_sum: EF) -> CubicPoly<EF> {
            let k = self.terms.len();
            let rem = k - 1 - round;
            let scale_full = pow2_ef::<EF>(rem);
            let scale_half = if rem == 0 {
                EF::zero()
            } else {
                pow2_ef::<EF>(rem - 1)
            };
            let [a, b, d] = self.terms[round];
            CubicPoly {
                c0: scale_full * prefix_eval + scale_half * suffix_sum,
                c1: scale_full * a,
                c2: scale_full * b,
                c3: scale_full * d,
            }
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

    /// Build the batched extension-field linear weight table for `sum_k gamma^k g_k(points[k])`
    /// over the base-field flattened coefficient vector.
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
        let mut pos = 0usize;
        let mut g_pow = EF::one();
        for pt in points {
            let lw = ZkLayerMask::<EF>::eval_weights(pt);
            for coeff_w in lw {
                let scaled = g_pow * coeff_w;
                for &b_i in &basis {
                    weights[pos] = scaled * b_i;
                    pos += 1;
                }
            }
            g_pow *= gamma;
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
        if masks.is_empty() {
            return Err("empty zk masks".into());
        }
        let (base_evals, m_vars) = flatten_masks_base::<F, EF>(masks);
        let params_zk = WhirParams::<F, EF>::new(m_vars + 1, blowup, initial_queries)
            .map_err(|e| e.to_string())?;
        let (comm, state) =
            whir::commit_zk::<F, EF, H, R>(&params_zk, &base_evals, rng).map_err(|e| e.to_string())?;
        let layer_sums: Vec<EF> = masks.iter().map(|m| m.hypercube_sum()).collect();
        Ok((comm.root, state, layer_sums, m_vars, params_zk))
    }

    /// Open pre-committed ZK layer masks at the actual sumcheck challenge points `points`.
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
            b"HyperPlonk ZK LogUp-GKR masks v1",
            &(mask_commitment, &layer_sums, &layer_evals),
        );
        let gamma: EF = transcript.get_challenge(b"HyperPlonk ZK mask batch gamma");
        let weights = batched_mask_weights::<F, EF>(points, gamma, m_vars);
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &ev in &layer_evals {
            claim += g_pow * ev;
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
        if masks.len() != points.len() || masks.is_empty() {
            return Err("mask/point count mismatch".into());
        }
        let (base_evals, m_vars) = flatten_masks_base::<F, EF>(masks);
        let params_zk = WhirParams::<F, EF>::new(m_vars + 1, blowup, initial_queries)
            .map_err(|e| e.to_string())?;
        let (comm, state) =
            whir::commit_zk::<F, EF, H, R>(&params_zk, &base_evals, rng).map_err(|e| e.to_string())?;
        let layer_sums: Vec<EF> = masks.iter().map(|m| m.hypercube_sum()).collect();
        let layer_evals: Vec<EF> = masks
            .iter()
            .zip(points)
            .map(|(m, pt)| m.eval(pt))
            .collect();
        transcript.append_message(
            b"HyperPlonk ZK LogUp-GKR masks v1",
            &(comm.root, &layer_sums, &layer_evals),
        );
        let gamma: EF = transcript.get_challenge(b"HyperPlonk ZK mask batch gamma");
        let weights = batched_mask_weights::<F, EF>(points, gamma, m_vars);
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &ev in &layer_evals {
            claim += g_pow * ev;
            g_pow *= gamma;
        }
        let whir_zk_proof =
            whir::prove_zk::<F, EF, H, R>(&params_zk, transcript, &state, &weights, claim, rng)
                .map_err(|e| e.to_string())?;
        Ok(ZkLayerMaskProof {
            mask_commitment: comm.root,
            layer_sums,
            layer_evals,
            whir_zk_proof,
        })
    }

    /// Verify a batched ZK layer-mask opening proof.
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
        if proof.layer_sums.len() != points.len()
            || proof.layer_evals.len() != points.len()
            || points.is_empty()
        {
            return Err("zk mask proof shape mismatch".into());
        }
        let total_ef: usize = points.iter().map(|pt| 1 + 3 * pt.len()).sum();
        let m_vars = (total_ef * EF::D).next_power_of_two().ilog2().max(4) as usize;
        let params_zk = WhirParams::<F, EF>::new(m_vars + 1, blowup, initial_queries)
            .map_err(|e| e.to_string())?;
        transcript.append_message(
            b"HyperPlonk ZK LogUp-GKR masks v1",
            &(proof.mask_commitment, &proof.layer_sums, &proof.layer_evals),
        );
        let gamma: EF = transcript.get_challenge(b"HyperPlonk ZK mask batch gamma");
        let weights = batched_mask_weights::<F, EF>(points, gamma, m_vars);
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &ev in &proof.layer_evals {
            claim += g_pow * ev;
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

            // Verify every layer's closed-form O(1) round_poly satisfies exact sumcheck recurrence!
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
