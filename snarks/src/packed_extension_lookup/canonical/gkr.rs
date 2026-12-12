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
use crate::packed_opening_batch::{CanonicalOpeningBatch, CanonicalProof as Authentication};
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
    fn eval(&self, x: EF) -> EF {
        self.c0 + x * (self.c1 + x * (self.c2 + x * self.c3))
    }

    #[inline]
    fn boolean_sum(&self) -> EF {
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

/// Complete batched LogUp-GKR proof with zero helper commitments or helper openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F: Field, EF: Field, B> {
    /// Per-request multiplicities, fixed before compression challenges.
    pub multiplicities: Vec<Vec<F>>,
    /// Top layer (`k = 1`) projective outputs `[p_1(0), p_1(1), q_1(0), q_1(1)]` per request.
    pub top_evals: Vec<[EF; 4]>,
    /// GKR layer proofs for `k = 1..n-1`.
    pub layers: Vec<LayerProof<EF>>,
    /// One common-query claim per original source registry slot at terminal point `r_n`.
    pub source_values: Vec<Vec<F>>,
    /// Used source obligations, authenticated once at `r_n`.
    pub source_opening: Authentication<B>,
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

fn used_slots<F>(sources: usize, requests: &[Request<F>]) -> Vec<bool> {
    let mut used = vec![false; sources];
    for r in requests {
        for &slot in &r.source_slots {
            used[slot] = true;
        }
    }
    used
}

fn source_claims<F, H, P>(
    parent: &mut Transcript<F>,
    registry: &mut CanonicalOpeningBatch<'_, F, H, P>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    used: &[bool],
    query: &[algebra::matrix_weighted::MatrixPair<F>],
    values: &[Vec<F>],
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let mut representatives: Vec<(usize, H::Output)> = Vec::new();
    for (i, source) in sources.iter().enumerate() {
        if !used[i] {
            continue;
        }
        let context = source.parameters.context().map_err(convert)?;
        if let Some((j, _)) = representatives
            .iter()
            .find(|(j, c)| *c == context && sources[*j].commitment.root == source.commitment.root)
        {
            if values[*j] != values[i] {
                return Err(error("inconsistent gkr source alias"));
            }
        } else {
            registry
                .push(parent, i, query.to_vec(), values[i].clone())
                .map_err(convert)?;
            representatives.push((i, context));
        }
    }
    Ok(())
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
) -> Result<Proof<F, EF, P::BatchProof>, Error>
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
    _rng: &mut R,
) -> Result<Proof<F, EF, P::BatchProof>, Error>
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
    let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, &public, requests)?;
    let mut registry = CanonicalOpeningBatch::<F, H, P>::new(parent, &public).map_err(convert)?;
    let used = used_slots(sources.len(), requests);

    for (table, source) in witness.iter().zip(sources) {
        table.validate().map_err(convert)?;
        if table.num_vars() != source.parameters.num_vars() || table.width() != k {
            return Err(error("gkr lookup source witness shape"));
        }
    }

    // 1. Compute multiplicities in parallel across all requests.
    let raw_multiplicities: Vec<Vec<F>> = requests
        .par_iter()
        .map(|request| {
            let index: HashMap<_, _> = request
                .config
                .table()
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, t)| (t, i))
                .collect();
            let mut counts = vec![F::zero(); request.config.table().len()];
            let mut tuple = vec![F::zero(); request.source_slots.len()];
            for row in 0..request.config.logical_len() {
                for (value, &slot) in tuple.iter_mut().zip(&request.source_slots) {
                    *value = witness[slot].values()[row];
                }
                let at = *index
                    .get(tuple.as_slice())
                    .ok_or_else(|| error("gkr lookup tuple outside public table"))?;
                counts[at] += F::one();
            }
            Ok(counts)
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
    //    Leaf layer `n`: p_n[j] = 1_{j < logical_len}, q_n[j] = r + g(j).
    let leaf_q: Vec<Vec<EF>> = challenges
        .par_iter()
        .map(|(req_idx, c)| {
            let mut q = vec![c.r; size];
            for (&slot, &power) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
                for (out, &v) in q.iter_mut().zip(witness[slot].values()) {
                    *out += power * v;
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

    let inv_two = EF::one() / (EF::one() + EF::one());
    let mut layers = Vec::with_capacity(n.saturating_sub(1));

    // 4. Layers k = 1 .. n - 1: batched `eq`-tensor factored degree-3 sumchecks.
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

        let cur_len = 1usize << layer;
        // Split layer+1 tables into even (bit_0 = 0) and odd (bit_0 = 1) halves of length `2^layer`.
        let (mut p0_vecs, mut p1_vecs, mut q0_vecs, mut q1_vecs): (
            Vec<Vec<EF>>,
            Vec<Vec<EF>>,
            Vec<Vec<EF>>,
            Vec<Vec<EF>>,
        ) = if layer + 1 == n {
            let mut p0s = Vec::with_capacity(count);
            let mut p1s = Vec::with_capacity(count);
            let mut q0s = Vec::with_capacity(count);
            let mut q1s = Vec::with_capacity(count);
            let built: Vec<_> = challenges
                .par_iter()
                .enumerate()
                .map(|(ci, (req_idx, _))| {
                    let logical_len = requests[*req_idx].config.logical_len();
                    let qn = &leaf_q[ci];
                    let mut p0 = vec![EF::zero(); cur_len];
                    let mut p1 = vec![EF::zero(); cur_len];
                    let mut q0 = vec![EF::zero(); cur_len];
                    let mut q1 = vec![EF::zero(); cur_len];
                    for x in 0..cur_len {
                        if 2 * x < logical_len {
                            p0[x] = EF::one();
                        }
                        if 2 * x + 1 < logical_len {
                            p1[x] = EF::one();
                        }
                        q0[x] = qn[2 * x];
                        q1[x] = qn[2 * x + 1];
                    }
                    (p0, p1, q0, q1)
                })
                .collect();
            for (p0, p1, q0, q1) in built {
                p0s.push(p0);
                p1s.push(p1);
                q0s.push(q0);
                q1s.push(q1);
            }
            (p0s, p1s, q0s, q1s)
        } else {
            let built: Vec<_> = (0..count)
                .into_par_iter()
                .map(|ci| {
                    let pc = &tree_p[layer + 1][ci];
                    let qc = &tree_q[layer + 1][ci];
                    let mut p0 = vec![EF::zero(); cur_len];
                    let mut p1 = vec![EF::zero(); cur_len];
                    let mut q0 = vec![EF::zero(); cur_len];
                    let mut q1 = vec![EF::zero(); cur_len];
                    for x in 0..cur_len {
                        p0[x] = pc[2 * x];
                        p1[x] = pc[2 * x + 1];
                        q0[x] = qc[2 * x];
                        q1[x] = qc[2 * x + 1];
                    }
                    (p0, p1, q0, q1)
                })
                .collect();
            let mut p0s = Vec::with_capacity(count);
            let mut p1s = Vec::with_capacity(count);
            let mut q0s = Vec::with_capacity(count);
            let mut q1s = Vec::with_capacity(count);
            for (p0, p1, q0, q1) in built {
                p0s.push(p0);
                p1s.push(p1);
                q0s.push(q0);
                q1s.push(q1);
            }
            (p0s, p1s, q0s, q1s)
        };

        let eq_tables = build_suffix_eq_tables(&cur_r);
        let mut eq_prefix = EF::one();
        let mut sumcheck = Vec::with_capacity(layer);
        let mut rhos = Vec::with_capacity(layer);

        for round in 0..layer {
            let half = 1usize << (layer - 1 - round);
            let tail_eq = &eq_tables[layer - 1 - round];
            // Compute degree-2 inner evaluations G(0), G(1), G(2) in parallel.
            let (g0, g1, g2) = if half >= 1024 {
                (0..half)
                    .into_par_iter()
                    .map(|b| {
                        let w = tail_eq[b];
                        let mut s0 = EF::zero();
                        let mut s1 = EF::zero();
                        let mut s2 = EF::zero();
                        for ci in 0..count {
                            let ap = alpha_p[ci];
                            let aq = alpha_q[ci];
                            let p0_0 = p0_vecs[ci][2 * b];
                            let p0_1 = p0_vecs[ci][2 * b + 1];
                            let p1_0 = p1_vecs[ci][2 * b];
                            let p1_1 = p1_vecs[ci][2 * b + 1];
                            let q0_0 = q0_vecs[ci][2 * b];
                            let q0_1 = q0_vecs[ci][2 * b + 1];
                            let q1_0 = q1_vecs[ci][2 * b];
                            let q1_1 = q1_vecs[ci][2 * b + 1];

                            s0 += ap * (p0_0 * q1_0 + p1_0 * q0_0) + aq * (q0_0 * q1_0);
                            s1 += ap * (p0_1 * q1_1 + p1_1 * q0_1) + aq * (q0_1 * q1_1);

                            let p0_2 = p0_1 + p0_1 - p0_0;
                            let p1_2 = p1_1 + p1_1 - p1_0;
                            let q0_2 = q0_1 + q0_1 - q0_0;
                            let q1_2 = q1_1 + q1_1 - q1_0;
                            s2 += ap * (p0_2 * q1_2 + p1_2 * q0_2) + aq * (q0_2 * q1_2);
                        }
                        (w * s0, w * s1, w * s2)
                    })
                    .reduce(
                        || (EF::zero(), EF::zero(), EF::zero()),
                        |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
                    )
            } else {
                let mut g0 = EF::zero();
                let mut g1 = EF::zero();
                let mut g2 = EF::zero();
                for b in 0..half {
                    let w = tail_eq[b];
                    let mut s0 = EF::zero();
                    let mut s1 = EF::zero();
                    let mut s2 = EF::zero();
                    for ci in 0..count {
                        let ap = alpha_p[ci];
                        let aq = alpha_q[ci];
                        let p0_0 = p0_vecs[ci][2 * b];
                        let p0_1 = p0_vecs[ci][2 * b + 1];
                        let p1_0 = p1_vecs[ci][2 * b];
                        let p1_1 = p1_vecs[ci][2 * b + 1];
                        let q0_0 = q0_vecs[ci][2 * b];
                        let q0_1 = q0_vecs[ci][2 * b + 1];
                        let q1_0 = q1_vecs[ci][2 * b];
                        let q1_1 = q1_vecs[ci][2 * b + 1];

                        s0 += ap * (p0_0 * q1_0 + p1_0 * q0_0) + aq * (q0_0 * q1_0);
                        s1 += ap * (p0_1 * q1_1 + p1_1 * q0_1) + aq * (q0_1 * q1_1);

                        let p0_2 = p0_1 + p0_1 - p0_0;
                        let p1_2 = p1_1 + p1_1 - p1_0;
                        let q0_2 = q0_1 + q0_1 - q0_0;
                        let q1_2 = q1_1 + q1_1 - q1_0;
                        s2 += ap * (p0_2 * q1_2 + p1_2 * q0_2) + aq * (q0_2 * q1_2);
                    }
                    g0 += w * s0;
                    g1 += w * s1;
                    g2 += w * s2;
                }
                (g0, g1, g2)
            };

            // Multiply degree-2 G(X) by linear factor eq_prefix * eq(cur_r[round], X).
            let a0 = g0;
            let a2 = (g2 - g1 - g1 + g0) * inv_two;
            let a1 = g1 - a0 - a2;

            let r_j = cur_r[round];
            let l0 = eq_prefix * (EF::one() - r_j);
            let l1 = eq_prefix * (r_j + r_j - EF::one());

            let poly = CubicPoly {
                c0: l0 * a0,
                c1: l0 * a1 + l1 * a0,
                c2: l0 * a2 + l1 * a1,
                c3: l1 * a2,
            };
            debug_assert_eq!(poly.boolean_sum(), claim);

            child.append_message(
                b"LogUp-GKR sumcheck poly v1",
                &(layer as u64, round as u64, &poly),
            );
            let rho: EF = child.get_challenge(b"LogUp-GKR sumcheck rho");
            claim = poly.eval(rho);
            eq_prefix *= eq_scalar(r_j, rho);
            sumcheck.push(poly);
            rhos.push(rho);

            // Fold p0, p1, q0, q1 in parallel across requests.
            if half >= 1024 {
                p0_vecs.par_iter_mut().for_each(|v| fold_in_place(v, rho, half));
                p1_vecs.par_iter_mut().for_each(|v| fold_in_place(v, rho, half));
                q0_vecs.par_iter_mut().for_each(|v| fold_in_place(v, rho, half));
                q1_vecs.par_iter_mut().for_each(|v| fold_in_place(v, rho, half));
            } else {
                for ci in 0..count {
                    fold_in_place(&mut p0_vecs[ci], rho, half);
                    fold_in_place(&mut p1_vecs[ci], rho, half);
                    fold_in_place(&mut q0_vecs[ci], rho, half);
                    fold_in_place(&mut q1_vecs[ci], rho, half);
                }
            }
        }

        let child_evals: Vec<[EF; 4]> = (0..count)
            .map(|ci| [p0_vecs[ci][0], p1_vecs[ci][0], q0_vecs[ci][0], q1_vecs[ci][0]])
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
        for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
            let applied = pulled.apply(&source_values[slot], k).map_err(convert)?;
            g_val += w * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
        }
        if cur_q_claims[ci] != c.r + g_val {
            return Err(error("gkr terminal denominator claim mismatch"));
        }
    }

    child.append_message(b"LogUp-GKR terminal sources v1", &source_values);
    finish_child(parent, &mut child);
    statistics.terminal_evaluation += timer.elapsed();

    // 6. Authenticate ONLY the original source tables at `pulled.query` (zero helper openings!).
    let timer = std::time::Instant::now();
    source_claims::<F, H, P>(
        parent,
        &mut registry,
        &public,
        &used,
        &pulled.query,
        &source_values,
    )?;
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    let source_opening = registry.prove(parent, &states).map_err(convert)?;
    statistics.openings += timer.elapsed();

    Ok(Proof {
        multiplicities,
        top_evals,
        layers,
        source_values,
        source_opening,
    })
}

#[inline]
fn fold_in_place<EF: Field>(v: &mut Vec<EF>, r: EF, half: usize) {
    for i in 0..half {
        let left = v[2 * i];
        v[i] = left + r * (v[2 * i + 1] - left);
    }
    v.truncate(half);
}

/// Verify a batched LogUp-GKR proof (`refs/2023-1284.pdf`, Section 3.2).
pub fn verify<F, EF, H, P>(
    parent: &mut Transcript<F>,
    helper: &P,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    requests: &[Request<F>],
    proof: &Proof<F, EF, P::BatchProof>,
) -> Result<(), Error>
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
    let (n, k, count) = preflight::<F, EF, H, P>(parent, helper, sources, requests)?;
    let mut registry = CanonicalOpeningBatch::<F, H, P>::new(parent, sources).map_err(convert)?;
    let used = used_slots(sources.len(), requests);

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

        // Check final sumcheck evaluation against `child_evals`.
        let eq_val = cur_r
            .iter()
            .zip(&rhos)
            .fold(EF::one(), |acc, (&a, &b)| acc * eq_scalar(a, b));
        let mut inner_val = EF::zero();
        for ci in 0..count {
            let [p0, p1, q0, q1] = lp.child_evals[ci];
            inner_val += alpha_p[ci] * (p0 * q1 + p1 * q0) + alpha_q[ci] * (q0 * q1);
        }
        if eq_val * inner_val != claim {
            return Err(error("gkr layer terminal sumcheck check failed"));
        }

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
        for (&slot, &w) in requests[*req_idx].source_slots.iter().zip(&c.powers) {
            let applied = pulled.apply(&proof.source_values[slot], k).map_err(convert)?;
            g_val += w * bridge::element::<F, EF>(k, &applied).map_err(convert)?;
        }
        if cur_q_claims[ci] != c.r + g_val {
            return Err(error("gkr terminal denominator check failed"));
        }
    }

    child.append_message(b"LogUp-GKR terminal sources v1", &proof.source_values);
    finish_child(parent, &mut child);
    source_claims::<F, H, P>(
        parent,
        &mut registry,
        sources,
        &used,
        &pulled.query,
        &proof.source_values,
    )?;
    registry
        .verify(parent, &proof.source_opening)
        .map_err(convert)
}
