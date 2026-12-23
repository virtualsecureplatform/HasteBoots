//! Experimental sparse BatchFold reduction for unmasked deferred LiftWHIR.
//! Adapted from ePrint 2026/2878 §7. The factors are *separate* MLEs:
//! their product is quadratic in each variable, even for a Boolean dot product.
//! Stage weights may encode general matrix queries, including adjoint NTTs.
use super::*;
use rayon::prelude::*;

/// A single sumcheck for requested (stage, table, physical row) triples.
/// Only the final common-point claims are sent for all rows.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchFoldProof<F, E, O> {
    /// Same physical claims as in the ordinary deferred proof.
    pub row_evals: Vec<Vec<Vec<Vec<F>>>>,
    /// Constant and quadratic coefficients. The running sum fixes the linear term.
    pub rounds: Vec<[E; 2]>,
    /// Common-point MLE evaluations in table and physical-row order.
    pub openings: Vec<Vec<E>>,
    /// Authentication of the common-point evaluations.
    pub lift_proof: whir::LiftMultiRootProof<F, E, O>,
}

/// Sparse degree-2 sumcheck Single-Point Claim Aggregation for deferred `Plain` WHIR
/// (e.g., Role-2 key-switch across 1 or `K` batched PBS gates, eliminating `O(K^2)` `cross_evals`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PlainBatchFoldProof<F, E, O> {
    /// Constant and quadratic coefficients per sumcheck round (`p.num_vars` rounds).
    pub rounds: Vec<[E; 2]>,
    /// Common-point MLE evaluations `table_u(r^*)` for each committed table `u`.
    pub openings: Vec<E>,
    /// Shared multi-root WHIR authentication of `openings` at `eq(r^*, .)`.
    pub shared_proof: whir::SharedMultiRootProof<F, E, O>,
}

// Sparse support comes from the verifier's stages and layouts, never the proof.
struct Term<E> {
    table: usize,
    row: usize,
    scale: E,
}

fn statement<F: NTTField, E: AbstractExtensionField<F>>(
    stages: &[DeferredStageClaim<F>],
    layouts: &[LiftRowLayout],
    claims: &[Vec<Vec<Vec<F>>>],
    width: usize,
    gamma: E,
    rho: E,
) -> (Vec<Vec<Term<E>>>, E) {
    let mut scale = E::one();
    let mut sum = E::zero();
    let mut support = Vec::with_capacity(stages.len());
    for (stage, values) in stages.iter().zip(claims) {
        let mut terms = Vec::new();
        for (&table, queries) in stage.table_indices.iter().zip(values) {
            for row in 0..layouts[table].phys_rows {
                // The lane selector is the low address. Read the packed
                // coefficients directly, without a separate unpacked oracle.
                let mut value = E::zero();
                for v in queries.iter().rev() {
                    for &lane in v[row * width..(row + 1) * width].iter().rev() {
                        value = value * gamma + E::from_base(lane);
                    }
                }
                sum += scale * value;
                terms.push(Term { table, row, scale });
                scale *= rho;
            }
        }
        support.push(terms);
    }
    (support, sum)
}

fn mix<F, E, H>(terms: &[Term<E>], states: &[&whir::LiftState<F, E, H>], len: usize) -> Vec<E>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    let scales: Vec<_> = terms.iter().map(|t| t.scale).collect();
    let rows: Vec<_> = terms
        .iter()
        .map(|t| &states[t.table].evals[t.row * len..(t.row + 1) * len])
        .collect();
    let mut out = vec![E::zero(); len];
    const TILE: usize = 512;
    out.par_chunks_mut(TILE).enumerate().for_each_init(
        || Vec::with_capacity(rows.len()),
        |slices, (i, dst)| {
            let start = i * TILE;
            slices.clear();
            slices.extend(rows.iter().map(|row| &row[start..start + dst.len()]));
            E::combine_base_rows(dst, &scales, slices);
        },
    );
    out
}

fn round<E: Field>(pairs: &[(Vec<E>, Vec<E>)]) -> [E; 2] {
    let add = |[a, b]: [E; 2], [x, y]: [E; 2]| [a + x, b + y];
    let zero = || [E::zero(); 2];
    let eval = |(a, b): (&[E], &[E])| -> [E; 2] {
        let (s0, s2) = E::sumcheck_quad_pairs(a, b);
        [s0, s2]
    };
    if pairs[0].0.len() < 4096 {
        return pairs.iter().map(|(a, b)| eval((a, b))).fold(zero(), add);
    }
    pairs
        .par_iter()
        .map(|(a, b)| {
            a.par_chunks(2048)
                .zip(b.par_chunks(2048))
                .map(eval)
                .reduce(zero, add)
        })
        .reduce(zero, add)
}

fn bind<E: Field>(v: &mut Vec<E>, x: E) {
    let half = v.len() / 2;
    if half >= 16384 {
        let out: Vec<E> = v
            .par_chunks_exact(2 * 2048)
            .flat_map_iter(|chunk| {
                chunk.chunks_exact(2).map(move |pair| {
                    let a = pair[0];
                    a + x * (pair[1] - a)
                })
            })
            .collect();
        if out.len() == half {
            *v = out;
            return;
        }
    }
    for j in 0..half {
        let a = v[2 * j];
        v[j] = a + x * (v[2 * j + 1] - a);
    }
    v.truncate(half);
}

/// Streaming L2-cache-tiled Round-0 sumcheck over base-field rows (ZERO full-length `Vec<E>` alloc).
fn round0_stream<F, E, H>(
    terms: &[Vec<Term<E>>],
    weights: &[Vec<E>],
    states: &[&whir::LiftState<F, E, H>],
    len: usize,
) -> [E; 2]
where
    F: NTTField,
    E: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    const TILE: usize = 1024; // even-aligned (512 pairs), L2-resident
    let add = |[a, b]: [E; 2], [x, y]: [E; 2]| [a + x, b + y];
    let zero = || [E::zero(); 2];
    let num_tiles = len / TILE;
    terms
        .iter()
        .zip(weights.iter())
        .map(|(stage_terms, w)| {
            let scales: Vec<E> = stage_terms.iter().map(|t| t.scale).collect();
            let rows: Vec<&[F]> = stage_terms
                .iter()
                .map(|t| &states[t.table].evals[t.row * len..(t.row + 1) * len])
                .collect();
            (0..num_tiles)
                .into_par_iter()
                .fold(
                    || (vec![E::zero(); TILE], Vec::with_capacity(rows.len()), [E::zero(); 2]),
                    |(mut buf, mut slices, acc), ti| {
                        let start = ti * TILE;
                        buf.fill(E::zero());
                        slices.clear();
                        slices.extend(rows.iter().map(|row| &row[start..start + TILE]));
                        E::combine_base_rows(&mut buf, &scales, &slices);
                        let (s0, s2) = E::sumcheck_quad_pairs(&buf, &w[start..start + TILE]);
                        (buf, slices, [acc[0] + s0, acc[1] + s2])
                    },
                )
                .map(|(_, _, acc)| acc)
                .reduce(zero, add)
        })
        .fold(zero(), add)
}

/// Fused L2-tiled `mix` + Round-0 `bind(x0)` writing directly into `len / 2` elements!
fn mix_and_bind0<F, E, H>(
    terms: &[Term<E>],
    states: &[&whir::LiftState<F, E, H>],
    len: usize,
    x0: E,
) -> Vec<E>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    const TILE_HALF: usize = 512;
    const TILE: usize = 2 * TILE_HALF;
    let half = len / 2;
    let scales: Vec<E> = terms.iter().map(|t| t.scale).collect();
    let rows: Vec<&[F]> = terms
        .iter()
        .map(|t| &states[t.table].evals[t.row * len..(t.row + 1) * len])
        .collect();
    let mut out = vec![E::zero(); half];
    out.par_chunks_mut(TILE_HALF)
        .enumerate()
        .for_each_init(
            || (vec![E::zero(); TILE], Vec::with_capacity(rows.len())),
            |(buf, slices), (ti, dst)| {
                let src_start = ti * TILE;
                let src_len = dst.len() * 2;
                let b = &mut buf[..src_len];
                b.fill(E::zero());
                slices.clear();
                slices.extend(rows.iter().map(|row| &row[src_start..src_start + src_len]));
                E::combine_base_rows(b, &scales, slices);
                for (o, pair) in dst.iter_mut().zip(b.chunks_exact(2)) {
                    let a0 = pair[0];
                    *o = a0 + x0 * (pair[1] - a0);
                }
            },
        );
    out
}

fn challenge<E: Field + Serialize>(
    child: &mut Transcript<E>,
    sum: &mut E,
    step: usize,
    coeff: [E; 2],
) -> E {
    child.append_message(
        b"LiftWHIR sparse BatchFold polynomial v1",
        &(step as u64, coeff),
    );
    let x = child.get_challenge(b"LiftWHIR sparse BatchFold variable v1");
    *sum = whir::projective_sumcheck_poly(*sum, coeff[0], coeff[1]).eval(x);
    x
}

fn final_cube<E: Field>(point: &[E], prefix: &[E], remaining: usize) -> Result<Vec<E>, Error> {
    if prefix.len() + remaining != point.len() {
        return Err(Error("BatchFold final cube dimension"));
    }
    let mut scale = E::one();
    for (&r, &x) in point.iter().zip(prefix) {
        scale *= r * x + (E::one() - r) * (E::one() - x);
    }
    let mut cube = whir::build_eq_table(&point[prefix.len()..]);
    for v in &mut cube {
        *v *= scale;
    }
    Ok(cube)
}

/// Virtual coefficient query on consecutive packed blocks (retained for unit equivalence test).
#[cfg(test)]
fn unpack<F: NTTField, E: AbstractExtensionField<F>>(row: &[F], lo: &[E], hi: &[E]) -> E {
    debug_assert_eq!(lo.len() * hi.len(), row.len());
    row.chunks_exact(lo.len())
        .zip(hi)
        .fold(E::zero(), |sum, (block, &h)| {
            sum + h * E::dot_base(lo, block)
        })
}

pub(super) fn prove<F, E, H>(
    lp: &whir::LiftParameters<F, E>,
    child: &mut Transcript<E>,
    states: &[&whir::LiftState<F, E, H>],
    stages: &[DeferredStageClaim<F>],
    layouts: &[LiftRowLayout],
    row_evals: Vec<Vec<Vec<Vec<F>>>>,
    weights: Vec<Vec<E>>,
    width: usize,
    gamma: E,
) -> Result<BatchFoldProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let rho = child.get_challenge(b"LiftWHIR sparse BatchFold row v1");
    let (terms, mut sum) = statement(stages, layouts, &row_evals, width, gamma, rho);
    let vars = lp.inner.num_vars;
    let len = 1usize << vars;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let (mut pairs, start_step) = if vars >= 1 && len >= 4096 && len % 1024 == 0 {
        let coeff0 = round0_stream(&terms, &weights, states, len);
        let x0 = challenge(child, &mut sum, 0, coeff0);
        rounds.push(coeff0);
        point.push(x0);
        let pairs: Vec<(Vec<E>, Vec<E>)> = weights
            .into_iter()
            .zip(terms.iter())
            .map(|(mut w, t)| {
                let a = mix_and_bind0(t, states, len, x0);
                bind(&mut w, x0);
                w.shrink_to_fit();
                (a, w)
            })
            .collect();
        (pairs, 1usize)
    } else {
        let pairs: Vec<_> = weights
            .into_par_iter()
            .zip(terms.par_iter())
            .map(|(w, t)| (mix(t, states, len), w))
            .collect();
        (pairs, 0usize)
    };
    for step in start_step..vars {
        let coeff = round(&pairs);
        let x = challenge(child, &mut sum, step, coeff);
        rounds.push(coeff);
        point.push(x);
        if pairs[0].0.len() >= 32768 {
            for (a, b) in &mut pairs {
                bind(a, x);
                bind(b, x);
            }
        } else if pairs[0].0.len() >= 4096 {
            pairs.par_iter_mut().for_each(|(a, b)| {
                bind(a, x);
                bind(b, x);
            });
        } else {
            for (a, b) in &mut pairs {
                bind(a, x);
                bind(b, x);
            }
        }
    }
    let end = pairs.iter().fold(E::zero(), |v, (a, b)| v + a[0] * b[0]);
    if end != sum {
        return Err(Error("BatchFold inconsistent row claim"));
    }
    drop(pairs);
    // Build `eq` once and evaluate all physical rows via flat work-stealing `E::dot_base`
    // (`goldilocks_dot_base_160`: 1 reduction per coordinate across the entire row instead of 32).
    let eq = whir::build_eq_table(&point);
    let mut row_offsets = Vec::with_capacity(states.len());
    let mut flat_tasks: Vec<(usize, usize)> = Vec::new();
    for (t, st) in states.iter().enumerate() {
        row_offsets.push(flat_tasks.len());
        let pr = st.evals.len() / len;
        for r in 0..pr {
            flat_tasks.push((t, r));
        }
    }
    let flat_openings: Vec<E> = flat_tasks
        .par_iter()
        .map(|&(t, r)| E::dot_base(&eq, &states[t].evals[r * len..(r + 1) * len]))
        .collect();
    let openings: Vec<Vec<E>> = states
        .iter()
        .enumerate()
        .map(|(t, st)| {
            let pr = st.evals.len() / len;
            flat_openings[row_offsets[t]..row_offsets[t] + pr].to_vec()
        })
        .collect();
    // LiftWHIR still needs a single common weight vector for authentication.
    let lift_proof = whir::lift_prove_multi_root::<F, E, H>(lp, child, states, eq, &openings)?;
    Ok(BatchFoldProof {
        row_evals,
        rounds,
        openings,
        lift_proof,
    })
}

pub(super) fn verify<F, E, H>(
    params: &Parameters<F, E>,
    lp: &whir::LiftParameters<F, E>,
    child: &mut Transcript<E>,
    commitments: &[whir::Commitment<H::Output>],
    stages: &[DeferredStageClaim<F>],
    layouts: &[LiftRowLayout],
    claims: &[Vec<Vec<Vec<F>>>],
    queries: &[Vec<Vec<MatrixPair<F>>>],
    gamma: E,
    proof: &BatchFoldProof<F, E, H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    if proof.rounds.len() != lp.inner.num_vars
        || proof.openings.len() != layouts.len()
        || proof
            .openings
            .iter()
            .zip(layouts)
            .any(|(o, l)| o.len() != l.phys_rows)
    {
        return Err(Error("BatchFold proof dimensions"));
    }
    let rho = child.get_challenge(b"LiftWHIR sparse BatchFold row v1");
    let (support, mut sum) = statement(stages, layouts, claims, params.width, gamma, rho);
    let point: Vec<_> = proof
        .rounds
        .iter()
        .enumerate()
        .map(|(step, &coeff)| challenge(child, &mut sum, step, coeff))
        .collect();
    let low = params.logical_vars - lp.lift_vars;
    let mut terminal = E::zero();
    for (s, terms) in support.iter().enumerate() {
        let refs: Vec<_> = queries[s].iter().map(|q| &q[..low]).collect();
        let weight = params.eval_batched_weights_on_final_cube_with_ntt(
            low,
            lp.inner.num_vars,
            0,
            &refs,
            gamma,
            &point,
            stages[s].ntt_poly_size,
        )?[0];
        let row = terms.iter().fold(E::zero(), |v, t| {
            v + t.scale * proof.openings[t.table][t.row]
        });
        terminal += weight * row;
    }
    if terminal != sum {
        return Err(Error("BatchFold terminal equation"));
    }
    whir::lift_verify_multi_root::<F, E, H, _>(
        lp,
        child,
        commitments,
        &proof.openings,
        &proof.lift_proof,
        |prefix| final_cube(&point, prefix, lp.inner.final_vars),
    )
}

fn plain_statement<F: NTTField, E: AbstractExtensionField<F>>(
    stages: &[DeferredStageClaim<F>],
    canon_stage_values: &[Vec<Vec<Vec<F>>>],
    gamma: E,
    rho: E,
) -> (Vec<Vec<(usize, E)>>, E) {
    let mut scale = E::one();
    let mut sum = E::zero();
    let mut support = Vec::with_capacity(stages.len());
    for (stage, stage_vals) in stages.iter().zip(canon_stage_values) {
        let mut terms = Vec::with_capacity(stage.table_indices.len());
        for (pos, &u) in stage.table_indices.iter().enumerate() {
            let mut claim = E::zero();
            let mut gp = E::one();
            for value in &stage_vals[pos] {
                for &v in value {
                    claim += gp * E::from_base(v);
                    gp *= gamma;
                }
            }
            sum += scale * claim;
            terms.push((u, scale));
            scale *= rho;
        }
        support.push(terms);
    }
    (support, sum)
}

pub(super) fn prove_plain<F, E, H>(
    p: &whir::Parameters<F, E>,
    child: &mut Transcript<E>,
    states: &[&whir::State<F, H>],
    stages: &[DeferredStageClaim<F>],
    canon_stage_values: &[Vec<Vec<Vec<F>>>],
    weights: Vec<Vec<E>>,
    gamma: E,
) -> Result<PlainBatchFoldProof<F, E, H::Output>, Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let rho = child.get_challenge(b"WHIR plain sparse BatchFold table v1");
    let (support, mut sum) = plain_statement::<F, E>(stages, canon_stage_values, gamma, rho);
    let vars = p.num_vars;
    let len = 1usize << vars;
    let mut pairs: Vec<(Vec<E>, Vec<E>)> = weights
        .into_par_iter()
        .zip(support.par_iter())
        .map(|(w, terms)| {
            let scales: Vec<E> = terms.iter().map(|&(_, sc)| sc).collect();
            let rows: Vec<&[F]> = terms
                .iter()
                .map(|&(u, _)| states[u].evals.as_slice())
                .collect();
            let mut mixed = vec![E::zero(); len];
            E::combine_base_rows(&mut mixed, &scales, &rows);
            (mixed, w)
        })
        .collect();
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for step in 0..vars {
        let coeff = round(&pairs);
        let x = challenge(child, &mut sum, step, coeff);
        rounds.push(coeff);
        point.push(x);
        let fold = |(a, b): &mut (Vec<E>, Vec<E>)| {
            bind(a, x);
            bind(b, x);
        };
        if pairs[0].0.len() >= 4096 {
            pairs.par_iter_mut().for_each(fold);
        } else {
            pairs.iter_mut().for_each(fold);
        }
    }
    let end = pairs.iter().fold(E::zero(), |v, (a, b)| v + a[0] * b[0]);
    if end != sum {
        return Err(Error("PlainBatchFold inconsistent table claim"));
    }
    drop(pairs);
    let eq = whir::build_eq_table(&point);
    let openings: Vec<E> = states
        .par_iter()
        .map(|st| E::dot_base(&eq, &st.evals))
        .collect();
    let shared_proof =
        whir::prove_shared_multi_root::<F, E, H>(p, child, states, eq, &openings)?;
    Ok(PlainBatchFoldProof {
        rounds,
        openings,
        shared_proof,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_plain<F, E, H>(
    params: &Parameters<F, E>,
    p: &whir::Parameters<F, E>,
    child: &mut Transcript<E>,
    commitments: &[whir::Commitment<H::Output>],
    stages: &[DeferredStageClaim<F>],
    canon_stage_values: &[Vec<Vec<Vec<F>>>],
    queries: &[Vec<Vec<MatrixPair<F>>>],
    gamma: E,
    proof: &PlainBatchFoldProof<F, E, H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    if proof.rounds.len() != p.num_vars || proof.openings.len() != commitments.len() {
        return Err(Error("PlainBatchFold proof dimensions"));
    }
    let rho = child.get_challenge(b"WHIR plain sparse BatchFold table v1");
    let (support, mut sum) = plain_statement::<F, E>(stages, canon_stage_values, gamma, rho);
    let point: Vec<_> = proof
        .rounds
        .iter()
        .enumerate()
        .map(|(step, &coeff)| challenge(child, &mut sum, step, coeff))
        .collect();
    let mut terminal = E::zero();
    for (s, terms) in support.iter().enumerate() {
        let refs: Vec<&[MatrixPair<F>]> = queries[s].iter().map(Vec::as_slice).collect();
        let weight = params.eval_batched_weights_on_final_cube_with_ntt(
            params.logical_vars,
            p.num_vars,
            0,
            &refs,
            gamma,
            &point,
            stages[s].ntt_poly_size,
        )?[0];
        let tbl = terms
            .iter()
            .fold(E::zero(), |v, &(u, sc)| v + sc * proof.openings[u]);
        terminal += weight * tbl;
    }
    if terminal != sum {
        return Err(Error("PlainBatchFold terminal equation"));
    }
    whir::verify_shared_multi_root::<F, E, H, _>(
        p,
        child,
        commitments,
        &proof.openings,
        &proof.shared_proof,
        |prefix| final_cube(&point, prefix, p.final_vars),
    )
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::utils::hash::Shake256Hash as H;
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    use num_traits::One;
    use rand::{SeedableRng, rngs::StdRng};

    fn query(seed: usize) -> Vec<MatrixPair<F>> {
        (0..12)
            .map(|i| {
                let matrix = |b: usize| {
                    Matrix::new(
                        4,
                        (0..16)
                            .map(|j| F::from(1 + seed + 17 * i + 23 * j + b))
                            .collect(),
                    )
                    .unwrap()
                };
                MatrixPair {
                    zero: matrix(0),
                    one: matrix(19),
                }
            })
            .collect()
    }

    #[test]
    fn packed_coefficient_queries_agree_with_flat_mle() {
        let n = 1usize << 13;
        let row: Vec<_> = (0..n).map(|j| F::from(j * j + 71)).collect();
        let point: Vec<_> = (0..13)
            .map(|j| E::from_base_fn(|k| F::from(43 + j * j + 7 * k)))
            .collect();
        let expected = E::dot_base(&whir::build_eq_table(&point), &row);
        for cut in [0, 2, 5, 10, 13] {
            let lo = whir::build_eq_table(&point[..cut]);
            let hi = whir::build_eq_table(&point[cut..]);
            assert_eq!(unpack(&row, &lo, &hi), expected);
        }
        // Boolean selectors recover the actual coefficient, including the
        // first and last coefficient of the last polynomial.
        for pos in [0usize, 1023, 1024, 7168, 8191] {
            let bits: Vec<_> = (0..13)
                .map(|j| E::from_base(F::from((pos >> j) & 1)))
                .collect();
            let lo = whir::build_eq_table(&bits[..10]);
            let hi = whir::build_eq_table(&bits[10..]);
            assert_eq!(unpack(&row, &lo, &hi), E::from_base(row[pos]));
        }
    }

    #[test]
    fn sparse_opening_binds_rows_stages_and_schedule() {
        let original = Parameters::<F, E>::new(12, 4, 4, 24).unwrap();
        let cfg = bincode::config::standard();
        let old = (
            original.logical_vars,
            original.width,
            original.lane_vars,
            &original.base_modulus,
            original.extension_degree,
            &original.basis_products,
            original.zk_blinding,
            &original.inner,
        );
        assert_eq!(
            bincode::serde::encode_to_vec(&original, cfg).unwrap(),
            bincode::serde::encode_to_vec(old, cfg).unwrap()
        );
        let mut p = original.clone();
        p.enable_batchfold().unwrap();
        assert!(p.clone().with_zk_blinding(true).is_err());
        assert_ne!(p.context_digest::<H>(), original.context_digest::<H>());
        assert!(
            original
                .clone()
                .with_zk_blinding(true)
                .unwrap()
                .enable_batchfold()
                .is_err()
        );
        let layouts = [
            LiftRowLayout::new(
                2,
                vec![Some(1), None, Some(0), Some(1), None, Some(0), None, None],
            )
            .unwrap(),
            LiftRowLayout::dense(8),
        ];
        let tables: Vec<_> = layouts
            .iter()
            .enumerate()
            .map(|(i, l)| {
                let cells = (0..l.phys_rows * 2048)
                    .map(|j| F::from(41 + i * 53 + j * j))
                    .collect::<Vec<_>>();
                PackedTable::new(12, 4, l.expand_row_evals(&cells, 2048).unwrap()).unwrap()
            })
            .collect();
        let mut transformed = tables[1].values().to_vec();
        F::init_ntt_table(5).unwrap();
        let ntt = F::get_ntt_table(5).unwrap();
        for block in transformed.chunks_exact_mut(32) {
            ntt.transform_slice(block);
        }
        let eval = PackedTable::new(12, 4, transformed).unwrap();
        let qs = vec![query(1), query(2)];
        let stages = vec![
            DeferredStageClaim {
                table_indices: vec![1, 0],
                values_per_table: [1, 0]
                    .iter()
                    .map(|&t: &usize| qs.iter().map(|q| tables[t].evaluate(q).unwrap()).collect())
                    .collect(),
                queries: qs,
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: vec![1],
                values_per_table: vec![vec![eval.evaluate(&query(3)).unwrap()]],
                queries: vec![query(3)],
                ntt_poly_size: Some(32),
            },
        ];
        let fresh = || Transcript::<F>::new_classical(&[33; 64]);
        let mut rng = StdRng::seed_from_u64(981);
        let (roots, states) = p
            .commit_group_with_layouts_rng::<H, _>(&tables, &layouts, Some(&mut rng))
            .unwrap();
        let roots = roots.iter().collect::<Vec<_>>();
        let states = states.iter().collect::<Vec<_>>();
        let proof = p
            .open_deferred_multi_root_with_layouts::<H>(
                &mut fresh(),
                &roots,
                &states,
                &stages,
                &layouts,
            )
            .unwrap();
        let check = |proof: &_| {
            p.verify_deferred_multi_root_with_layouts::<H>(
                &mut fresh(),
                &roots,
                &stages,
                &layouts,
                proof,
            )
        };
        check(&proof).unwrap();
        assert!(
            original
                .verify_deferred_multi_root_with_layouts::<H>(
                    &mut fresh(),
                    &roots,
                    &stages,
                    &layouts,
                    &proof
                )
                .is_err()
        );
        let mut changed = stages.clone();
        changed[0].values_per_table[0][0][0] += F::one();
        assert!(
            p.verify_deferred_multi_root_with_layouts::<H>(
                &mut fresh(),
                &roots,
                &changed,
                &layouts,
                &proof
            )
            .is_err()
        );
        for case in 0..9 {
            let mut bad = proof.clone();
            let MultiRootProof::BatchFold(b) = &mut bad else {
                panic!("wrong dispatch")
            };
            assert_eq!(b.rounds.len(), 11);
            assert_eq!((b.openings[0].len(), b.openings[1].len()), (2, 8));
            match case {
                0 => b.rounds[0][0] += E::one(),
                1 => b.rounds[10][1] += E::one(),
                2 => {
                    b.rounds.pop();
                }
                3 => {
                    b.openings[0].pop();
                }
                4 => b.openings[1][0] += E::one(),
                5 => b.row_evals[0][0][1][0] += F::one(),
                6 => b.lift_proof.batch_deep_evals[0][0] += E::one(),
                7 => b.openings.swap(0, 1),
                _ => b.rounds.push([E::one(); 2]),
            }
            assert!(check(&bad).is_err(), "accepted case {case}");
        }
    }

    #[test]
    fn unit_columns_lifted_and_plain_roundtrip_and_halve_columns() {
        let mut p_k1 = Parameters::<F, E>::new(12, 4, 4, 24).unwrap();
        p_k1.enable_batchfold().unwrap();
        let mut p_k0 = Parameters::<F, E>::new(12, 4, 4, 24).unwrap();
        p_k0.enable_batchfold().unwrap();
        p_k0.enable_unit_columns().unwrap();
        assert_eq!(p_k0.whir().folding_factors[0], 0);
        assert_eq!(p_k0.whir().domain_shifts[0], 0);

        let layouts = [LiftRowLayout::dense(8), LiftRowLayout::dense(8)];
        let tables: Vec<_> = (0..2)
            .map(|i| {
                let cells = (0..8 * 2048)
                    .map(|j| F::from(19 + i * 37 + j * 13))
                    .collect::<Vec<_>>();
                PackedTable::new(12, 4, cells).unwrap()
            })
            .collect();
        let q0 = query(7);
        let stages = vec![DeferredStageClaim {
            table_indices: vec![0, 1],
            values_per_table: vec![
                vec![tables[0].evaluate(&q0).unwrap()],
                vec![tables[1].evaluate(&q0).unwrap()],
            ],
            queries: vec![q0],
            ntt_poly_size: None,
        }];
        let fresh = || Transcript::<F>::new_classical(&[55; 64]);
        let mut rng = StdRng::seed_from_u64(404);
        let (r1, s1) = p_k1
            .commit_group_with_layouts_rng::<H, _>(&tables, &layouts, Some(&mut rng))
            .unwrap();
        let proof_k1 = p_k1
            .open_deferred_multi_root_with_layouts::<H>(
                &mut fresh(),
                &r1.iter().collect::<Vec<_>>(),
                &s1.iter().collect::<Vec<_>>(),
                &stages,
                &layouts,
            )
            .unwrap();

        let (r0, s0) = p_k0
            .commit_group_with_layouts_rng::<H, _>(&tables, &layouts, Some(&mut rng))
            .unwrap();
        let r0_refs = r0.iter().collect::<Vec<_>>();
        let s0_refs = s0.iter().collect::<Vec<_>>();
        let proof_k0 = p_k0
            .open_deferred_multi_root_with_layouts::<H>(
                &mut fresh(),
                &r0_refs,
                &s0_refs,
                &stages,
                &layouts,
            )
            .unwrap();
        p_k0.verify_deferred_multi_root_with_layouts::<H>(
            &mut fresh(),
            &r0_refs,
            &stages,
            &layouts,
            &proof_k0,
        )
        .unwrap();

        let MultiRootProof::BatchFold(bf1) = &proof_k1 else {
            panic!("expected BatchFold");
        };
        let MultiRootProof::BatchFold(bf0) = &proof_k0 else {
            panic!("expected BatchFold");
        };
        assert_eq!(bf1.lift_proof.column_values[0][0].len(), 16); // 8 rows * 2^1
        assert_eq!(bf0.lift_proof.column_values[0][0].len(), 8); // 8 rows * 2^0 (halved!)
        assert!(bf0.lift_proof.initial_sumcheck.is_empty());

        // Plain WHIR (Role-2) with k0 = 0 + PlainBatchFold:
        let mut plain_k0 = Parameters::<F, E>::new(7, 4, 4, 24).unwrap();
        plain_k0.enable_any_batchfold().unwrap();
        plain_k0.enable_unit_columns().unwrap();
        assert_eq!(plain_k0.whir().folding_factors[0], 0);
        let ptables: Vec<_> = (0..2)
            .map(|i| {
                let cells = (0..(1 << 9))
                    .map(|j| F::from(11 + i * 29 + j * 5))
                    .collect::<Vec<_>>();
                PackedTable::new(7, 4, cells).unwrap()
            })
            .collect();
        let pq: Vec<_> = query(9).into_iter().take(7).collect();
        let pstages = vec![DeferredStageClaim {
            table_indices: vec![0, 1],
            values_per_table: vec![
                vec![ptables[0].evaluate(&pq).unwrap()],
                vec![ptables[1].evaluate(&pq).unwrap()],
            ],
            queries: vec![pq],
            ntt_poly_size: None,
        }];
        use crate::matrix_weighted::backend::CanonicalPcs;
        let (pr, ps) =
            CanonicalPcs::<F, H>::commit_group(&plain_k0, &ptables, &mut rng).unwrap();
        let pr_refs = pr.iter().collect::<Vec<_>>();
        let ps_refs = ps.iter().collect::<Vec<_>>();
        let pproof = CanonicalPcs::<F, H>::open_deferred_multi_root(
            &plain_k0,
            &mut fresh(),
            &pr_refs,
            &ps_refs,
            &pstages,
        )
        .unwrap();
        let MultiRootProof::PlainBatchFold(pbf) = &pproof else {
            panic!("expected PlainBatchFold");
        };
        assert_eq!(pbf.shared_proof.base_blocks[0][0].len(), 1); // 4x smaller than k0=2!
        CanonicalPcs::<F, H>::verify_deferred_multi_root(
            &plain_k0,
            &mut fresh(),
            &pr_refs,
            &pstages,
            &pproof,
        )
        .unwrap();
    }
}
