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
    let eval = |(a, b): (&[E], &[E])| {
        a.chunks_exact(2)
            .zip(b.chunks_exact(2))
            .fold(zero(), |[v, c], (f, g)| {
                [v + f[0] * g[0], c + (f[1] - f[0]) * (g[1] - g[0])]
            })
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
    for j in 0..v.len() / 2 {
        let a = v[2 * j];
        v[j] = a + x * (v[2 * j + 1] - a);
    }
    v.truncate(v.len() / 2);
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

/// Virtual coefficient query on consecutive packed blocks. The low bits
/// select the coefficient and the high bits select the block. At N=1024
/// both weight vectors fit in 40 KiB for a 2^18-word Goldilocks row.
/// This is the split-field case of ePrint 2026/2878 §3, with no extra oracle.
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
    let mut pairs: Vec<_> = weights
        .into_par_iter()
        .zip(terms.par_iter())
        .map(|(w, t)| (mix(t, states, len), w))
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
        return Err(Error("BatchFold inconsistent row claim"));
    }
    drop(pairs);
    let cut = vars.min(10);
    let lo = whir::build_eq_table(&point[..cut]);
    let hi = whir::build_eq_table(&point[cut..]);
    let openings: Vec<Vec<E>> = states
        .par_iter()
        .map(|st| {
            st.evals
                .par_chunks_exact(len)
                .map(|row| unpack(row, &lo, &hi))
                .collect()
        })
        .collect();
    // LiftWHIR still needs a single common weight vector for authentication.
    let eq = whir::build_eq_table(&point);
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
}
