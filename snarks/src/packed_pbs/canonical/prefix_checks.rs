//! Final accumulator checks and the ordered tail of V17's opening.
use super::*;
use crate::packed_relation::DeferredClaims;
use crate::virtual_schedule::singleton;
use algebra::PrimeField;
use algebra::matrix_weighted::MatrixPair;

fn difference<F: PrimeField>(initial: &[F], last: &[F]) -> Result<Vec<F>, Error> {
    if initial.len() != last.len() {
        return Err(error("v17 final accumulator length mismatch"));
    }
    let mut out = Vec::with_capacity(last.len());
    let mut j = 0;
    while j < last.len() {
        out.push(last[j] - initial[j]);
        j += 1;
    }
    Ok(out)
}

fn final_value<F: PrimeField>(
    width: usize,
    initial: &[F],
    last: &[F],
    query: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    let diff = difference(initial, last)?;
    let table = PackedTable::new(query.len(), width, diff).map_err(convert)?;
    crate::virtual_queries::evaluate(&table, query).map_err(convert)
}

pub(super) fn final_answers<F, H, P>(
    shape: &acc::Shape,
    pp: &P,
    initials: &[Vec<F>],
    finals: &[Vec<F>],
    mut poly: Vec<MatrixPair<F>>,
    half: MatrixPair<F>,
) -> Result<DeferredClaims<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let width = pp.width();
    let sum = mono::canonical::sum_all_rounds_query(
        shape.polynomial_size(),
        shape.padded_rounds(),
        width,
        &poly,
        &half,
    )
    .map_err(convert)?;
    let queries = singleton(sum);
    poly.push(half);
    let mut rows = Vec::with_capacity(initials.len());
    let mut i = 0;
    while i < initials.len() {
        let v = final_value(width, &initials[i], &finals[i], &poly)?;
        rows.push(singleton(pp.normalize_values(v)));
        i += 1;
    }
    Ok((queries, rows))
}

fn stage<F: PrimeField>(
    table_indices: Vec<usize>,
    data: DeferredClaims<F>,
    ntt_poly_size: Option<usize>,
) -> DeferredStageClaim<F> {
    DeferredStageClaim {
        table_indices,
        queries: data.0,
        values_per_table: data.1,
        ntt_poly_size,
    }
}

fn digit_stage<F: PrimeField>(
    n: usize,
    d: usize,
    borrows: usize,
    start: usize,
    query: Vec<MatrixPair<F>>,
    values: &[Vec<Vec<F>>],
) -> DeferredStageClaim<F> {
    let mut indices = Vec::with_capacity(values.len() * d);
    let mut answers = Vec::with_capacity(values.len() * d);
    let mut g = 0;
    while g < values.len() {
        let mut j = 0;
        while j < d {
            indices.push(remap_role0_prefix_batch_witness(g, d, borrows, start + j));
            answers.push(singleton(values[g][j].clone()));
            j += 1;
        }
        g += 1;
    }
    stage(indices, (singleton(query), answers), Some(n))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn stages<F: PrimeField>(
    n: usize,
    d: usize,
    borrows: usize,
    queries: (
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    earlier: &[Vec<Vec<F>>],
    left: &[Vec<Vec<F>>],
    right: &[Vec<Vec<F>>],
    final_claim: DeferredClaims<F>,
    duplicate: Option<DeferredStageClaim<F>>,
) -> Vec<DeferredStageClaim<F>> {
    let mut product = Vec::with_capacity(earlier.len());
    let mut i = 0;
    while i < earlier.len() {
        product.push(remap_role0_prefix_batch_witness(i, d, borrows, 2 * d));
        i += 1;
    }
    let mut out = Vec::with_capacity(5);
    out.push(stage(
        product.clone(),
        (queries.0, earlier.to_vec()),
        Some(n),
    ));
    out.push(digit_stage(n, d, borrows, 0, queries.1, left));
    out.push(digit_stage(n, d, borrows, d, queries.2, right));
    out.push(stage(product, final_claim, None));
    if let Some(last) = duplicate {
        out.push(last);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks as F, matrix_weighted::Matrix};
    fn pair(x: u64) -> MatrixPair<F> {
        let m = |n| Matrix::diagonal(1, F::new(n)).unwrap();
        MatrixPair {
            zero: m(x),
            one: m(x + 1),
        }
    }

    fn encoded<T: Serialize + ?Sized>(v: &T) -> Vec<u8> {
        bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
    }

    #[test]
    fn queries_and_values_stay_in_submission_order() {
        for gates in [1, 2, 3, 1024] {
            let values = |base: usize, len: usize| -> Vec<Vec<Vec<F>>> {
                (0..gates)
                    .map(|i| {
                        (0..len)
                            .map(|j| vec![F::new((base + 64 * i + j) as u64)])
                            .collect()
                    })
                    .collect()
            };
            let gt = values(16, 10);
            let a = values(0, 8);
            let b = values(8, 8);
            let last = values(32, 1);
            let qs: Vec<_> = (0..10).map(|j| vec![pair(j)]).collect();
            let tail = stages(
                1024,
                8,
                2,
                (qs.clone(), vec![pair(12)], vec![pair(13)]),
                &gt,
                &a,
                &b,
                (vec![vec![pair(18)]], last.clone()),
                None,
            );
            assert_eq!(tail.len(), 4);
            assert_eq!(encoded(&tail[0].queries), encoded(&qs));
            assert_eq!(encoded(&tail[0].values_per_table), encoded(&gt));
            assert_eq!(encoded(&tail[3].values_per_table), encoded(&last));
            assert_eq!(tail[0].table_indices, tail[3].table_indices);
            assert_eq!(
                tail[0].table_indices,
                (0..gates).map(|g| 19 * g + 16).collect::<Vec<_>>()
            );
            assert_eq!(tail[3].ntt_poly_size, None);
            assert_eq!(encoded(&tail[3].queries), encoded(&vec![vec![pair(18)]]));
            for (side, data) in [&a, &b].into_iter().enumerate() {
                let stage = &tail[side + 1];
                assert_eq!(stage.ntt_poly_size, Some(1024));
                assert_eq!(
                    encoded(&stage.queries),
                    encoded(&vec![vec![pair(12 + side as u64)]])
                );
                for (i, row) in data.iter().flatten().enumerate() {
                    assert_eq!(stage.table_indices[i], 19 * (i / 8) + side * 8 + i % 8);
                    assert_eq!(encoded(&stage.values_per_table[i]), encoded(&vec![row]));
                }
            }
        }
    }

    #[test]
    fn difference_folds_in_coefficient_order() {
        let q: Vec<_> = (0..4).map(pair).collect();
        let initial: Vec<_> = (0..16).map(|i| F::new(3 * i + 11)).collect();
        let last: Vec<_> = (0..16).map(|i| F::new(7 * i + 1)).collect();
        let diff = last.iter().zip(&initial).map(|(&f, &i)| f - i).collect();
        let old = PackedTable::new(4, 1, diff).unwrap().evaluate(&q).unwrap();
        let new = final_value(1, &initial, &last, &q).unwrap();
        assert_eq!(encoded(&old), encoded(&new));
        assert!(final_value(1, &initial, &last[1..], &q).is_err());
    }
}
