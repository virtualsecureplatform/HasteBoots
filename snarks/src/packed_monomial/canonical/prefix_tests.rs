use super::*;
use algebra::{Field, Goldilocks as F, matrix_weighted::Matrix};

fn encode<T: Serialize + ?Sized>(v: &T) -> Vec<u8> {
    bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
}

fn scalar(j: usize) -> F {
    let p = F::MODULUS_VALUE;
    let values = [p, p + 1, 0, 1, p - 1, 2, u64::MAX, p / 2, 1234, 13, 257];
    F::new(values[j % values.len()])
}

fn pairs(width: usize, count: usize) -> Vec<MatrixPair<F>> {
    let make = |seed| {
        Matrix::new(
            width,
            (0..width * width).map(|i| scalar(i + seed)).collect(),
        )
        .unwrap()
    };
    (0..count)
        .map(|i| MatrixPair {
            zero: make(2 * i),
            one: make(2 * i + 1),
        })
        .collect()
}

#[test]
fn exact_queries_and_repeated_input() {
    for (n, width, padded) in [
        (16usize, 1usize, 1usize),
        (16, 16, 2),
        (32, 4, 8),
        (1024, 8, 1024),
    ] {
        let c = (n / width).ilog2() as usize;
        let r = padded.ilog2() as usize;
        let q = pairs(width, c + r + 1);
        let earlier = prefix_gt_round_queries(n, padded, width, &q).unwrap();
        assert_eq!(earlier.len(), r);
        for (bit, query) in earlier.iter().enumerate() {
            let mut expected = q.clone();
            for p in &mut expected[c..c + bit] {
                let cells = p
                    .zero
                    .values()
                    .iter()
                    .zip(p.one.values())
                    .map(|(&x, &y)| x + y)
                    .collect();
                let sum = Matrix::new(width, cells).unwrap();
                *p = MatrixPair {
                    zero: sum.clone(),
                    one: sum,
                };
            }
            expected[c + bit] = MatrixPair {
                zero: q[c + bit].one.clone(),
                one: Matrix::new(width, vec![F::new(0); width * width]).unwrap(),
            };
            assert_eq!(encode(query), encode(&expected));
        }
        let sum = sum_all_rounds_query(n, padded, width, &q[..c], q.last().unwrap()).unwrap();
        let mut expected = q.clone();
        let id = Matrix::identity(width).unwrap();
        expected[c..c + r].fill(MatrixPair {
            zero: id.clone(),
            one: id,
        });
        assert_eq!(encode(&sum), encode(&expected));

        let initial: Vec<_> = (0..2 * n)
            .map(|j| if j < n { F::new(0) } else { scalar(j) })
            .collect();
        let native = ntt_table::<F>(n).unwrap();
        let mut high = initial[n..].to_vec();
        native.transform_slice(&mut high);
        let mut repeated = initial[..n].repeat(padded);
        repeated.extend(high.repeat(padded));
        let original = PackedTable::new(q.len(), width, repeated)
            .unwrap()
            .evaluate(&q)
            .unwrap();
        let actual = eval_init_ntt_at_query(n, padded, width, &initial, &q).unwrap();
        assert_eq!(encode(&actual), encode(&original));

        assert!(prefix_gt_round_queries(n, padded, width, &q[1..]).is_err());
        assert!(sum_all_rounds_query(n, padded, width, &q[..c + 1], q.last().unwrap()).is_err());
        assert!(eval_init_ntt_at_query(n, padded, width, &initial[1..], &q).is_err());
    }
}

#[test]
fn padded_gate_axis_and_short_rows() {
    for k in [1usize, 2, 3, 4, 9, 1023, 1024] {
        let size = k.next_power_of_two();
        let width = 8;
        let q = pairs(width, size.ilog2() as usize);
        let mut rows: Vec<Vec<_>> = (0..k)
            .map(|g| (0..width).map(|i| scalar(7 * g + i)).collect())
            .collect();
        let mut flat: Vec<_> = rows.iter().flatten().copied().collect();
        flat.resize(size * width, F::new(0));
        let expected = PackedTable::new(q.len(), width, flat)
            .unwrap()
            .evaluate(&q)
            .unwrap();
        let actual = fold_gate_vectors_with_pairs(width, &rows, &q).unwrap();
        assert_eq!(encode(&actual), encode(&expected));
        if k > 1 {
            rows[k - 1].pop();
            assert!(fold_gate_vectors_with_pairs(width, &rows, &q).is_err());
        }
        assert!(fold_gate_vectors_with_pairs(width, &[], &q).is_err());
    }
}

#[test]
fn reject_malformed_shapes_before_evaluating_gates() {
    let gates = 3;
    let rows = |n| vec![vec![vec![F::new(0); 8]; n]; gates];
    for group in 0..3 {
        for bad_gate in 0..gates {
            for change in 0..6 {
                let mut proof = FusedPrefixMonomialProof {
                    product: ZeroProof {
                        first: Vec::new(),
                        rest: sumcheck::packed::PackedProof { rounds: Vec::new() },
                    },
                    co2d_gt_ntt_values: rows(10),
                    digit_a_ntt_values: rows(8),
                    digit_b_ntt_values: rows(8),
                };
                let check =
                    |p: &FusedPrefixMonomialProof<F>| prefix::checked_groups(p, gates, 8, 10, 8);
                check(&proof).unwrap();
                let v = match group {
                    0 => &mut proof.co2d_gt_ntt_values,
                    1 => &mut proof.digit_a_ntt_values,
                    _ => &mut proof.digit_b_ntt_values,
                };
                let last = v[bad_gate].len() - 1;
                match change {
                    0 => {
                        v.remove(bad_gate);
                    }
                    1 => v.push(v[bad_gate].clone()),
                    2 => {
                        v[bad_gate].pop();
                    }
                    3 => v[bad_gate].push(vec![F::new(0); 8]),
                    4 => {
                        v[bad_gate][last].pop();
                    }
                    _ => v[bad_gate][0].push(F::new(0)),
                }
                assert!(check(&proof).is_err());
            }
        }
    }
}
