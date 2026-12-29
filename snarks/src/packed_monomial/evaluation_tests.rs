use super::*;
use algebra::{Field, Goldilocks as F, matrix_weighted::Matrix};

// The previous evaluation used reverse_bits, add_mul and PackedTable::evaluate.
// Compare the raw encoding because lazy residues can have equal field values.
fn previous(plan: &Plan, width: usize, q: &[MatrixPair<F>], delta: bool) -> Vec<F> {
    let n = plan.polynomial_size;
    let c = (n / width).ilog2() as usize;
    let r = plan.padded_rounds.ilog2() as usize;
    let rows = if delta {
        plan.evaluate_delta_rows(width, &q[..c]).unwrap()
    } else {
        let root = ntt_table::<F>(n).unwrap().root();
        let mut out = vec![F::new(0); plan.padded_rounds * width];
        for (i, &rotation) in plan.rotations.iter().enumerate() {
            let phase = power(root, rotation);
            let mut row: Vec<_> = (0..width)
                .map(|j| {
                    power(
                        phase,
                        2 * (j.reverse_bits() >> (usize::BITS - n.ilog2())) + 1,
                    )
                })
                .collect();
            for (bit, pair) in q[..c].iter().enumerate() {
                let mut a = vec![F::new(0); width];
                let mut b = a.clone();
                pair.zero.add_mul(&row, &mut a);
                pair.one.add_mul(&row, &mut b);
                let multiplier = power(phase, 1 << (c - bit));
                for j in 0..width {
                    a[j] += multiplier * b[j];
                }
                row = a;
            }
            out[i * width..(i + 1) * width].copy_from_slice(&row);
        }
        out
    };
    let row = PackedTable::new(r, width, rows)
        .unwrap()
        .evaluate(&q[c..c + r])
        .unwrap();
    let mut out = vec![F::new(0); width];
    q[c + r].zero.add_mul(&row, &mut out);
    q[c + r].one.add_mul(&row, &mut out);
    out
}

#[test]
fn native_public_values_and_order() {
    let p = F::MODULUS_VALUE;
    let scalars = [1, p - 1, p, p + 1, 2, 0, u64::MAX, 731, p / 2];
    let encode = |v: &[F]| bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap();
    for (n, width, count) in [
        (16, 1, 1),
        (16, 16, 2),
        (32, 4, 13),
        (1024, 8, 728),
        (1024, 8, 2048),
    ] {
        let plan = Plan::new(n, (0..count).map(|j| (j * 37) % (2 * n)).collect()).unwrap();
        let make = |seed| {
            Matrix::new(
                width,
                (0..width * width)
                    .map(|j| F::new(scalars[(seed + j) % scalars.len()]))
                    .collect(),
            )
            .unwrap()
        };
        let mut q: Vec<_> = (0..plan.variables(width).unwrap())
            .map(|i| MatrixPair {
                zero: make(2 * i),
                one: make(2 * i + 1),
            })
            .collect();
        for delta in [false, true] {
            let actual = if delta {
                plan.evaluate_delta(width, &q)
            } else {
                plan.evaluate(width, &q)
            };
            assert_eq!(
                encode(&actual.unwrap()),
                encode(&previous(&plan, width, &q, delta))
            );
        }
        q.pop();
        assert!(plan.evaluate(width, &q).is_err());
        assert!(plan.evaluate_delta(width, &q).is_err());
    }
}
