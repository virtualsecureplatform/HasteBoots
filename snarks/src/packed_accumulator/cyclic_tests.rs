//! Exercise the release layout without allocating the complete prover tables.
use super::*;
use algebra::{Field, Goldilocks as F};

fn matrix(s: usize) -> Matrix<F> {
    Matrix::new(
        8,
        (0..64)
            .map(|j| F::new(((s * 133 + j * j + 47) as u64).wrapping_mul(0xdceb_38ea_3052_1463)))
            .collect(),
    )
    .unwrap()
}

fn encode<T: Serialize>(x: &T) -> Vec<u8> {
    bincode::serde::encode_to_vec(x, bincode::config::standard()).unwrap()
}

#[test]
fn ordered_queries_and_each_response_lane() {
    let shape = Shape::new(1024, 728).unwrap();
    let base: Vec<_> = (0..18)
        .map(|i| MatrixPair {
            zero: matrix(i * 2),
            one: matrix(i * 2 + 1),
        })
        .collect();
    let (queries, products) = virtual_cmux_queries(&shape, 8, &base).unwrap();
    let identity = Matrix::identity(8).unwrap();
    let selector_at = |one, m| {
        let z = Matrix::new(8, vec![F::new(0); 64]).unwrap();
        if one {
            MatrixPair { zero: z, one: m }
        } else {
            MatrixPair { zero: m, one: z }
        }
    };
    let mut reference = vec![base.clone()];
    for row in [0, 727] {
        let mut p = base.clone();
        for j in 0..10 {
            p[7 + j] = selector_at(row & (1 << j) != 0, identity.clone());
        }
        reference.push(p);
    }
    let mut low = identity.clone();
    for j in 0..10 {
        let mut p = base.clone();
        for k in 0..j {
            p[7 + k] = selector_at(false, identity.clone());
        }
        p[7 + j] = selector_at(true, base[7 + j].zero.mul(&low).unwrap());
        reference.push(p);
        low = base[7 + j].one.mul(&low).unwrap();
    }
    let mut wrap = reference[1].clone();
    wrap[7] = selector_at(false, low.clone());
    reference.push(wrap);
    assert!(encode(&queries) == encode(&reference));
    assert!(encode(&products) == encode(&vec![&reference[0], &reference[2]]));

    let initial: Vec<_> = (0..2048).map(|x| F::from(13usize * x + 2)).collect();
    let final_acc: Vec<_> = (0..2048).map(|x| F::from(31usize * x + 19)).collect();
    let first = coefficient_values(&shape, 8, &base, &initial).unwrap();
    let last = coefficient_values(&shape, 8, &base, &final_acc).unwrap();
    let final_weight = (0..10).fold(identity.clone(), |weight, i| {
        let pair = &base[7 + i];
        let m = if 727 & (1 << i) == 0 {
            &pair.zero
        } else {
            &pair.one
        };
        m.mul(&weight).unwrap()
    });
    let mut claims = vec![vec![F::new(0); 8]; 14];
    let mut sums = [vec![F::new(0); 8], vec![F::new(0); 8]];
    claims[1] = mix_halves(&base, &first, &identity).unwrap();
    claims[2] = mix_halves(&base, &last, &identity).unwrap();
    let a = mix_halves(&base, &first, &low).unwrap();
    let b = mix_halves(&base, &last, &final_weight).unwrap();
    claims[13] = a.iter().zip(b).map(|(&x, y)| x - y).collect();
    let check = |rows: &[Vec<F>], delta: &[Vec<F>; 2]| {
        check_virtual_cmux(&shape, &initial, &final_acc, &base, rows, delta)
    };
    check(&claims, &sums).unwrap();
    for i in 0..16 {
        for j in 0..8 {
            let cell = if i < 14 {
                &mut claims[i][j]
            } else {
                &mut sums[i - 14][j]
            };
            let orig = *cell;
            *cell += F::new(1);
            assert!(
                check(&claims, &sums).is_err(),
                "unconstrained cell ({i}, {j})"
            );
            if i < 14 {
                claims[i][j] = orig;
            } else {
                sums[i - 14][j] = orig;
            }
        }
    }
    assert!(matching_width(&claims, 8));
    claims[13].pop();
    assert!(!matching_width(&claims, 8));
}
