use super::*;
use algebra::{Field, Goldilocks as F};

fn scatter(table: &[F], body: F) -> Vec<F> {
    let n = table.len();
    let p = F::MODULUS_VALUE as u128;
    let twice = 2 * n;
    let switched = ((body.value() as u128 * twice as u128 + p / 2) / p) as usize % twice;
    let rotation = (twice - switched) % twice;
    let mut expected = vec![F::new(0); twice];
    for (j, &value) in table.iter().enumerate() {
        let at = (j + rotation) % twice;
        if at < n {
            expected[n + at] += value;
        } else {
            expected[at] -= value;
        }
    }
    expected
}

#[test]
fn public_accumulator_matches_scatter_word_for_word() {
    let p = F::MODULUS_VALUE;
    let raw = [0, 1, p / 2, p - 1, p, p + 1, u64::MAX];
    let encode = |xs: &[F]| bincode::serde::encode_to_vec(xs, bincode::config::standard()).unwrap();
    for n in [1, 2, 4, 8, 16, 256, 1024] {
        let table: Vec<_> = raw.iter().copied().cycle().take(n).map(F::new).collect();
        for x in raw
            .into_iter()
            .chain((0..2 * n).map(|i| (i as u128 * p as u128 / (2 * n) as u128) as u64))
        {
            let body = F::new(x);
            let actual = initial_accumulator(&table, body).unwrap();
            assert_eq!(encode(&actual), encode(&scatter(&table, body)));
        }
    }
    for n in [0, 3, 1023] {
        assert!(initial_accumulator(&vec![F::new(0); n], F::new(0)).is_err());
    }
}

#[test]
fn switches_round_at_the_boundary_and_keep_mask_order() {
    let p = F::MODULUS_VALUE as u128;
    for after in [2, 16, 512, 2048] {
        for i in 0..after {
            let mid = ((2 * i + 1) as u128 * p - p % 2) / (2 * after) as u128;
            for a in [mid - 1, mid, mid + 1] {
                let value = F::new(a as u64);
                let expected = ((a * after as u128 + p / 2) / p) as usize % after;
                assert_eq!(switch_public_scalar(value, after).unwrap(), expected);
            }
        }
    }
    assert!(switch_public_scalar(F::new(0), 0).is_err());
    let raw = [
        0,
        1,
        F::MODULUS_VALUE,
        u64::MAX,
        1 << 63,
        F::MODULUS_VALUE - 1,
    ];
    for count in [1, 2, 3, 64, 127, 728, 1024] {
        let mask: Vec<_> = raw
            .iter()
            .copied()
            .cycle()
            .take(count)
            .map(F::new)
            .collect();
        let plan = Plan::from_field_mask(1024, &mask).unwrap();
        assert_eq!(plan.padded_rounds(), count.next_power_of_two());
        assert_eq!(plan.rotations().len(), count);
        for (x, &v) in mask.iter().zip(plan.rotations()) {
            assert_eq!(v, ((x.value() as u128 * 2048 + p / 2) / p) as usize % 2048);
        }
    }
    for count in [0, 1, 2, 5, 728, 1024, usize::MAX / 2 + 1, usize::MAX] {
        assert_eq!(
            crate::virtual_queries::padded_rows(count),
            count.checked_next_power_of_two()
        );
    }
}
