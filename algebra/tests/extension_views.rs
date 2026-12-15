use algebra::{
    AbstractExtensionField, Goldilocks as F, GoldilocksExtension4, GoldilocksExtension6,
};
use num_traits::{One, Zero};

fn check_views<E: AbstractExtensionField<F>>() {
    for d in 0..E::D {
        let mut expected = vec![F::zero(); E::D];
        expected[d] = F::one();
        assert_eq!(E::monomial(d), E::from_base_slice(&expected));
    }

    // Exercise both sides of the tile boundaries and a nonzero output buffer.
    for n in [0usize, 1, 127, 128, 129, 255, 256, 257] {
        let xs: Vec<_> = (0..n).map(|i| -F::from(i + 1)).collect();
        let ys: Vec<_> = (0..n).map(|i| F::from(3 * i + 2)).collect();
        let a: Vec<_> = (0..n)
            .map(|i| E::from_base_fn(|d| F::from((i + 1) * (d + 2))))
            .collect();
        let b: Vec<_> = a.iter().rev().copied().collect();
        let dot = |ws: &[E]| {
            ws.iter()
                .zip(&xs)
                .fold(E::zero(), |acc, (&w, &x)| acc + w * x)
        };
        assert_eq!(E::dot_base(&a, &xs), dot(&a));
        assert_eq!(E::dot_base_multi(&[&a, &b], &xs), vec![dot(&a), dot(&b)]);

        let c = E::from_base_fn(|d| F::from(d + 3));
        let e = E::from_base_fn(|d| -F::from(2 * d + 1));
        let mut out = a.clone();
        E::combine_base_rows(&mut out, &[c, e], &[&xs, &ys]);
        for i in 0..n {
            assert_eq!(out[i], a[i] + c * xs[i] + e * ys[i]);
        }
    }
}

#[test]
fn goldilocks_extension_views_preserve_lane_order() {
    check_views::<GoldilocksExtension4>();
    check_views::<GoldilocksExtension6>();
}
