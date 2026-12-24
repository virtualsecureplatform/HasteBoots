use crate::{
    BinomialExtensionField, BinomiallyExtendable, Goldilocks, HasTwoAdicBionmialExtension,
    extension::TwoAdicField, field::Field,
};

use num_traits::Zero;

impl BinomiallyExtendable<2> for Goldilocks {
    // Verifiable in Sage with
    // `R.<x> = GF(p)[]; assert (x^2 - 7).is_irreducible()`.
    fn w() -> Self {
        Self::new(7)
    }

    // DTH_ROOT = W^((p - 1)/2).
    fn dth_root() -> Self {
        Self::new(18446744069414584320)
    }

    fn ext_generator() -> [Self; 2] {
        [
            Self::new(18081566051660590251),
            Self::new(16121475356294670766),
        ]
    }
}

impl HasTwoAdicBionmialExtension<2> for Goldilocks {
    const EXT_TWO_ADICITY: usize = 33;

    fn ext_two_adic_generator(bits: usize) -> [Self; 2] {
        assert!(bits <= 33);

        if bits == 33 {
            [Self::zero(), Self(15659105665374529263)]
        } else {
            [Self::two_adic_generator(bits), Self::zero()]
        }
    }
}

/// Extension of Goldilocks field.
pub type GoldilocksExtension = BinomialExtensionField<Goldilocks, 2>;

#[inline(always)]
fn add160(lo: u128, hi: u64, prod: u128) -> (u128, u64) {
    let (lo2, carry) = lo.overflowing_add(prod);
    (lo2, hi + u64::from(carry))
}

type Dot160 = ((u128, u64), (u128, u64));

#[inline(always)]
fn dot_add_160(acc: (u128, u64), w: Goldilocks, x: Goldilocks) -> (u128, u64) {
    add160(acc.0, acc.1, (w.0 as u128) * (x.0 as u128))
}

#[inline(always)]
fn dot_step_160<const D: usize>(
    ws: &[[Goldilocks; D]],
    xs: &[Goldilocks],
    i: usize,
    d: usize,
    wide: bool,
    acc: Dot160,
) -> Dot160 {
    let even = dot_add_160(acc.0, ws[i][d], xs[i]);
    if wide {
        let odd = dot_add_160(acc.1, ws[i + 1][d], xs[i + 1]);
        let even = dot_add_160(even, ws[i + 2][d], xs[i + 2]);
        let odd = dot_add_160(odd, ws[i + 3][d], xs[i + 3]);
        (even, odd)
    } else {
        (even, acc.1)
    }
}

#[inline(always)]
fn dot_finish_160(acc: Dot160) -> Goldilocks {
    let ((a, h), (b, k)) = acc;
    let (lo, hi) = add160(a, h + k, b);
    use crate::modulus::reduce160;
    Goldilocks::new(reduce160(lo, hi))
}

#[inline]
fn dot_rows_160<const D: usize>(
    ws: &[[Goldilocks; D]],
    xs: &[Goldilocks],
    n: usize,
) -> [Dot160; D] {
    let mut acc = [((0u128, 0u64), (0u128, 0u64)); D];
    let mut i = 0;
    while i < n {
        let wide = i + 4 <= n;
        let mut d = 0;
        while d < D {
            acc[d] = dot_step_160(ws, xs, i, d, wide, acc[d]);
            d += 1;
        }
        i += if wide { 4 } else { 1 };
    }
    acc
}

/// Split each group of four products across two independent carry chains.
/// At most 2^30 - 1 products enter a lane before reduction.
#[inline]
fn goldilocks_dot_base_160<const D: usize>(
    ws: &[[Goldilocks; D]],
    xs: &[Goldilocks],
) -> Option<[Goldilocks; D]> {
    let n = ws.len().min(xs.len());
    if n >= (1usize << 30) {
        return None;
    }
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 32
            && (D == 3 || D == 4 || D == 5 || D == 6)
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            if D == 3 {
                let ws3 = unsafe { &*(ws as *const [[Goldilocks; D]] as *const [[Goldilocks; 3]]) };
                let r3 = unsafe { super::simd_avx512::dot_base_ext3_avx512(ws3, xs) };
                return Some(core::array::from_fn(|d| r3[d]));
            } else if D == 4 {
                let ws4 = unsafe { &*(ws as *const [[Goldilocks; D]] as *const [[Goldilocks; 4]]) };
                let r4 = unsafe { super::simd_avx512::dot_base_ext4_avx512(ws4, xs) };
                return Some(core::array::from_fn(|d| r4[d]));
            } else if D == 5 {
                let ws5 = unsafe { &*(ws as *const [[Goldilocks; D]] as *const [[Goldilocks; 5]]) };
                let r5 = unsafe { super::simd_avx512::dot_base_ext5_avx512(ws5, xs) };
                return Some(core::array::from_fn(|d| r5[d]));
            } else if D == 6 {
                let ws6 = unsafe { &*(ws as *const [[Goldilocks; D]] as *const [[Goldilocks; 6]]) };
                let r6 = unsafe { super::simd_avx512::dot_base_ext6_avx512(ws6, xs) };
                return Some(core::array::from_fn(|d| r6[d]));
            }
        }
    }
    let acc = dot_rows_160(ws, xs, n);
    Some(core::array::from_fn(|d| dot_finish_160(acc[d])))
}

#[test]
fn dot_160_matches_per_product_reduction() {
    fn check<const D: usize>() {
        let mut seed = 1234567u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            Goldilocks::new(seed)
        };
        for n in [0usize, 1, 2, 3, 4, 5, 6, 7, 31, 256, 32264] {
            let ws: Vec<[Goldilocks; D]> = (0..n)
                .map(|_| {
                    core::array::from_fn(|d| {
                        if d == 0 {
                            Goldilocks::new(u64::MAX)
                        } else {
                            next()
                        }
                    })
                })
                .collect();
            let xs: Vec<_> = (0..n + 1).map(|_| next()).collect();
            for len in [n.saturating_sub(1), n, n + 1] {
                let mut expected = [Goldilocks::zero(); D];
                for (w, &x) in ws.iter().zip(&xs[..len]) {
                    for d in 0..D {
                        expected[d] += w[d] * x;
                    }
                }
                assert_eq!(goldilocks_dot_base_160(&ws, &xs[..len]), Some(expected));
            }
        }
    }
    check::<4>();
    check::<6>();
}

/// Cache-tiled lazy 160-bit / AVX-512 multi-vector inner product `[sum_i ws_list[k][i] * xs[i]]_k`,
/// streaming `xs` once in L1 tiles.
#[inline]
fn goldilocks_dot_base_multi_160<const D: usize>(
    ws_list: &[&[[Goldilocks; D]]],
    xs: &[Goldilocks],
) -> Option<Vec<[Goldilocks; D]>> {
    use crate::modulus::reduce160;
    let n = xs.len();
    if n >= (1usize << 30) {
        return None;
    }
    let m = ws_list.len();
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 32
            && (D == 3 || D == 4 || D == 5 || D == 6)
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            let mut accs = vec![[Goldilocks::zero(); D]; m];
            const TILE: usize = 512; // 4 KiB of base-field `xs`: 100% L1d-resident across all `m`!
            let mut j0 = 0usize;
            while j0 < n {
                let j1 = (j0 + TILE).min(n);
                let x_tile = &xs[j0..j1];
                for (k, ws) in ws_list.iter().enumerate() {
                    let w_tile = &ws[j0..j1];
                    let part = goldilocks_dot_base_160::<D>(w_tile, x_tile)?;
                    for d in 0..D {
                        accs[k][d] += part[d];
                    }
                }
                j0 = j1;
            }
            return Some(accs);
        }
    }
    let mut lo = vec![[0u128; D]; m];
    let mut hi = vec![[0u64; D]; m];
    let tile = 256usize.min(n).max(1);
    let mut j0 = 0usize;
    while j0 < n {
        let j1 = (j0 + tile).min(n);
        let x_tile = &xs[j0..j1];
        for (k, ws) in ws_list.iter().enumerate() {
            let mut l_acc = lo[k];
            let mut h_acc = hi[k];
            for (w, &x) in ws[j0..j1].iter().zip(x_tile.iter()) {
                let xv = x.0 as u128;
                for d in 0..D {
                    let (l, h) = add160(l_acc[d], h_acc[d], (w[d].0 as u128) * xv);
                    l_acc[d] = l;
                    h_acc[d] = h;
                }
            }
            lo[k] = l_acc;
            hi[k] = h_acc;
        }
        j0 = j1;
    }
    Some(
        (0..m)
            .map(|k| core::array::from_fn(|d| Goldilocks::new(reduce160(lo[k][d], hi[k][d]))))
            .collect(),
    )
}

#[inline(always)]
fn goldilocks_ext_mul_const<const D: usize, const W: i64>(
    a: &[Goldilocks; D],
    b: &[Goldilocks; D],
) -> [Goldilocks; D] {
    let w = Goldilocks::new(W as u64);
    let mut out = [Goldilocks::zero(); D];
    for i in 0..D {
        for j in 0..D {
            let p = a[i] * b[j];
            if i + j < D {
                out[i + j] += p;
            } else {
                out[i + j - D] += w * p;
            }
        }
    }
    out
}

#[inline]
pub(super) fn goldilocks_ext_logup_leaf_r0_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    qn: &[[Goldilocks; D]],
) -> ([Goldilocks; D], [Goldilocks; D], [Goldilocks; D]) {
    let n = tail_eq.len().min(qn.len() / 4);
    let mut sp0 = [Goldilocks::zero(); D];
    let mut sq0 = [Goldilocks::zero(); D];
    let mut sqinf = [Goldilocks::zero(); D];
    for b in 0..n {
        let w = &tail_eq[b];
        let q0_0 = &qn[4 * b];
        let q1_0 = &qn[4 * b + 1];
        let dq0 = ext_sub(&qn[4 * b + 2], q0_0);
        let dq1 = ext_sub(&qn[4 * b + 3], q1_0);
        let qsum = ext_add(*q0_0, *q1_0);
        let qprod = goldilocks_ext_mul_const::<D, W>(q0_0, q1_0);
        let dqprod = goldilocks_ext_mul_const::<D, W>(&dq0, &dq1);
        sp0 = ext_add(sp0, goldilocks_ext_mul_const::<D, W>(w, &qsum));
        sq0 = ext_add(sq0, goldilocks_ext_mul_const::<D, W>(w, &qprod));
        sqinf = ext_add(sqinf, goldilocks_ext_mul_const::<D, W>(w, &dqprod));
    }
    (sp0, sq0, sqinf)
}

#[inline]
pub(super) fn goldilocks_ext_logup_int_r0_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    pc: &[[Goldilocks; D]],
    qc: &[[Goldilocks; D]],
    batch_alpha: &[Goldilocks; D],
) -> ([Goldilocks; D], [Goldilocks; D]) {
    let n = tail_eq.len().min(pc.len() / 4).min(qc.len() / 4);
    let mut s0 = [Goldilocks::zero(); D];
    let mut sinf = [Goldilocks::zero(); D];
    for b in 0..n {
        let w = &tail_eq[b];
        let p0_0 = &pc[4 * b];
        let p1_0 = &pc[4 * b + 1];
        let dp0 = ext_sub(&pc[4 * b + 2], p0_0);
        let dp1 = ext_sub(&pc[4 * b + 3], p1_0);
        let q0_0 = &qc[4 * b];
        let q1_0 = &qc[4 * b + 1];
        let dq0 = ext_sub(&qc[4 * b + 2], q0_0);
        let dq1 = ext_sub(&qc[4 * b + 3], q1_0);
        let p1_aq1 = ext_add(*p1_0, goldilocks_ext_mul_const::<D, W>(batch_alpha, q1_0));
        let t0 = ext_add(
            goldilocks_ext_mul_const::<D, W>(p0_0, q1_0),
            goldilocks_ext_mul_const::<D, W>(q0_0, &p1_aq1),
        );
        let dp1_adq1 = ext_add(dp1, goldilocks_ext_mul_const::<D, W>(batch_alpha, &dq1));
        let tinf = ext_add(
            goldilocks_ext_mul_const::<D, W>(&dp0, &dq1),
            goldilocks_ext_mul_const::<D, W>(&dq0, &dp1_adq1),
        );
        s0 = ext_add(s0, goldilocks_ext_mul_const::<D, W>(w, &t0));
        sinf = ext_add(sinf, goldilocks_ext_mul_const::<D, W>(w, &tinf));
    }
    (s0, sinf)
}

#[inline]
pub(super) fn goldilocks_ext_logup_leaf_proj_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    q0: &[[Goldilocks; D]],
    q1: &[[Goldilocks; D]],
) -> ([Goldilocks; D], [Goldilocks; D], [Goldilocks; D]) {
    let n = tail_eq.len().min(q0.len() / 2).min(q1.len() / 2);
    let mut sp0 = [Goldilocks::zero(); D];
    let mut sq0 = [Goldilocks::zero(); D];
    let mut sqinf = [Goldilocks::zero(); D];
    for b in 0..n {
        let w = &tail_eq[b];
        let q0_0 = &q0[2 * b];
        let dq0 = &q0[2 * b + 1];
        let q1_0 = &q1[2 * b];
        let dq1 = &q1[2 * b + 1];
        let qsum = ext_add(*q0_0, *q1_0);
        let qprod = goldilocks_ext_mul_const::<D, W>(q0_0, q1_0);
        let dqprod = goldilocks_ext_mul_const::<D, W>(dq0, dq1);
        sp0 = ext_add(sp0, goldilocks_ext_mul_const::<D, W>(w, &qsum));
        sq0 = ext_add(sq0, goldilocks_ext_mul_const::<D, W>(w, &qprod));
        sqinf = ext_add(sqinf, goldilocks_ext_mul_const::<D, W>(w, &dqprod));
    }
    (sp0, sq0, sqinf)
}

#[inline]
pub(super) fn goldilocks_ext_logup_proj_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    p0: &[[Goldilocks; D]],
    p1: &[[Goldilocks; D]],
    q0: &[[Goldilocks; D]],
    q1: &[[Goldilocks; D]],
    batch_alpha: &[Goldilocks; D],
) -> ([Goldilocks; D], [Goldilocks; D]) {
    let n = tail_eq
        .len()
        .min(p0.len() / 2)
        .min(p1.len() / 2)
        .min(q0.len() / 2)
        .min(q1.len() / 2);
    let mut s0 = [Goldilocks::zero(); D];
    let mut sinf = [Goldilocks::zero(); D];
    for b in 0..n {
        let w = &tail_eq[b];
        let p0_0 = &p0[2 * b];
        let dp0 = &p0[2 * b + 1];
        let p1_0 = &p1[2 * b];
        let dp1 = &p1[2 * b + 1];
        let q0_0 = &q0[2 * b];
        let dq0 = &q0[2 * b + 1];
        let q1_0 = &q1[2 * b];
        let dq1 = &q1[2 * b + 1];
        let p1_aq1 = ext_add(*p1_0, goldilocks_ext_mul_const::<D, W>(batch_alpha, q1_0));
        let t0 = ext_add(
            goldilocks_ext_mul_const::<D, W>(p0_0, q1_0),
            goldilocks_ext_mul_const::<D, W>(q0_0, &p1_aq1),
        );
        let dp1_adq1 = ext_add(*dp1, goldilocks_ext_mul_const::<D, W>(batch_alpha, dq1));
        let tinf = ext_add(
            goldilocks_ext_mul_const::<D, W>(dp0, dq1),
            goldilocks_ext_mul_const::<D, W>(dq0, &dp1_adq1),
        );
        s0 = ext_add(s0, goldilocks_ext_mul_const::<D, W>(w, &t0));
        sinf = ext_add(sinf, goldilocks_ext_mul_const::<D, W>(w, &tinf));
    }
    (s0, sinf)
}

#[inline]
pub(super) fn goldilocks_ext_fold_pairs_linear_scalar<const D: usize, const W: i64>(
    dst: &mut [[Goldilocks; D]],
    src: &[[Goldilocks; D]],
    alpha: &[Goldilocks; D],
) {
    let n = dst.len().min(src.len() / 2);
    for i in 0..n {
        let a = &src[2 * i];
        let diff = ext_sub(&src[2 * i + 1], a);
        dst[i] = ext_add(*a, goldilocks_ext_mul_const::<D, W>(alpha, &diff));
    }
}

#[inline]
pub(super) fn goldilocks_ext_fold_pairs_linear_inplace_scalar<const D: usize, const W: i64>(
    buf: &mut [[Goldilocks; D]],
    start: usize,
    end: usize,
    alpha: &[Goldilocks; D],
) {
    for i in start..end {
        let a = buf[2 * i];
        let diff = ext_sub(&buf[2 * i + 1], &a);
        buf[i] = ext_add(a, goldilocks_ext_mul_const::<D, W>(alpha, &diff));
    }
}

#[inline]
pub(super) fn goldilocks_ext_dot_stride2_scalar<const D: usize, const W: i64>(
    a: &[[Goldilocks; D]],
    b: &[[Goldilocks; D]],
) -> [Goldilocks; D] {
    let n = a.len().min(b.len().div_ceil(2));
    let mut acc = [Goldilocks::new(0); D];
    for i in 0..n {
        acc = ext_add(acc, goldilocks_ext_mul_const::<D, W>(&a[i], &b[2 * i]));
    }
    acc
}

#[inline]
pub(super) fn goldilocks_ext_dot_quad_diff_scalar<const D: usize, const W: i64>(
    w: &[[Goldilocks; D]],
    cv: &[[Goldilocks; D]],
) -> [Goldilocks; D] {
    let n = w.len().min(cv.len() / 4);
    let mut acc = [Goldilocks::new(0); D];
    for i in 0..n {
        let dv0 = ext_sub(&cv[4 * i + 2], &cv[4 * i]);
        let dv1 = ext_sub(&cv[4 * i + 3], &cv[4 * i + 1]);
        let prod = goldilocks_ext_mul_const::<D, W>(&dv0, &dv1);
        acc = ext_add(acc, goldilocks_ext_mul_const::<D, W>(&w[i], &prod));
    }
    acc
}

#[inline]
pub(super) fn goldilocks_ext_fold_rows_linear_scalar<const D: usize, const W: i64>(
    dst: &mut [[Goldilocks; D]],
    row0: &[[Goldilocks; D]],
    row1: &[[Goldilocks; D]],
    alpha: &[Goldilocks; D],
) {
    let n = dst.len().min(row0.len()).min(row1.len());
    for i in 0..n {
        let a = row0[i];
        let diff = ext_sub(&row1[i], &a);
        dst[i] = ext_add(a, goldilocks_ext_mul_const::<D, W>(alpha, &diff));
    }
}

#[inline]
pub(super) fn goldilocks_ext_mult_gkr_fold_quads_strided_scalar<const D: usize, const W: i64>(
    dst_flat: &mut [[Goldilocks; D]],
    src: &[[Goldilocks; D]],
    stride: usize,
    col_off: usize,
    a_scale: &[Goldilocks; D],
    rho: &[Goldilocks; D],
    start: usize,
    end: usize,
) {
    for lb in start..end {
        let base = 4 * lb;
        let a0 = src[base];
        let b0 = src[base + 1];
        let da = ext_sub(&src[base + 2], &a0);
        let db = ext_sub(&src[base + 3], &b0);
        let fa = ext_add(a0, goldilocks_ext_mul_const::<D, W>(rho, &da));
        let pair_idx = lb * stride + col_off;
        dst_flat[2 * pair_idx] = goldilocks_ext_mul_const::<D, W>(a_scale, &fa);
        dst_flat[2 * pair_idx + 1] = ext_add(b0, goldilocks_ext_mul_const::<D, W>(rho, &db));
    }
}

#[inline]
pub(super) fn goldilocks_ext_sumcheck_tile_pairs_scalar<const D: usize, const W: i64>(
    weights: &[[Goldilocks; D]],
    pairs_flat: &[[Goldilocks; D]],
    count: usize,
) -> ([Goldilocks; D], [Goldilocks; D], [Goldilocks; D]) {
    let row_stride = 2 * count;
    if row_stride == 0 {
        return (
            [Goldilocks::new(0); D],
            [Goldilocks::new(0); D],
            [Goldilocks::new(0); D],
        );
    }
    let num_b = weights.len().min(pairs_flat.len() / (2 * row_stride));
    let mut s0 = [Goldilocks::new(0); D];
    let mut sinf = [Goldilocks::new(0); D];
    for b in 0..num_b {
        let base = 2 * b * row_stride;
        let row0 = &pairs_flat[base..base + row_stride];
        let row1 = &pairs_flat[base + row_stride..base + 2 * row_stride];
        let mut p0 = [Goldilocks::new(0); D];
        let mut pinf = [Goldilocks::new(0); D];
        for i in 0..count {
            let v0_0 = &row0[2 * i];
            let v1_0 = &row0[2 * i + 1];
            let v0_1 = &row1[2 * i];
            let v1_1 = &row1[2 * i + 1];
            p0 = ext_add(p0, goldilocks_ext_mul_const::<D, W>(v0_0, v1_0));
            let dv0 = ext_sub(v0_1, v0_0);
            let dv1 = ext_sub(v1_1, v1_0);
            pinf = ext_add(pinf, goldilocks_ext_mul_const::<D, W>(&dv0, &dv1));
        }
        s0 = ext_add(s0, goldilocks_ext_mul_const::<D, W>(&weights[b], &p0));
        sinf = ext_add(sinf, goldilocks_ext_mul_const::<D, W>(&weights[b], &pinf));
    }
    (s0, [Goldilocks::new(0); D], sinf)
}

#[inline]
pub(super) fn goldilocks_ext_logup_int_r0_parent_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    pp_v: &[[Goldilocks; D]],
    pq_v: &[[Goldilocks; D]],
    pc: &[[Goldilocks; D]],
    qc: &[[Goldilocks; D]],
    batch_alpha: &[Goldilocks; D],
) -> ([Goldilocks; D], [Goldilocks; D], [Goldilocks; D]) {
    let n = tail_eq
        .len()
        .min(pp_v.len() / 2)
        .min(pq_v.len() / 2)
        .min(pc.len() / 4)
        .min(qc.len() / 4);
    let mut sp0 = [Goldilocks::new(0); D];
    let mut sq0 = [Goldilocks::new(0); D];
    let mut sinf = [Goldilocks::new(0); D];
    for b in 0..n {
        let w = &tail_eq[b];
        let base = 4 * b;
        sp0 = ext_add(sp0, goldilocks_ext_mul_const::<D, W>(w, &pp_v[2 * b]));
        sq0 = ext_add(sq0, goldilocks_ext_mul_const::<D, W>(w, &pq_v[2 * b]));
        let dp0 = ext_sub(&pc[base + 2], &pc[base]);
        let dp1 = ext_sub(&pc[base + 3], &pc[base + 1]);
        let dq0 = ext_sub(&qc[base + 2], &qc[base]);
        let dq1 = ext_sub(&qc[base + 3], &qc[base + 1]);
        let dp1_adq1 = ext_add(dp1, goldilocks_ext_mul_const::<D, W>(batch_alpha, &dq1));
        let tinf = ext_add(
            goldilocks_ext_mul_const::<D, W>(&dp0, &dq1),
            goldilocks_ext_mul_const::<D, W>(&dq0, &dp1_adq1),
        );
        sinf = ext_add(sinf, goldilocks_ext_mul_const::<D, W>(w, &tinf));
    }
    (sp0, sq0, sinf)
}

#[inline]
pub(super) fn goldilocks_ext_logup_scaled_leaf_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    alpha_p: &[[Goldilocks; D]],
    u0_vecs: &[&[[Goldilocks; D]]],
    q1_vecs: &[&[[Goldilocks; D]]],
    start: usize,
    end: usize,
) -> ([Goldilocks; D], [Goldilocks; D], [Goldilocks; D]) {
    let count = alpha_p.len().min(u0_vecs.len()).min(q1_vecs.len());
    let mut s0_u = [Goldilocks::new(0); D];
    let mut s0 = [Goldilocks::new(0); D];
    let mut sinf = [Goldilocks::new(0); D];
    for b in start..end {
        let w = &tail_eq[b];
        let mut acc_u0 = [Goldilocks::new(0); D];
        let mut acc0 = [Goldilocks::new(0); D];
        let mut accinf = [Goldilocks::new(0); D];
        for ci in 0..count {
            let ap = alpha_p[ci];
            let u0_0 = u0_vecs[ci][2 * b];
            let u0_1 = u0_vecs[ci][2 * b + 1];
            let q1_0 = q1_vecs[ci][2 * b];
            let q1_1 = q1_vecs[ci][2 * b + 1];
            let du0 = ext_sub(&u0_1, &u0_0);
            let dq1 = ext_sub(&q1_1, &q1_0);
            let ap_u0 = ext_add(ap, u0_0);
            acc_u0 = ext_add(acc_u0, u0_0);
            acc0 = ext_add(acc0, goldilocks_ext_mul_const::<D, W>(&ap_u0, &q1_0));
            accinf = ext_add(accinf, goldilocks_ext_mul_const::<D, W>(&du0, &dq1));
        }
        s0_u = ext_add(s0_u, goldilocks_ext_mul_const::<D, W>(w, &acc_u0));
        s0 = ext_add(s0, goldilocks_ext_mul_const::<D, W>(w, &acc0));
        sinf = ext_add(sinf, goldilocks_ext_mul_const::<D, W>(w, &accinf));
    }
    (s0_u, s0, sinf)
}

#[inline]
pub(super) fn goldilocks_ext_logup_scaled_interior_scalar<const D: usize, const W: i64>(
    tail_eq: &[[Goldilocks; D]],
    p0_vecs: &[&[[Goldilocks; D]]],
    p1_vecs: &[&[[Goldilocks; D]]],
    q0_vecs: &[&[[Goldilocks; D]]],
    q1_vecs: &[&[[Goldilocks; D]]],
    start: usize,
    end: usize,
) -> ([Goldilocks; D], [Goldilocks; D]) {
    let count = p0_vecs
        .len()
        .min(p1_vecs.len())
        .min(q0_vecs.len())
        .min(q1_vecs.len());
    let mut s0 = [Goldilocks::new(0); D];
    let mut sinf = [Goldilocks::new(0); D];
    for b in start..end {
        let w = &tail_eq[b];
        let mut acc0 = [Goldilocks::new(0); D];
        let mut accinf = [Goldilocks::new(0); D];
        for ci in 0..count {
            let p0_0 = p0_vecs[ci][2 * b];
            let p0_1 = p0_vecs[ci][2 * b + 1];
            let p1_0 = p1_vecs[ci][2 * b];
            let p1_1 = p1_vecs[ci][2 * b + 1];
            let q0_0 = q0_vecs[ci][2 * b];
            let q0_1 = q0_vecs[ci][2 * b + 1];
            let q1_0 = q1_vecs[ci][2 * b];
            let q1_1 = q1_vecs[ci][2 * b + 1];
            let dp0 = ext_sub(&p0_1, &p0_0);
            let dp1 = ext_sub(&p1_1, &p1_0);
            let dq0 = ext_sub(&q0_1, &q0_0);
            let dq1 = ext_sub(&q1_1, &q1_0);
            acc0 = ext_add(
                acc0,
                ext_add(
                    goldilocks_ext_mul_const::<D, W>(&p0_0, &q1_0),
                    goldilocks_ext_mul_const::<D, W>(&q0_0, &p1_0),
                ),
            );
            accinf = ext_add(
                accinf,
                ext_add(
                    goldilocks_ext_mul_const::<D, W>(&dp0, &dq1),
                    goldilocks_ext_mul_const::<D, W>(&dq0, &dp1),
                ),
            );
        }
        s0 = ext_add(s0, goldilocks_ext_mul_const::<D, W>(w, &acc0));
        sinf = ext_add(sinf, goldilocks_ext_mul_const::<D, W>(w, &accinf));
    }
    (s0, sinf)
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn has_avx512_dq_vl() -> bool {
    std::arch::is_x86_feature_detected!("avx512f")
        && std::arch::is_x86_feature_detected!("avx512dq")
        && std::arch::is_x86_feature_detected!("avx512vl")
}

/// L2-resident, register-accumulated lazy 160-bit base-row combination
/// `out[j] += sum_r coeffs[r] * rows[r][j]` with ZERO heap allocations,
/// ZERO stack accumulator load/stores across rows, and ONE `reduce160` per output coordinate.
#[inline]
fn goldilocks_combine_base_rows_160<const D: usize>(
    out: &mut [[Goldilocks; D]],
    coeffs: &[[Goldilocks; D]],
    rows: &[&[Goldilocks]],
) -> bool {
    use crate::modulus::reduce160;
    if coeffs.len() != rows.len() || rows.len() >= (1usize << 30) {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        if out.len() >= 16
            && (D == 3 || D == 4 || D == 5 || D == 6)
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            unsafe {
                super::simd_avx512::combine_base_rows_avx512::<D>(out, coeffs, rows);
            }
            return true;
        }
    }
    const TILE_J: usize = 32;
    let num_rows = rows.len();
    let mut offset = 0usize;
    while offset < out.len() {
        let len = (out.len() - offset).min(TILE_J);
        let mut j = 0usize;
        // Unroll 2 output columns `(j, j + 1)` at a time so each `coeffs[r]` is loaded once per pair
        // while all 160-bit accumulators remain register-resident across all `num_rows` rows.
        while j + 2 <= len {
            let col0 = offset + j;
            let col1 = col0 + 1;
            let mut l0 = [0u128; D];
            let mut h0 = [0u64; D];
            let mut l1 = [0u128; D];
            let mut h1 = [0u64; D];
            for r in 0..num_rows {
                let c = &coeffs[r];
                let row = rows[r];
                let x0 = row[col0].0 as u128;
                let x1 = row[col1].0 as u128;
                for d in 0..D {
                    let cd = c[d].0 as u128;
                    (l0[d], h0[d]) = add160(l0[d], h0[d], cd * x0);
                    (l1[d], h1[d]) = add160(l1[d], h1[d], cd * x1);
                }
            }
            for d in 0..D {
                out[col0][d] += Goldilocks::new(reduce160(l0[d], h0[d]));
                out[col1][d] += Goldilocks::new(reduce160(l1[d], h1[d]));
            }
            j += 2;
        }
        if j < len {
            let col0 = offset + j;
            let mut l0 = [0u128; D];
            let mut h0 = [0u64; D];
            for r in 0..num_rows {
                let c = &coeffs[r];
                let x0 = rows[r][col0].0 as u128;
                for d in 0..D {
                    (l0[d], h0[d]) = add160(l0[d], h0[d], (c[d].0 as u128) * x0);
                }
            }
            for d in 0..D {
                out[col0][d] += Goldilocks::new(reduce160(l0[d], h0[d]));
            }
        }
        offset += len;
    }
    true
}

#[inline(always)]
fn mul3_160(lo: u128, hi: u64) -> (u128, u64) {
    let lo_lo = (lo as u64) as u128;
    let lo_hi = (lo >> 64) as u128;
    let t0 = lo_lo * 3;
    let t1 = lo_hi * 3 + (t0 >> 64);
    let new_lo = (t0 as u64 as u128) | ((t1 as u64 as u128) << 64);
    let new_hi = hi * 3 + (t1 >> 64) as u64;
    (new_lo, new_hi)
}

#[inline(always)]
fn mul7_160(lo: u128, hi: u64) -> (u128, u64) {
    let lo_lo = (lo as u64) as u128;
    let lo_hi = (lo >> 64) as u128;
    let t0 = lo_lo * 7;
    let t1 = lo_hi * 7 + (t0 >> 64);
    let new_lo = (t0 as u64 as u128) | ((t1 as u64 as u128) << 64);
    let new_hi = hi * 7 + (t1 >> 64) as u64;
    (new_lo, new_hi)
}

#[inline(always)]
fn add160_wide(lo1: u128, hi1: u64, lo2: u128, hi2: u64) -> (u128, u64) {
    let (lo, carry) = lo1.overflowing_add(lo2);
    (lo, hi1 + hi2 + u64::from(carry))
}

const EXT_DOT_TILE: usize = 1 << 20;

/// Lazy 160-bit accumulator for `GoldilocksExtension4` (`F[X]/(X^4 - 7)`),
/// deferring both `* 7` and `reduce160` across up to `2^20` products (`hi < 2^25 << 2^31`).
#[derive(Copy, Clone, Default)]
struct Ext4Acc160 {
    u_lo: [u128; 4],
    u_hi: [u64; 4],
    w_lo: [u128; 3],
    w_hi: [u64; 3],
}

impl Ext4Acc160 {
    #[inline(always)]
    fn mac(&mut self, a: &[Goldilocks; 4], b: &[Goldilocks; 4]) {
        let a0 = a[0].0 as u128;
        let a1 = a[1].0 as u128;
        let a2 = a[2].0 as u128;
        let a3 = a[3].0 as u128;
        let b0 = b[0].0 as u128;
        let b1 = b[1].0 as u128;
        let b2 = b[2].0 as u128;
        let b3 = b[3].0 as u128;

        (self.u_lo[0], self.u_hi[0]) = add160(self.u_lo[0], self.u_hi[0], a0 * b0);
        let (wl0, wh0) = add160(self.w_lo[0], self.w_hi[0], a1 * b3);
        let (wl0, wh0) = add160(wl0, wh0, a2 * b2);
        (self.w_lo[0], self.w_hi[0]) = add160(wl0, wh0, a3 * b1);

        let (ul1, uh1) = add160(self.u_lo[1], self.u_hi[1], a0 * b1);
        (self.u_lo[1], self.u_hi[1]) = add160(ul1, uh1, a1 * b0);
        let (wl1, wh1) = add160(self.w_lo[1], self.w_hi[1], a2 * b3);
        (self.w_lo[1], self.w_hi[1]) = add160(wl1, wh1, a3 * b2);

        let (ul2, uh2) = add160(self.u_lo[2], self.u_hi[2], a0 * b2);
        let (ul2, uh2) = add160(ul2, uh2, a1 * b1);
        (self.u_lo[2], self.u_hi[2]) = add160(ul2, uh2, a2 * b0);
        (self.w_lo[2], self.w_hi[2]) = add160(self.w_lo[2], self.w_hi[2], a3 * b3);

        let (ul3, uh3) = add160(self.u_lo[3], self.u_hi[3], a0 * b3);
        let (ul3, uh3) = add160(ul3, uh3, a1 * b2);
        let (ul3, uh3) = add160(ul3, uh3, a2 * b1);
        (self.u_lo[3], self.u_hi[3]) = add160(ul3, uh3, a3 * b0);
    }

    #[inline(always)]
    fn finish(self) -> [Goldilocks; 4] {
        use crate::modulus::reduce160;
        let (wl0, wh0) = mul7_160(self.w_lo[0], self.w_hi[0]);
        let (lo0, hi0) = add160_wide(self.u_lo[0], self.u_hi[0], wl0, wh0);
        let (wl1, wh1) = mul7_160(self.w_lo[1], self.w_hi[1]);
        let (lo1, hi1) = add160_wide(self.u_lo[1], self.u_hi[1], wl1, wh1);
        let (wl2, wh2) = mul7_160(self.w_lo[2], self.w_hi[2]);
        let (lo2, hi2) = add160_wide(self.u_lo[2], self.u_hi[2], wl2, wh2);
        [
            Goldilocks::new(reduce160(lo0, hi0)),
            Goldilocks::new(reduce160(lo1, hi1)),
            Goldilocks::new(reduce160(lo2, hi2)),
            Goldilocks::new(reduce160(self.u_lo[3], self.u_hi[3])),
        ]
    }
}

#[inline(always)]
fn ext_add<const D: usize>(a: [Goldilocks; D], b: [Goldilocks; D]) -> [Goldilocks; D] {
    core::array::from_fn(|d| a[d] + b[d])
}

#[inline(always)]
fn ext_sub<const D: usize>(a: &[Goldilocks; D], b: &[Goldilocks; D]) -> [Goldilocks; D] {
    core::array::from_fn(|d| a[d] - b[d])
}

#[inline]
pub(super) fn goldilocks_ext4_dot_scalar(a: &[[Goldilocks; 4]], b: &[[Goldilocks; 4]]) -> [Goldilocks; 4] {
    let n = a.len().min(b.len());
    let mut total = [Goldilocks::zero(); 4];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext4Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext4_dot(a: &[[Goldilocks; 4]], b: &[[Goldilocks; 4]]) -> [Goldilocks; 4] {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext4_dot_avx512(a, b) };
        }
    }
    goldilocks_ext4_dot_scalar(a, b)
}

#[inline]
fn goldilocks_ext4_dot_stride2(a: &[[Goldilocks; 4]], b: &[[Goldilocks; 4]]) -> [Goldilocks; 4] {
    #[cfg(target_arch = "x86_64")]
    if a.len().min(b.len() / 2) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext4_dot_stride2_avx512(a, b) };
    }
    let n = a.len().min(b.len().div_ceil(2));
    let mut total = [Goldilocks::zero(); 4];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext4Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[2 * i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext4_dot_quad_diff(w: &[[Goldilocks; 4]], cv: &[[Goldilocks; 4]]) -> [Goldilocks; 4] {
    #[cfg(target_arch = "x86_64")]
    if w.len().min(cv.len() / 4) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext4_dot_quad_diff_avx512(w, cv) };
    }
    let n = w.len().min(cv.len() / 4);
    let mut total = [Goldilocks::zero(); 4];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext4Acc160::default();
        for i in start..end {
            let dv0 = ext_sub(&cv[4 * i + 2], &cv[4 * i]);
            let dv1 = ext_sub(&cv[4 * i + 3], &cv[4 * i + 1]);
            let prod = goldilocks_ext4_mul(&dv0, &dv1);
            acc.mac(&w[i], &prod);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
pub(super) fn goldilocks_ext4_sum_prod_and_diff_pairs_scalar(
    row0_flat: &[[Goldilocks; 4]],
    row1_flat: &[[Goldilocks; 4]],
    need_g1: bool,
) -> ([Goldilocks; 4], [Goldilocks; 4], [Goldilocks; 4]) {
    let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
    let mut p0_tot = [Goldilocks::zero(); 4];
    let mut p1_tot = [Goldilocks::zero(); 4];
    let mut pinf_tot = [Goldilocks::zero(); 4];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc0 = Ext4Acc160::default();
        let mut acc1 = Ext4Acc160::default();
        let mut acc_inf = Ext4Acc160::default();
        for i in start..end {
            let v0_0 = &row0_flat[2 * i];
            let v1_0 = &row0_flat[2 * i + 1];
            let v0_1 = &row1_flat[2 * i];
            let v1_1 = &row1_flat[2 * i + 1];
            acc0.mac(v0_0, v1_0);
            let dv0 = ext_sub(v0_1, v0_0);
            let dv1 = ext_sub(v1_1, v1_0);
            acc_inf.mac(&dv0, &dv1);
            if need_g1 {
                acc1.mac(v0_1, v1_1);
            }
        }
        let f0 = acc0.finish();
        let finf = acc_inf.finish();
        p0_tot = if start == 0 { f0 } else { ext_add(p0_tot, f0) };
        pinf_tot = if start == 0 { finf } else { ext_add(pinf_tot, finf) };
        if need_g1 {
            let f1 = acc1.finish();
            p1_tot = if start == 0 { f1 } else { ext_add(p1_tot, f1) };
        }
        start = end;
    }
    (p0_tot, p1_tot, pinf_tot)
}

#[inline]
fn goldilocks_ext4_sum_prod_and_diff_pairs(
    row0_flat: &[[Goldilocks; 4]],
    row1_flat: &[[Goldilocks; 4]],
    need_g1: bool,
) -> ([Goldilocks; 4], [Goldilocks; 4], [Goldilocks; 4]) {
    #[cfg(target_arch = "x86_64")]
    {
        if (row0_flat.len() / 2).min(row1_flat.len() / 2) >= 16
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe {
                super::simd_avx512::ext4_sum_prod_and_diff_pairs_avx512(
                    row0_flat, row1_flat, need_g1,
                )
            };
        }
    }
    goldilocks_ext4_sum_prod_and_diff_pairs_scalar(row0_flat, row1_flat, need_g1)
}

#[inline]
fn goldilocks_ext4_sumcheck_tile_pairs(
    weights: &[[Goldilocks; 4]],
    pairs_flat: &[[Goldilocks; 4]],
    count: usize,
    need_g1: bool,
) -> ([Goldilocks; 4], [Goldilocks; 4], [Goldilocks; 4]) {
    let row_stride = 2 * count;
    let num_b = weights.len().min(pairs_flat.len() / (2 * row_stride));
    #[cfg(target_arch = "x86_64")]
    if !need_g1 && count <= 64 && num_b >= 8 && has_avx512_dq_vl() {
        let (s0, sinf) = unsafe {
            super::simd_avx512::ext4_sumcheck_tile_pairs_avx512(weights, pairs_flat, count)
        };
        return (s0, [Goldilocks::zero(); 4], sinf);
    }
    let mut s0_tot = [Goldilocks::zero(); 4];
    let mut s1_tot = [Goldilocks::zero(); 4];
    let mut sinf_tot = [Goldilocks::zero(); 4];
    let mut start_b = 0usize;
    while start_b < num_b {
        let end_b = (start_b + EXT_DOT_TILE).min(num_b);
        let mut s0_acc = Ext4Acc160::default();
        let mut s1_acc = Ext4Acc160::default();
        let mut sinf_acc = Ext4Acc160::default();
        for b in start_b..end_b {
            let base = 2 * b * row_stride;
            let row0 = &pairs_flat[base..base + row_stride];
            let row1 = &pairs_flat[base + row_stride..base + 2 * row_stride];
            let (p0, p1, pinf) = if count >= 16 || count > EXT_DOT_TILE {
                goldilocks_ext4_sum_prod_and_diff_pairs(row0, row1, need_g1)
            } else {
                let mut acc0 = Ext4Acc160::default();
                let mut acc1 = Ext4Acc160::default();
                let mut acc_inf = Ext4Acc160::default();
                for i in 0..count {
                    let v0_0 = &row0[2 * i];
                    let v1_0 = &row0[2 * i + 1];
                    let v0_1 = &row1[2 * i];
                    let v1_1 = &row1[2 * i + 1];
                    acc0.mac(v0_0, v1_0);
                    let dv0 = ext_sub(v0_1, v0_0);
                    let dv1 = ext_sub(v1_1, v1_0);
                    acc_inf.mac(&dv0, &dv1);
                    if need_g1 {
                        acc1.mac(v0_1, v1_1);
                    }
                }
                (
                    acc0.finish(),
                    if need_g1 { acc1.finish() } else { [Goldilocks::zero(); 4] },
                    acc_inf.finish(),
                )
            };
            let w = &weights[b];
            s0_acc.mac(w, &p0);
            sinf_acc.mac(w, &pinf);
            if need_g1 {
                s1_acc.mac(w, &p1);
            }
        }
        let f0 = s0_acc.finish();
        let finf = sinf_acc.finish();
        s0_tot = if start_b == 0 { f0 } else { ext_add(s0_tot, f0) };
        sinf_tot = if start_b == 0 { finf } else { ext_add(sinf_tot, finf) };
        if need_g1 {
            let f1 = s1_acc.finish();
            s1_tot = if start_b == 0 { f1 } else { ext_add(s1_tot, f1) };
        }
        start_b = end_b;
    }
    (s0_tot, s1_tot, sinf_tot)
}

#[inline]
pub(super) fn goldilocks_ext4_sumcheck_quad_pairs_scalar(
    a: &[[Goldilocks; 4]],
    b: &[[Goldilocks; 4]],
) -> ([Goldilocks; 4], [Goldilocks; 4]) {
    let pairs = a.len().min(b.len()) / 2;
    let mut s0_tot = [Goldilocks::zero(); 4];
    let mut s2_tot = [Goldilocks::zero(); 4];
    let mut start = 0usize;
    while start < pairs {
        let end = (start + EXT_DOT_TILE).min(pairs);
        let mut acc0 = Ext4Acc160::default();
        let mut acc2 = Ext4Acc160::default();
        for i in start..end {
            let a0 = &a[2 * i];
            let b0 = &b[2 * i];
            acc0.mac(a0, b0);
            let da = ext_sub(&a[2 * i + 1], a0);
            let db = ext_sub(&b[2 * i + 1], b0);
            acc2.mac(&da, &db);
        }
        let f0 = acc0.finish();
        let f2 = acc2.finish();
        s0_tot = if start == 0 { f0 } else { ext_add(s0_tot, f0) };
        s2_tot = if start == 0 { f2 } else { ext_add(s2_tot, f2) };
        start = end;
    }
    (s0_tot, s2_tot)
}

#[inline]
fn goldilocks_ext4_sumcheck_quad_pairs(
    a: &[[Goldilocks; 4]],
    b: &[[Goldilocks; 4]],
) -> ([Goldilocks; 4], [Goldilocks; 4]) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext4_sumcheck_quad_pairs_avx512(a, b) };
        }
    }
    goldilocks_ext4_sumcheck_quad_pairs_scalar(a, b)
}

/// Fast `GoldilocksExtension4` multiplication (`F[X]/(X^4 - 7)`) using lazy 160-bit
/// accumulation and only 4 Goldilocks reductions (down from 22 modular muls).
#[inline(always)]
fn goldilocks_ext4_mul(a: &[Goldilocks; 4], b: &[Goldilocks; 4]) -> [Goldilocks; 4] {
    use crate::modulus::reduce160;
    let a0 = a[0].0 as u128;
    let a1 = a[1].0 as u128;
    let a2 = a[2].0 as u128;
    let a3 = a[3].0 as u128;
    let b0 = b[0].0 as u128;
    let b1 = b[1].0 as u128;
    let b2 = b[2].0 as u128;
    let b3 = b[3].0 as u128;

    // c0 = a0*b0 + 7*(a1*b3 + a2*b2 + a3*b1)
    let (lo, hi) = add160(a1 * b3, 0, a2 * b2);
    let (lo, hi) = add160(lo, hi, a3 * b1);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b0);
    let c0 = Goldilocks::new(reduce160(lo, hi));

    // c1 = a0*b1 + a1*b0 + 7*(a2*b3 + a3*b2)
    let (lo, hi) = add160(a2 * b3, 0, a3 * b2);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b1);
    let (lo, hi) = add160(lo, hi, a1 * b0);
    let c1 = Goldilocks::new(reduce160(lo, hi));

    // c2 = a0*b2 + a1*b1 + a2*b0 + 7*(a3*b3)
    let (lo, hi) = mul7_160(a3 * b3, 0);
    let (lo, hi) = add160(lo, hi, a0 * b2);
    let (lo, hi) = add160(lo, hi, a1 * b1);
    let (lo, hi) = add160(lo, hi, a2 * b0);
    let c2 = Goldilocks::new(reduce160(lo, hi));

    // c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0
    let (lo, hi) = add160(a0 * b3, 0, a1 * b2);
    let (lo, hi) = add160(lo, hi, a2 * b1);
    let (lo, hi) = add160(lo, hi, a3 * b0);
    let c3 = Goldilocks::new(reduce160(lo, hi));

    [c0, c1, c2, c3]
}

// Each defining polynomial is checked by an independent Rabin test in
// tests/extension_parameters.rs. No primitive-generator capability is claimed.
impl crate::BinomialExtensionParameters<4> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(7)
    }
    fn binomial_dth_root() -> Self {
        Self::new(281474976710656)
    }
    #[inline(always)]
    fn specialized_mul(a: &[Self; 4], b: &[Self; 4]) -> Option<[Self; 4]> {
        Some(goldilocks_ext4_mul(a, b))
    }
    #[inline]
    fn specialized_dot_base(ws: &[[Self; 4]], xs: &[Self]) -> Option<[Self; 4]> {
        goldilocks_dot_base_160::<4>(ws, xs)
    }
    #[inline]
    fn specialized_dot_base_multi(
        ws_list: &[&[[Self; 4]]],
        xs: &[Self],
    ) -> Option<Vec<[Self; 4]>> {
        goldilocks_dot_base_multi_160::<4>(ws_list, xs)
    }
    #[inline]
    fn specialized_combine_base_rows(
        out: &mut [[Self; 4]],
        coeffs: &[[Self; 4]],
        rows: &[&[Self]],
    ) -> bool {
        goldilocks_combine_base_rows_160::<4>(out, coeffs, rows)
    }
    #[inline]
    fn specialized_dot_ext(a: &[[Self; 4]], b: &[[Self; 4]]) -> Option<[Self; 4]> {
        Some(goldilocks_ext4_dot(a, b))
    }
    #[inline]
    fn specialized_dot_ext_stride2(a: &[[Self; 4]], b: &[[Self; 4]]) -> Option<[Self; 4]> {
        Some(goldilocks_ext4_dot_stride2(a, b))
    }
    #[inline]
    fn specialized_dot_ext_quad_diff(w: &[[Self; 4]], cv: &[[Self; 4]]) -> Option<[Self; 4]> {
        Some(goldilocks_ext4_dot_quad_diff(w, cv))
    }
    #[inline]
    fn specialized_sum_prod_and_diff_pairs(
        row0_flat: &[[Self; 4]],
        row1_flat: &[[Self; 4]],
        need_g1: bool,
    ) -> Option<([Self; 4], [Self; 4], [Self; 4])> {
        Some(goldilocks_ext4_sum_prod_and_diff_pairs(
            row0_flat, row1_flat, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_tile_pairs(
        weights: &[[Self; 4]],
        pairs_flat: &[[Self; 4]],
        count: usize,
        need_g1: bool,
    ) -> Option<([Self; 4], [Self; 4], [Self; 4])> {
        Some(goldilocks_ext4_sumcheck_tile_pairs(
            weights, pairs_flat, count, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_quad_pairs(
        a: &[[Self; 4]],
        b: &[[Self; 4]],
    ) -> Option<([Self; 4], [Self; 4])> {
        Some(goldilocks_ext4_sumcheck_quad_pairs(a, b))
    }
    #[inline]
    fn specialized_logup_gkr_leaf_round0_chunk(
        tail_eq: &[[Self; 4]],
        qn: &[[Self; 4]],
    ) -> Option<([Self; 4], [Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe { super::simd_avx512::ext4_logup_gkr_leaf_round0_avx512(tail_eq, qn) });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_chunk(
        tail_eq: &[[Self; 4]],
        pc: &[[Self; 4]],
        qc: &[[Self; 4]],
        batch_alpha: &[Self; 4],
    ) -> Option<([Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext4_logup_gkr_internal_round0_avx512(tail_eq, pc, qc, batch_alpha)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_leaf_projective_chunk(
        tail_eq: &[[Self; 4]],
        q0: &[[Self; 4]],
        q1: &[[Self; 4]],
    ) -> Option<([Self; 4], [Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext4_logup_gkr_leaf_projective_avx512(tail_eq, q0, q1)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_projective_chunk(
        tail_eq: &[[Self; 4]],
        p0: &[[Self; 4]],
        p1: &[[Self; 4]],
        q0: &[[Self; 4]],
        q1: &[[Self; 4]],
        batch_alpha: &[Self; 4],
    ) -> Option<([Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext4_logup_gkr_projective_avx512(
                    tail_eq, p0, p1, q0, q1, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_fold_pairs_linear(
        dst: &mut [[Self; 4]],
        src: &[[Self; 4]],
        alpha: &[Self; 4],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len() >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext4_fold_pairs_linear_avx512(dst, src, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_pairs_linear_inplace(
        buf: &mut [[Self; 4]],
        len: usize,
        alpha: &[Self; 4],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if len >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext4_fold_pairs_linear_inplace_avx512(buf, len, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_rows_linear(
        dst: &mut [[Self; 4]],
        row0: &[[Self; 4]],
        row1: &[[Self; 4]],
        alpha: &[Self; 4],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len().min(row0.len()).min(row1.len()) >= 8 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext4_fold_rows_linear_avx512(dst, row0, row1, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_mult_gkr_fold_quads_strided(
        dst_flat: &mut [[Self; 4]],
        src: &[[Self; 4]],
        stride: usize,
        col_off: usize,
        a_scale: &[Self; 4],
        rho: &[Self; 4],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if src.len() >= 32 && has_avx512_dq_vl() {
            unsafe {
                super::simd_avx512::ext4_mult_gkr_fold_quads_strided_avx512(
                    dst_flat, src, stride, col_off, a_scale, rho,
                )
            };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_with_parent_chunk(
        tail_eq: &[[Self; 4]],
        pp_v: &[[Self; 4]],
        pq_v: &[[Self; 4]],
        pc: &[[Self; 4]],
        qc: &[[Self; 4]],
        batch_alpha: &[Self; 4],
    ) -> Option<([Self; 4], [Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext4_logup_gkr_int_r0_parent_avx512(
                    tail_eq, pp_v, pq_v, pc, qc, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_leaf_tile(
        tail_eq: &[[Self; 4]],
        alpha_p: &[[Self; 4]],
        u0_vecs: &[&[[Self; 4]]],
        q1_vecs: &[&[[Self; 4]]],
    ) -> Option<([Self; 4], [Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext4_logup_gkr_scaled_leaf_avx512(
                    tail_eq, alpha_p, u0_vecs, q1_vecs,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_interior_tile(
        tail_eq: &[[Self; 4]],
        p0_vecs: &[&[[Self; 4]]],
        p1_vecs: &[&[[Self; 4]]],
        q0_vecs: &[&[[Self; 4]]],
        q1_vecs: &[&[[Self; 4]]],
    ) -> Option<([Self; 4], [Self; 4])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext4_logup_gkr_scaled_interior_avx512(
                    tail_eq, p0_vecs, p1_vecs, q0_vecs, q1_vecs,
                )
            });
        }
        None
    }
}

#[test]
fn ext4_lazy_kernels_match_naive() {
    use crate::AbstractExtensionField;
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next_ext = || -> GoldilocksExtension4 {
        let vals = core::array::from_fn(|d| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            if d == 0 && (seed & 7) == 0 {
                Goldilocks::new(u64::MAX)
            } else {
                Goldilocks::new(seed)
            }
        });
        GoldilocksExtension4 { value: vals }
    };

    for n in [0usize, 1, 2, 3, 18, 257] {
        let a: Vec<_> = (0..n).map(|_| next_ext()).collect();
        let b: Vec<_> = (0..2 * n + 3).map(|_| next_ext()).collect();
        let cv: Vec<_> = (0..4 * n + 3).map(|_| next_ext()).collect();

        let expected_dot = a
            .iter()
            .zip(&b)
            .fold(GoldilocksExtension4::zero(), |acc, (&x, &y)| acc + x * y);
        assert_eq!(GoldilocksExtension4::dot_ext(&a, &b), expected_dot);

        let quad_pairs = b.len().min(cv.len()) / 2;
        let expected_quad = (0..quad_pairs).fold(
            (GoldilocksExtension4::zero(), GoldilocksExtension4::zero()),
            |(s0, s2), i| {
                let x0 = b[2 * i];
                let dx = b[2 * i + 1] - x0;
                let y0 = cv[2 * i];
                let dy = cv[2 * i + 1] - y0;
                (s0 + x0 * y0, s2 + dx * dy)
            },
        );
        assert_eq!(
            <GoldilocksExtension4 as Field>::sumcheck_quad_pairs(&b, &cv),
            expected_quad
        );

        let row_cnt = 19usize;
        let coeffs: Vec<_> = (0..row_cnt).map(|_| next_ext()).collect();
        let base_rows: Vec<Vec<Goldilocks>> = (0..row_cnt)
            .map(|_| (0..n).map(|_| next_ext().value[0]).collect())
            .collect();
        let row_refs: Vec<&[Goldilocks]> = base_rows.iter().map(Vec::as_slice).collect();
        let mut combined = a.clone();
        let mut expected_combined = a.clone();
        GoldilocksExtension4::combine_base_rows(&mut combined, &coeffs, &row_refs);
        for (c, r) in coeffs.iter().zip(&row_refs) {
            for (dst, &x) in expected_combined.iter_mut().zip(*r) {
                *dst += *c * x;
            }
        }
        assert_eq!(combined, expected_combined);

        let expected_s2 = (0..n).fold(GoldilocksExtension4::zero(), |acc, i| acc + a[i] * b[2 * i]);
        assert_eq!(GoldilocksExtension4::dot_ext_stride2(&a, &b[..2 * n]), expected_s2);
        if n > 0 {
            let expected_odd =
                (0..n).fold(GoldilocksExtension4::zero(), |acc, i| acc + a[i] * b[2 * i + 1]);
            assert_eq!(
                GoldilocksExtension4::dot_ext_stride2(&a, &b[1..2 * n]),
                expected_odd
            );
        }

        let expected_qd = (0..n).fold(GoldilocksExtension4::zero(), |acc, i| {
            acc + a[i] * ((cv[4 * i + 2] - cv[4 * i]) * (cv[4 * i + 3] - cv[4 * i + 1]))
        });
        assert_eq!(GoldilocksExtension4::dot_ext_quad_diff(&a, &cv[..4 * n]), expected_qd);
    }

    for (num_b, count) in [(0usize, 18usize), (1, 1), (17, 9), (64, 18)] {
        let weights: Vec<_> = (0..num_b).map(|_| next_ext()).collect();
        let pairs: Vec<[GoldilocksExtension4; 2]> =
            (0..2 * num_b * count).map(|_| [next_ext(), next_ext()]).collect();
        for need_g1 in [false, true] {
            let mut exp0 = GoldilocksExtension4::zero();
            let mut exp1 = GoldilocksExtension4::zero();
            let mut exp_inf = GoldilocksExtension4::zero();
            for b in 0..num_b {
                let mut p0 = GoldilocksExtension4::zero();
                let mut p1 = GoldilocksExtension4::zero();
                let mut pinf = GoldilocksExtension4::zero();
                let base = 2 * b * count;
                for ci in 0..count {
                    let [v0_0, v1_0] = pairs[base + ci];
                    let [v0_1, v1_1] = pairs[base + count + ci];
                    p0 += v0_0 * v1_0;
                    pinf += (v0_1 - v0_0) * (v1_1 - v1_0);
                    if need_g1 {
                        p1 += v0_1 * v1_1;
                    }
                }
                assert_eq!(
                    GoldilocksExtension4::sum_prod_and_diff_pairs(
                        &pairs[base..base + count],
                        &pairs[base + count..base + 2 * count],
                        need_g1,
                    ),
                    (p0, p1, pinf)
                );
                exp0 += weights[b] * p0;
                exp_inf += weights[b] * pinf;
                if need_g1 {
                    exp1 += weights[b] * p1;
                }
            }
            assert_eq!(
                GoldilocksExtension4::sumcheck_tile_pairs(&weights, &pairs, count, need_g1),
                (exp0, exp1, exp_inf)
            );
        }
    }
}
/// Degree-4 polynomial-basis extension defined by X^4-7.
/// Field size alone is not a composed proof security certificate.
pub type GoldilocksExtension4 = BinomialExtensionField<Goldilocks, 4>;
/// Fast `GoldilocksExtension5` multiplication (`F[X]/(X^5 - 3)`) using lazy 160-bit
/// accumulation and only 5 Goldilocks reductions (25 base muls vs E6's 36).
#[inline(always)]
fn goldilocks_ext5_mul(a: &[Goldilocks; 5], b: &[Goldilocks; 5]) -> [Goldilocks; 5] {
    use crate::modulus::reduce160;
    let a0 = a[0].0 as u128;
    let a1 = a[1].0 as u128;
    let a2 = a[2].0 as u128;
    let a3 = a[3].0 as u128;
    let a4 = a[4].0 as u128;
    let b0 = b[0].0 as u128;
    let b1 = b[1].0 as u128;
    let b2 = b[2].0 as u128;
    let b3 = b[3].0 as u128;
    let b4 = b[4].0 as u128;

    let (lo, hi) = add160(a1 * b4, 0, a2 * b3);
    let (lo, hi) = add160(lo, hi, a3 * b2);
    let (lo, hi) = add160(lo, hi, a4 * b1);
    let (lo, hi) = mul3_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b0);
    let c0 = Goldilocks::new(reduce160(lo, hi));

    let (lo, hi) = add160(a2 * b4, 0, a3 * b3);
    let (lo, hi) = add160(lo, hi, a4 * b2);
    let (lo, hi) = mul3_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b1);
    let (lo, hi) = add160(lo, hi, a1 * b0);
    let c1 = Goldilocks::new(reduce160(lo, hi));

    let (lo, hi) = add160(a3 * b4, 0, a4 * b3);
    let (lo, hi) = mul3_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b2);
    let (lo, hi) = add160(lo, hi, a1 * b1);
    let (lo, hi) = add160(lo, hi, a2 * b0);
    let c2 = Goldilocks::new(reduce160(lo, hi));

    let (lo, hi) = mul3_160(a4 * b4, 0);
    let (lo, hi) = add160(lo, hi, a0 * b3);
    let (lo, hi) = add160(lo, hi, a1 * b2);
    let (lo, hi) = add160(lo, hi, a2 * b1);
    let (lo, hi) = add160(lo, hi, a3 * b0);
    let c3 = Goldilocks::new(reduce160(lo, hi));

    let (lo, hi) = add160(a0 * b4, 0, a1 * b3);
    let (lo, hi) = add160(lo, hi, a2 * b2);
    let (lo, hi) = add160(lo, hi, a3 * b1);
    let (lo, hi) = add160(lo, hi, a4 * b0);
    let c4 = Goldilocks::new(reduce160(lo, hi));

    [c0, c1, c2, c3, c4]
}

#[derive(Copy, Clone, Default)]
struct Ext5Acc160 {
    u_lo: [u128; 5],
    u_hi: [u64; 5],
    w_lo: [u128; 4],
    w_hi: [u64; 4],
}

impl Ext5Acc160 {
    #[inline(always)]
    fn mac(&mut self, a: &[Goldilocks; 5], b: &[Goldilocks; 5]) {
        let a0 = a[0].0 as u128;
        let a1 = a[1].0 as u128;
        let a2 = a[2].0 as u128;
        let a3 = a[3].0 as u128;
        let a4 = a[4].0 as u128;
        let b0 = b[0].0 as u128;
        let b1 = b[1].0 as u128;
        let b2 = b[2].0 as u128;
        let b3 = b[3].0 as u128;
        let b4 = b[4].0 as u128;

        (self.u_lo[0], self.u_hi[0]) = add160(self.u_lo[0], self.u_hi[0], a0 * b0);
        let (wl0, wh0) = add160(self.w_lo[0], self.w_hi[0], a1 * b4);
        let (wl0, wh0) = add160(wl0, wh0, a2 * b3);
        let (wl0, wh0) = add160(wl0, wh0, a3 * b2);
        (self.w_lo[0], self.w_hi[0]) = add160(wl0, wh0, a4 * b1);

        let (ul1, uh1) = add160(self.u_lo[1], self.u_hi[1], a0 * b1);
        (self.u_lo[1], self.u_hi[1]) = add160(ul1, uh1, a1 * b0);
        let (wl1, wh1) = add160(self.w_lo[1], self.w_hi[1], a2 * b4);
        let (wl1, wh1) = add160(wl1, wh1, a3 * b3);
        (self.w_lo[1], self.w_hi[1]) = add160(wl1, wh1, a4 * b2);

        let (ul2, uh2) = add160(self.u_lo[2], self.u_hi[2], a0 * b2);
        let (ul2, uh2) = add160(ul2, uh2, a1 * b1);
        (self.u_lo[2], self.u_hi[2]) = add160(ul2, uh2, a2 * b0);
        let (wl2, wh2) = add160(self.w_lo[2], self.w_hi[2], a3 * b4);
        (self.w_lo[2], self.w_hi[2]) = add160(wl2, wh2, a4 * b3);

        let (ul3, uh3) = add160(self.u_lo[3], self.u_hi[3], a0 * b3);
        let (ul3, uh3) = add160(ul3, uh3, a1 * b2);
        let (ul3, uh3) = add160(ul3, uh3, a2 * b1);
        (self.u_lo[3], self.u_hi[3]) = add160(ul3, uh3, a3 * b0);
        (self.w_lo[3], self.w_hi[3]) = add160(self.w_lo[3], self.w_hi[3], a4 * b4);

        let (ul4, uh4) = add160(self.u_lo[4], self.u_hi[4], a0 * b4);
        let (ul4, uh4) = add160(ul4, uh4, a1 * b3);
        let (ul4, uh4) = add160(ul4, uh4, a2 * b2);
        let (ul4, uh4) = add160(ul4, uh4, a3 * b1);
        (self.u_lo[4], self.u_hi[4]) = add160(ul4, uh4, a4 * b0);
    }

    #[inline(always)]
    fn finish(self) -> [Goldilocks; 5] {
        use crate::modulus::reduce160;
        let (wl0, wh0) = mul3_160(self.w_lo[0], self.w_hi[0]);
        let (lo0, hi0) = add160_wide(self.u_lo[0], self.u_hi[0], wl0, wh0);
        let (wl1, wh1) = mul3_160(self.w_lo[1], self.w_hi[1]);
        let (lo1, hi1) = add160_wide(self.u_lo[1], self.u_hi[1], wl1, wh1);
        let (wl2, wh2) = mul3_160(self.w_lo[2], self.w_hi[2]);
        let (lo2, hi2) = add160_wide(self.u_lo[2], self.u_hi[2], wl2, wh2);
        let (wl3, wh3) = mul3_160(self.w_lo[3], self.w_hi[3]);
        let (lo3, hi3) = add160_wide(self.u_lo[3], self.u_hi[3], wl3, wh3);
        [
            Goldilocks::new(reduce160(lo0, hi0)),
            Goldilocks::new(reduce160(lo1, hi1)),
            Goldilocks::new(reduce160(lo2, hi2)),
            Goldilocks::new(reduce160(lo3, hi3)),
            Goldilocks::new(reduce160(self.u_lo[4], self.u_hi[4])),
        ]
    }
}

#[inline]
pub(super) fn goldilocks_ext5_dot_scalar(a: &[[Goldilocks; 5]], b: &[[Goldilocks; 5]]) -> [Goldilocks; 5] {
    let n = a.len().min(b.len());
    let mut total = [Goldilocks::zero(); 5];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext5Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext5_dot(a: &[[Goldilocks; 5]], b: &[[Goldilocks; 5]]) -> [Goldilocks; 5] {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext5_dot_avx512(a, b) };
        }
    }
    goldilocks_ext5_dot_scalar(a, b)
}

#[inline]
fn goldilocks_ext5_dot_stride2(a: &[[Goldilocks; 5]], b: &[[Goldilocks; 5]]) -> [Goldilocks; 5] {
    #[cfg(target_arch = "x86_64")]
    if a.len().min(b.len() / 2) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext5_dot_stride2_avx512(a, b) };
    }
    let n = a.len().min(b.len().div_ceil(2));
    let mut total = [Goldilocks::zero(); 5];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext5Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[2 * i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext5_dot_quad_diff(w: &[[Goldilocks; 5]], cv: &[[Goldilocks; 5]]) -> [Goldilocks; 5] {
    #[cfg(target_arch = "x86_64")]
    if w.len().min(cv.len() / 4) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext5_dot_quad_diff_avx512(w, cv) };
    }
    let n = w.len().min(cv.len() / 4);
    let mut total = [Goldilocks::zero(); 5];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext5Acc160::default();
        for i in start..end {
            let dv0 = ext_sub(&cv[4 * i + 2], &cv[4 * i]);
            let dv1 = ext_sub(&cv[4 * i + 3], &cv[4 * i + 1]);
            let prod = goldilocks_ext5_mul(&dv0, &dv1);
            acc.mac(&w[i], &prod);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
pub(super) fn goldilocks_ext5_sum_prod_and_diff_pairs_scalar(
    row0_flat: &[[Goldilocks; 5]],
    row1_flat: &[[Goldilocks; 5]],
    need_g1: bool,
) -> ([Goldilocks; 5], [Goldilocks; 5], [Goldilocks; 5]) {
    let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
    let mut p0_tot = [Goldilocks::zero(); 5];
    let mut p1_tot = [Goldilocks::zero(); 5];
    let mut pinf_tot = [Goldilocks::zero(); 5];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc0 = Ext5Acc160::default();
        let mut acc1 = Ext5Acc160::default();
        let mut acc_inf = Ext5Acc160::default();
        for i in start..end {
            let v0_0 = &row0_flat[2 * i];
            let v1_0 = &row0_flat[2 * i + 1];
            let v0_1 = &row1_flat[2 * i];
            let v1_1 = &row1_flat[2 * i + 1];
            acc0.mac(v0_0, v1_0);
            let dv0 = ext_sub(v0_1, v0_0);
            let dv1 = ext_sub(v1_1, v1_0);
            acc_inf.mac(&dv0, &dv1);
            if need_g1 {
                acc1.mac(v0_1, v1_1);
            }
        }
        let f0 = acc0.finish();
        let finf = acc_inf.finish();
        p0_tot = if start == 0 { f0 } else { ext_add(p0_tot, f0) };
        pinf_tot = if start == 0 { finf } else { ext_add(pinf_tot, finf) };
        if need_g1 {
            let f1 = acc1.finish();
            p1_tot = if start == 0 { f1 } else { ext_add(p1_tot, f1) };
        }
        start = end;
    }
    (p0_tot, p1_tot, pinf_tot)
}

#[inline]
fn goldilocks_ext5_sum_prod_and_diff_pairs(
    row0_flat: &[[Goldilocks; 5]],
    row1_flat: &[[Goldilocks; 5]],
    need_g1: bool,
) -> ([Goldilocks; 5], [Goldilocks; 5], [Goldilocks; 5]) {
    #[cfg(target_arch = "x86_64")]
    {
        if (row0_flat.len() / 2).min(row1_flat.len() / 2) >= 16
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe {
                super::simd_avx512::ext5_sum_prod_and_diff_pairs_avx512(
                    row0_flat, row1_flat, need_g1,
                )
            };
        }
    }
    goldilocks_ext5_sum_prod_and_diff_pairs_scalar(row0_flat, row1_flat, need_g1)
}

#[inline]
fn goldilocks_ext5_sumcheck_tile_pairs(
    weights: &[[Goldilocks; 5]],
    pairs_flat: &[[Goldilocks; 5]],
    count: usize,
    need_g1: bool,
) -> ([Goldilocks; 5], [Goldilocks; 5], [Goldilocks; 5]) {
    let row_stride = 2 * count;
    let num_b = weights.len().min(pairs_flat.len() / (2 * row_stride));
    #[cfg(target_arch = "x86_64")]
    if !need_g1 && count <= 64 && num_b >= 8 && has_avx512_dq_vl() {
        let (s0, sinf) = unsafe {
            super::simd_avx512::ext5_sumcheck_tile_pairs_avx512(weights, pairs_flat, count)
        };
        return (s0, [Goldilocks::zero(); 5], sinf);
    }
    let mut s0_tot = [Goldilocks::zero(); 5];
    let mut s1_tot = [Goldilocks::zero(); 5];
    let mut sinf_tot = [Goldilocks::zero(); 5];
    let mut start_b = 0usize;
    while start_b < num_b {
        let end_b = (start_b + EXT_DOT_TILE).min(num_b);
        let mut s0_acc = Ext5Acc160::default();
        let mut s1_acc = Ext5Acc160::default();
        let mut sinf_acc = Ext5Acc160::default();
        for b in start_b..end_b {
            let base = 2 * b * row_stride;
            let row0 = &pairs_flat[base..base + row_stride];
            let row1 = &pairs_flat[base + row_stride..base + 2 * row_stride];
            let (p0, p1, pinf) = if count >= 16 || count > EXT_DOT_TILE {
                goldilocks_ext5_sum_prod_and_diff_pairs(row0, row1, need_g1)
            } else {
                let mut acc0 = Ext5Acc160::default();
                let mut acc1 = Ext5Acc160::default();
                let mut acc_inf = Ext5Acc160::default();
                for i in 0..count {
                    let v0_0 = &row0[2 * i];
                    let v1_0 = &row0[2 * i + 1];
                    let v0_1 = &row1[2 * i];
                    let v1_1 = &row1[2 * i + 1];
                    acc0.mac(v0_0, v1_0);
                    let dv0 = ext_sub(v0_1, v0_0);
                    let dv1 = ext_sub(v1_1, v1_0);
                    acc_inf.mac(&dv0, &dv1);
                    if need_g1 {
                        acc1.mac(v0_1, v1_1);
                    }
                }
                (
                    acc0.finish(),
                    if need_g1 { acc1.finish() } else { [Goldilocks::zero(); 5] },
                    acc_inf.finish(),
                )
            };
            let w = &weights[b];
            s0_acc.mac(w, &p0);
            sinf_acc.mac(w, &pinf);
            if need_g1 {
                s1_acc.mac(w, &p1);
            }
        }
        let f0 = s0_acc.finish();
        let finf = sinf_acc.finish();
        s0_tot = if start_b == 0 { f0 } else { ext_add(s0_tot, f0) };
        sinf_tot = if start_b == 0 { finf } else { ext_add(sinf_tot, finf) };
        if need_g1 {
            let f1 = s1_acc.finish();
            s1_tot = if start_b == 0 { f1 } else { ext_add(s1_tot, f1) };
        }
        start_b = end_b;
    }
    (s0_tot, s1_tot, sinf_tot)
}

#[inline]
pub(super) fn goldilocks_ext5_sumcheck_quad_pairs_scalar(
    a: &[[Goldilocks; 5]],
    b: &[[Goldilocks; 5]],
) -> ([Goldilocks; 5], [Goldilocks; 5]) {
    let pairs = a.len().min(b.len()) / 2;
    let mut s0_tot = [Goldilocks::zero(); 5];
    let mut s2_tot = [Goldilocks::zero(); 5];
    let mut start = 0usize;
    while start < pairs {
        let end = (start + EXT_DOT_TILE).min(pairs);
        let mut acc0 = Ext5Acc160::default();
        let mut acc2 = Ext5Acc160::default();
        for i in start..end {
            let a0 = &a[2 * i];
            let b0 = &b[2 * i];
            acc0.mac(a0, b0);
            let da = ext_sub(&a[2 * i + 1], a0);
            let db = ext_sub(&b[2 * i + 1], b0);
            acc2.mac(&da, &db);
        }
        let f0 = acc0.finish();
        let f2 = acc2.finish();
        s0_tot = if start == 0 { f0 } else { ext_add(s0_tot, f0) };
        s2_tot = if start == 0 { f2 } else { ext_add(s2_tot, f2) };
        start = end;
    }
    (s0_tot, s2_tot)
}

#[inline]
fn goldilocks_ext5_sumcheck_quad_pairs(
    a: &[[Goldilocks; 5]],
    b: &[[Goldilocks; 5]],
) -> ([Goldilocks; 5], [Goldilocks; 5]) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext5_sumcheck_quad_pairs_avx512(a, b) };
        }
    }
    goldilocks_ext5_sumcheck_quad_pairs_scalar(a, b)
}

impl crate::BinomialExtensionParameters<5> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(3)
    }
    fn binomial_dth_root() -> Self {
        Self::new(1041288259238279555)
    }
    #[inline(always)]
    fn specialized_mul(a: &[Self; 5], b: &[Self; 5]) -> Option<[Self; 5]> {
        Some(goldilocks_ext5_mul(a, b))
    }
    #[inline]
    fn specialized_dot_base(ws: &[[Self; 5]], xs: &[Self]) -> Option<[Self; 5]> {
        goldilocks_dot_base_160::<5>(ws, xs)
    }
    #[inline]
    fn specialized_dot_base_multi(
        ws_list: &[&[[Self; 5]]],
        xs: &[Self],
    ) -> Option<Vec<[Self; 5]>> {
        goldilocks_dot_base_multi_160::<5>(ws_list, xs)
    }
    #[inline]
    fn specialized_combine_base_rows(
        out: &mut [[Self; 5]],
        coeffs: &[[Self; 5]],
        rows: &[&[Self]],
    ) -> bool {
        goldilocks_combine_base_rows_160::<5>(out, coeffs, rows)
    }
    #[inline]
    fn specialized_dot_ext(a: &[[Self; 5]], b: &[[Self; 5]]) -> Option<[Self; 5]> {
        Some(goldilocks_ext5_dot(a, b))
    }
    #[inline]
    fn specialized_dot_ext_stride2(a: &[[Self; 5]], b: &[[Self; 5]]) -> Option<[Self; 5]> {
        Some(goldilocks_ext5_dot_stride2(a, b))
    }
    #[inline]
    fn specialized_dot_ext_quad_diff(w: &[[Self; 5]], cv: &[[Self; 5]]) -> Option<[Self; 5]> {
        Some(goldilocks_ext5_dot_quad_diff(w, cv))
    }
    #[inline]
    fn specialized_sum_prod_and_diff_pairs(
        row0_flat: &[[Self; 5]],
        row1_flat: &[[Self; 5]],
        need_g1: bool,
    ) -> Option<([Self; 5], [Self; 5], [Self; 5])> {
        Some(goldilocks_ext5_sum_prod_and_diff_pairs(
            row0_flat, row1_flat, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_tile_pairs(
        weights: &[[Self; 5]],
        pairs_flat: &[[Self; 5]],
        count: usize,
        need_g1: bool,
    ) -> Option<([Self; 5], [Self; 5], [Self; 5])> {
        Some(goldilocks_ext5_sumcheck_tile_pairs(
            weights, pairs_flat, count, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_quad_pairs(
        a: &[[Self; 5]],
        b: &[[Self; 5]],
    ) -> Option<([Self; 5], [Self; 5])> {
        Some(goldilocks_ext5_sumcheck_quad_pairs(a, b))
    }
    #[inline]
    fn specialized_logup_gkr_leaf_round0_chunk(
        tail_eq: &[[Self; 5]],
        qn: &[[Self; 5]],
    ) -> Option<([Self; 5], [Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe { super::simd_avx512::ext5_logup_gkr_leaf_round0_avx512(tail_eq, qn) });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_chunk(
        tail_eq: &[[Self; 5]],
        pc: &[[Self; 5]],
        qc: &[[Self; 5]],
        batch_alpha: &[Self; 5],
    ) -> Option<([Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext5_logup_gkr_internal_round0_avx512(tail_eq, pc, qc, batch_alpha)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_leaf_projective_chunk(
        tail_eq: &[[Self; 5]],
        q0: &[[Self; 5]],
        q1: &[[Self; 5]],
    ) -> Option<([Self; 5], [Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext5_logup_gkr_leaf_projective_avx512(tail_eq, q0, q1)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_projective_chunk(
        tail_eq: &[[Self; 5]],
        p0: &[[Self; 5]],
        p1: &[[Self; 5]],
        q0: &[[Self; 5]],
        q1: &[[Self; 5]],
        batch_alpha: &[Self; 5],
    ) -> Option<([Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext5_logup_gkr_projective_avx512(
                    tail_eq, p0, p1, q0, q1, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_fold_pairs_linear(
        dst: &mut [[Self; 5]],
        src: &[[Self; 5]],
        alpha: &[Self; 5],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len() >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext5_fold_pairs_linear_avx512(dst, src, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_pairs_linear_inplace(
        buf: &mut [[Self; 5]],
        len: usize,
        alpha: &[Self; 5],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if len >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext5_fold_pairs_linear_inplace_avx512(buf, len, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_rows_linear(
        dst: &mut [[Self; 5]],
        row0: &[[Self; 5]],
        row1: &[[Self; 5]],
        alpha: &[Self; 5],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len().min(row0.len()).min(row1.len()) >= 8 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext5_fold_rows_linear_avx512(dst, row0, row1, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_mult_gkr_fold_quads_strided(
        dst_flat: &mut [[Self; 5]],
        src: &[[Self; 5]],
        stride: usize,
        col_off: usize,
        a_scale: &[Self; 5],
        rho: &[Self; 5],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if src.len() >= 32 && has_avx512_dq_vl() {
            unsafe {
                super::simd_avx512::ext5_mult_gkr_fold_quads_strided_avx512(
                    dst_flat, src, stride, col_off, a_scale, rho,
                )
            };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_with_parent_chunk(
        tail_eq: &[[Self; 5]],
        pp_v: &[[Self; 5]],
        pq_v: &[[Self; 5]],
        pc: &[[Self; 5]],
        qc: &[[Self; 5]],
        batch_alpha: &[Self; 5],
    ) -> Option<([Self; 5], [Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext5_logup_gkr_int_r0_parent_avx512(
                    tail_eq, pp_v, pq_v, pc, qc, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_leaf_tile(
        tail_eq: &[[Self; 5]],
        alpha_p: &[[Self; 5]],
        u0_vecs: &[&[[Self; 5]]],
        q1_vecs: &[&[[Self; 5]]],
    ) -> Option<([Self; 5], [Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext5_logup_gkr_scaled_leaf_avx512(
                    tail_eq, alpha_p, u0_vecs, q1_vecs,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_interior_tile(
        tail_eq: &[[Self; 5]],
        p0_vecs: &[&[[Self; 5]]],
        p1_vecs: &[&[[Self; 5]]],
        q0_vecs: &[&[[Self; 5]]],
        q1_vecs: &[&[[Self; 5]]],
    ) -> Option<([Self; 5], [Self; 5])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext5_logup_gkr_scaled_interior_avx512(
                    tail_eq, p0_vecs, p1_vecs, q0_vecs, q1_vecs,
                )
            });
        }
        None
    }
}
/// Degree-5 polynomial-basis extension defined by X^5-3 (`|E| = p^5 ≈ 2^320`),
/// enabling full 128-bit adaptive post-quantum QROM security under BEEP (`refs/2026-2930.pdf`).
pub type GoldilocksExtension5 = BinomialExtensionField<Goldilocks, 5>;

/// Fast `GoldilocksExtension3` multiplication (`F[X]/(X^3 - 7)`) using lazy 160-bit
/// accumulation and only 3 Goldilocks reductions (9 base muls vs E4's 16).
#[inline(always)]
fn goldilocks_ext3_mul(a: &[Goldilocks; 3], b: &[Goldilocks; 3]) -> [Goldilocks; 3] {
    use crate::modulus::reduce160;
    let a0 = a[0].0 as u128;
    let a1 = a[1].0 as u128;
    let a2 = a[2].0 as u128;
    let b0 = b[0].0 as u128;
    let b1 = b[1].0 as u128;
    let b2 = b[2].0 as u128;

    let (lo, hi) = add160(a1 * b2, 0, a2 * b1);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b0);
    let c0 = Goldilocks::new(reduce160(lo, hi));

    let (lo, hi) = mul7_160(a2 * b2, 0);
    let (lo, hi) = add160(lo, hi, a0 * b1);
    let (lo, hi) = add160(lo, hi, a1 * b0);
    let c1 = Goldilocks::new(reduce160(lo, hi));

    let (lo, hi) = add160(a0 * b2, 0, a1 * b1);
    let (lo, hi) = add160(lo, hi, a2 * b0);
    let c2 = Goldilocks::new(reduce160(lo, hi));

    [c0, c1, c2]
}

#[derive(Copy, Clone, Default)]
struct Ext3Acc160 {
    u_lo: [u128; 3],
    u_hi: [u64; 3],
    w_lo: [u128; 2],
    w_hi: [u64; 2],
}

impl Ext3Acc160 {
    #[inline(always)]
    fn mac(&mut self, a: &[Goldilocks; 3], b: &[Goldilocks; 3]) {
        let a0 = a[0].0 as u128;
        let a1 = a[1].0 as u128;
        let a2 = a[2].0 as u128;
        let b0 = b[0].0 as u128;
        let b1 = b[1].0 as u128;
        let b2 = b[2].0 as u128;

        (self.u_lo[0], self.u_hi[0]) = add160(self.u_lo[0], self.u_hi[0], a0 * b0);
        let (wl0, wh0) = add160(self.w_lo[0], self.w_hi[0], a1 * b2);
        (self.w_lo[0], self.w_hi[0]) = add160(wl0, wh0, a2 * b1);

        let (ul1, uh1) = add160(self.u_lo[1], self.u_hi[1], a0 * b1);
        (self.u_lo[1], self.u_hi[1]) = add160(ul1, uh1, a1 * b0);
        (self.w_lo[1], self.w_hi[1]) = add160(self.w_lo[1], self.w_hi[1], a2 * b2);

        let (ul2, uh2) = add160(self.u_lo[2], self.u_hi[2], a0 * b2);
        let (ul2, uh2) = add160(ul2, uh2, a1 * b1);
        (self.u_lo[2], self.u_hi[2]) = add160(ul2, uh2, a2 * b0);
    }

    #[inline(always)]
    fn finish(self) -> [Goldilocks; 3] {
        use crate::modulus::reduce160;
        let (wl0, wh0) = mul7_160(self.w_lo[0], self.w_hi[0]);
        let (lo0, hi0) = add160_wide(self.u_lo[0], self.u_hi[0], wl0, wh0);
        let (wl1, wh1) = mul7_160(self.w_lo[1], self.w_hi[1]);
        let (lo1, hi1) = add160_wide(self.u_lo[1], self.u_hi[1], wl1, wh1);
        [
            Goldilocks::new(reduce160(lo0, hi0)),
            Goldilocks::new(reduce160(lo1, hi1)),
            Goldilocks::new(reduce160(self.u_lo[2], self.u_hi[2])),
        ]
    }
}

#[inline]
pub(super) fn goldilocks_ext3_dot_scalar(a: &[[Goldilocks; 3]], b: &[[Goldilocks; 3]]) -> [Goldilocks; 3] {
    let n = a.len().min(b.len());
    let mut total = [Goldilocks::zero(); 3];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext3Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext3_dot(a: &[[Goldilocks; 3]], b: &[[Goldilocks; 3]]) -> [Goldilocks; 3] {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext3_dot_avx512(a, b) };
        }
    }
    goldilocks_ext3_dot_scalar(a, b)
}

#[inline]
fn goldilocks_ext3_dot_stride2(a: &[[Goldilocks; 3]], b: &[[Goldilocks; 3]]) -> [Goldilocks; 3] {
    #[cfg(target_arch = "x86_64")]
    if a.len().min(b.len() / 2) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext3_dot_stride2_avx512(a, b) };
    }
    let n = a.len().min(b.len().div_ceil(2));
    let mut total = [Goldilocks::zero(); 3];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext3Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[2 * i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext3_dot_quad_diff(w: &[[Goldilocks; 3]], cv: &[[Goldilocks; 3]]) -> [Goldilocks; 3] {
    #[cfg(target_arch = "x86_64")]
    if w.len().min(cv.len() / 4) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext3_dot_quad_diff_avx512(w, cv) };
    }
    let n = w.len().min(cv.len() / 4);
    let mut total = [Goldilocks::zero(); 3];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext3Acc160::default();
        for i in start..end {
            let dv0 = ext_sub(&cv[4 * i + 2], &cv[4 * i]);
            let dv1 = ext_sub(&cv[4 * i + 3], &cv[4 * i + 1]);
            let prod = goldilocks_ext3_mul(&dv0, &dv1);
            acc.mac(&w[i], &prod);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
pub(super) fn goldilocks_ext3_sum_prod_and_diff_pairs_scalar(
    row0_flat: &[[Goldilocks; 3]],
    row1_flat: &[[Goldilocks; 3]],
    need_g1: bool,
) -> ([Goldilocks; 3], [Goldilocks; 3], [Goldilocks; 3]) {
    let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
    let mut p0_tot = [Goldilocks::zero(); 3];
    let mut p1_tot = [Goldilocks::zero(); 3];
    let mut pinf_tot = [Goldilocks::zero(); 3];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc0 = Ext3Acc160::default();
        let mut acc1 = Ext3Acc160::default();
        let mut acc_inf = Ext3Acc160::default();
        for i in start..end {
            let v0_0 = &row0_flat[2 * i];
            let v1_0 = &row0_flat[2 * i + 1];
            let v0_1 = &row1_flat[2 * i];
            let v1_1 = &row1_flat[2 * i + 1];
            acc0.mac(v0_0, v1_0);
            let dv0 = ext_sub(v0_1, v0_0);
            let dv1 = ext_sub(v1_1, v1_0);
            acc_inf.mac(&dv0, &dv1);
            if need_g1 {
                acc1.mac(v0_1, v1_1);
            }
        }
        let f0 = acc0.finish();
        let finf = acc_inf.finish();
        p0_tot = if start == 0 { f0 } else { ext_add(p0_tot, f0) };
        pinf_tot = if start == 0 { finf } else { ext_add(pinf_tot, finf) };
        if need_g1 {
            let f1 = acc1.finish();
            p1_tot = if start == 0 { f1 } else { ext_add(p1_tot, f1) };
        }
        start = end;
    }
    (p0_tot, p1_tot, pinf_tot)
}

#[inline]
fn goldilocks_ext3_sum_prod_and_diff_pairs(
    row0_flat: &[[Goldilocks; 3]],
    row1_flat: &[[Goldilocks; 3]],
    need_g1: bool,
) -> ([Goldilocks; 3], [Goldilocks; 3], [Goldilocks; 3]) {
    #[cfg(target_arch = "x86_64")]
    {
        if (row0_flat.len() / 2).min(row1_flat.len() / 2) >= 16
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe {
                super::simd_avx512::ext3_sum_prod_and_diff_pairs_avx512(
                    row0_flat, row1_flat, need_g1,
                )
            };
        }
    }
    goldilocks_ext3_sum_prod_and_diff_pairs_scalar(row0_flat, row1_flat, need_g1)
}

#[inline]
fn goldilocks_ext3_sumcheck_tile_pairs(
    weights: &[[Goldilocks; 3]],
    pairs_flat: &[[Goldilocks; 3]],
    count: usize,
    need_g1: bool,
) -> ([Goldilocks; 3], [Goldilocks; 3], [Goldilocks; 3]) {
    let row_stride = 2 * count;
    let num_b = weights.len().min(pairs_flat.len() / (2 * row_stride));
    #[cfg(target_arch = "x86_64")]
    if !need_g1 && count <= 64 && num_b >= 8 && has_avx512_dq_vl() {
        let (s0, sinf) = unsafe {
            super::simd_avx512::ext3_sumcheck_tile_pairs_avx512(weights, pairs_flat, count)
        };
        return (s0, [Goldilocks::zero(); 3], sinf);
    }
    let mut s0_tot = [Goldilocks::zero(); 3];
    let mut s1_tot = [Goldilocks::zero(); 3];
    let mut sinf_tot = [Goldilocks::zero(); 3];
    let mut start_b = 0usize;
    while start_b < num_b {
        let end_b = (start_b + EXT_DOT_TILE).min(num_b);
        let mut s0_acc = Ext3Acc160::default();
        let mut s1_acc = Ext3Acc160::default();
        let mut sinf_acc = Ext3Acc160::default();
        for b in start_b..end_b {
            let base = 2 * b * row_stride;
            let row0 = &pairs_flat[base..base + row_stride];
            let row1 = &pairs_flat[base + row_stride..base + 2 * row_stride];
            let (p0, p1, pinf) = if count >= 16 || count > EXT_DOT_TILE {
                goldilocks_ext3_sum_prod_and_diff_pairs(row0, row1, need_g1)
            } else {
                let mut acc0 = Ext3Acc160::default();
                let mut acc1 = Ext3Acc160::default();
                let mut acc_inf = Ext3Acc160::default();
                for i in 0..count {
                    let v0_0 = &row0[2 * i];
                    let v1_0 = &row0[2 * i + 1];
                    let v0_1 = &row1[2 * i];
                    let v1_1 = &row1[2 * i + 1];
                    acc0.mac(v0_0, v1_0);
                    let dv0 = ext_sub(v0_1, v0_0);
                    let dv1 = ext_sub(v1_1, v1_0);
                    acc_inf.mac(&dv0, &dv1);
                    if need_g1 {
                        acc1.mac(v0_1, v1_1);
                    }
                }
                (
                    acc0.finish(),
                    if need_g1 { acc1.finish() } else { [Goldilocks::zero(); 3] },
                    acc_inf.finish(),
                )
            };
            let w = &weights[b];
            s0_acc.mac(w, &p0);
            sinf_acc.mac(w, &pinf);
            if need_g1 {
                s1_acc.mac(w, &p1);
            }
        }
        let f0 = s0_acc.finish();
        let finf = sinf_acc.finish();
        s0_tot = if start_b == 0 { f0 } else { ext_add(s0_tot, f0) };
        sinf_tot = if start_b == 0 { finf } else { ext_add(sinf_tot, finf) };
        if need_g1 {
            let f1 = s1_acc.finish();
            s1_tot = if start_b == 0 { f1 } else { ext_add(s1_tot, f1) };
        }
        start_b = end_b;
    }
    (s0_tot, s1_tot, sinf_tot)
}

#[inline]
pub(super) fn goldilocks_ext3_sumcheck_quad_pairs_scalar(
    a: &[[Goldilocks; 3]],
    b: &[[Goldilocks; 3]],
) -> ([Goldilocks; 3], [Goldilocks; 3]) {
    let pairs = a.len().min(b.len()) / 2;
    let mut s0_tot = [Goldilocks::zero(); 3];
    let mut s2_tot = [Goldilocks::zero(); 3];
    let mut start = 0usize;
    while start < pairs {
        let end = (start + EXT_DOT_TILE).min(pairs);
        let mut acc0 = Ext3Acc160::default();
        let mut acc2 = Ext3Acc160::default();
        for i in start..end {
            let a0 = &a[2 * i];
            let b0 = &b[2 * i];
            acc0.mac(a0, b0);
            let da = ext_sub(&a[2 * i + 1], a0);
            let db = ext_sub(&b[2 * i + 1], b0);
            acc2.mac(&da, &db);
        }
        let f0 = acc0.finish();
        let f2 = acc2.finish();
        s0_tot = if start == 0 { f0 } else { ext_add(s0_tot, f0) };
        s2_tot = if start == 0 { f2 } else { ext_add(s2_tot, f2) };
        start = end;
    }
    (s0_tot, s2_tot)
}

#[inline]
fn goldilocks_ext3_sumcheck_quad_pairs(
    a: &[[Goldilocks; 3]],
    b: &[[Goldilocks; 3]],
) -> ([Goldilocks; 3], [Goldilocks; 3]) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext3_sumcheck_quad_pairs_avx512(a, b) };
        }
    }
    goldilocks_ext3_sumcheck_quad_pairs_scalar(a, b)
}

impl crate::BinomialExtensionParameters<3> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(7)
    }
    fn binomial_dth_root() -> Self {
        Self::new(18446744065119617025)
    }
    #[inline(always)]
    fn specialized_mul(a: &[Self; 3], b: &[Self; 3]) -> Option<[Self; 3]> {
        Some(goldilocks_ext3_mul(a, b))
    }
    #[inline]
    fn specialized_dot_base(ws: &[[Self; 3]], xs: &[Self]) -> Option<[Self; 3]> {
        goldilocks_dot_base_160::<3>(ws, xs)
    }
    #[inline]
    fn specialized_dot_base_multi(
        ws_list: &[&[[Self; 3]]],
        xs: &[Self],
    ) -> Option<Vec<[Self; 3]>> {
        goldilocks_dot_base_multi_160::<3>(ws_list, xs)
    }
    #[inline]
    fn specialized_combine_base_rows(
        out: &mut [[Self; 3]],
        coeffs: &[[Self; 3]],
        rows: &[&[Self]],
    ) -> bool {
        goldilocks_combine_base_rows_160::<3>(out, coeffs, rows)
    }
    #[inline]
    fn specialized_dot_ext(a: &[[Self; 3]], b: &[[Self; 3]]) -> Option<[Self; 3]> {
        Some(goldilocks_ext3_dot(a, b))
    }
    #[inline]
    fn specialized_dot_ext_stride2(a: &[[Self; 3]], b: &[[Self; 3]]) -> Option<[Self; 3]> {
        Some(goldilocks_ext3_dot_stride2(a, b))
    }
    #[inline]
    fn specialized_dot_ext_quad_diff(w: &[[Self; 3]], cv: &[[Self; 3]]) -> Option<[Self; 3]> {
        Some(goldilocks_ext3_dot_quad_diff(w, cv))
    }
    #[inline]
    fn specialized_sum_prod_and_diff_pairs(
        row0_flat: &[[Self; 3]],
        row1_flat: &[[Self; 3]],
        need_g1: bool,
    ) -> Option<([Self; 3], [Self; 3], [Self; 3])> {
        Some(goldilocks_ext3_sum_prod_and_diff_pairs(
            row0_flat, row1_flat, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_tile_pairs(
        weights: &[[Self; 3]],
        pairs_flat: &[[Self; 3]],
        count: usize,
        need_g1: bool,
    ) -> Option<([Self; 3], [Self; 3], [Self; 3])> {
        Some(goldilocks_ext3_sumcheck_tile_pairs(
            weights, pairs_flat, count, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_quad_pairs(
        a: &[[Self; 3]],
        b: &[[Self; 3]],
    ) -> Option<([Self; 3], [Self; 3])> {
        Some(goldilocks_ext3_sumcheck_quad_pairs(a, b))
    }
    #[inline]
    fn specialized_logup_gkr_leaf_round0_chunk(
        tail_eq: &[[Self; 3]],
        qn: &[[Self; 3]],
    ) -> Option<([Self; 3], [Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe { super::simd_avx512::ext3_logup_gkr_leaf_round0_avx512(tail_eq, qn) });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_chunk(
        tail_eq: &[[Self; 3]],
        pc: &[[Self; 3]],
        qc: &[[Self; 3]],
        batch_alpha: &[Self; 3],
    ) -> Option<([Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext3_logup_gkr_internal_round0_avx512(tail_eq, pc, qc, batch_alpha)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_leaf_projective_chunk(
        tail_eq: &[[Self; 3]],
        q0: &[[Self; 3]],
        q1: &[[Self; 3]],
    ) -> Option<([Self; 3], [Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext3_logup_gkr_leaf_projective_avx512(tail_eq, q0, q1)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_projective_chunk(
        tail_eq: &[[Self; 3]],
        p0: &[[Self; 3]],
        p1: &[[Self; 3]],
        q0: &[[Self; 3]],
        q1: &[[Self; 3]],
        batch_alpha: &[Self; 3],
    ) -> Option<([Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext3_logup_gkr_projective_avx512(
                    tail_eq, p0, p1, q0, q1, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_fold_pairs_linear(
        dst: &mut [[Self; 3]],
        src: &[[Self; 3]],
        alpha: &[Self; 3],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len() >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext3_fold_pairs_linear_avx512(dst, src, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_pairs_linear_inplace(
        buf: &mut [[Self; 3]],
        len: usize,
        alpha: &[Self; 3],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if len >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext3_fold_pairs_linear_inplace_avx512(buf, len, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_rows_linear(
        dst: &mut [[Self; 3]],
        row0: &[[Self; 3]],
        row1: &[[Self; 3]],
        alpha: &[Self; 3],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len().min(row0.len()).min(row1.len()) >= 8 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext3_fold_rows_linear_avx512(dst, row0, row1, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_mult_gkr_fold_quads_strided(
        dst_flat: &mut [[Self; 3]],
        src: &[[Self; 3]],
        stride: usize,
        col_off: usize,
        a_scale: &[Self; 3],
        rho: &[Self; 3],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if src.len() >= 32 && has_avx512_dq_vl() {
            unsafe {
                super::simd_avx512::ext3_mult_gkr_fold_quads_strided_avx512(
                    dst_flat, src, stride, col_off, a_scale, rho,
                )
            };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_with_parent_chunk(
        tail_eq: &[[Self; 3]],
        pp_v: &[[Self; 3]],
        pq_v: &[[Self; 3]],
        pc: &[[Self; 3]],
        qc: &[[Self; 3]],
        batch_alpha: &[Self; 3],
    ) -> Option<([Self; 3], [Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext3_logup_gkr_int_r0_parent_avx512(
                    tail_eq, pp_v, pq_v, pc, qc, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_leaf_tile(
        tail_eq: &[[Self; 3]],
        alpha_p: &[[Self; 3]],
        u0_vecs: &[&[[Self; 3]]],
        q1_vecs: &[&[[Self; 3]]],
    ) -> Option<([Self; 3], [Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext3_logup_gkr_scaled_leaf_avx512(
                    tail_eq, alpha_p, u0_vecs, q1_vecs,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_interior_tile(
        tail_eq: &[[Self; 3]],
        p0_vecs: &[&[[Self; 3]]],
        p1_vecs: &[&[[Self; 3]]],
        q0_vecs: &[&[[Self; 3]]],
        q1_vecs: &[&[[Self; 3]]],
    ) -> Option<([Self; 3], [Self; 3])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext3_logup_gkr_scaled_interior_avx512(
                    tail_eq, p0_vecs, p1_vecs, q0_vecs, q1_vecs,
                )
            });
        }
        None
    }
}
/// Degree-3 polynomial-basis extension defined by X^3-7 (`|E| = p^3 ≈ 2^192`),
/// enabling full 128-bit Classical-ROM security under BEEP (`refs/2026-2930.pdf`).
pub type GoldilocksExtension3 = BinomialExtensionField<Goldilocks, 3>;

#[test]
fn ext3_and_ext5_lazy_avx512_kernels_match_naive() {
    use crate::AbstractExtensionField;
    fn check<const D: usize>()
    where
        Goldilocks: crate::BinomialExtensionParameters<D>,
    {
        let mut seed = 0x3141_5926_5358_9793u64 ^ (D as u64);
        let mut next_ext = || -> BinomialExtensionField<Goldilocks, D> {
            let vals = core::array::from_fn(|d| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                if d == 0 && (seed & 7) == 0 {
                    Goldilocks::new(u64::MAX)
                } else {
                    Goldilocks::new(seed)
                }
            });
            BinomialExtensionField { value: vals }
        };
        for n in [0usize, 1, 7, 18, 65] {
            let a: Vec<_> = (0..n).map(|_| next_ext()).collect();
            let b: Vec<_> = (0..2 * n + 3).map(|_| next_ext()).collect();
            let cv: Vec<_> = (0..4 * n + 3).map(|_| next_ext()).collect();

            let exp_dot = a.iter().zip(&b).fold(
                BinomialExtensionField::<Goldilocks, D>::zero(),
                |acc, (&x, &y)| acc + x * y,
            );
            assert_eq!(BinomialExtensionField::<Goldilocks, D>::dot_ext(&a, &b), exp_dot);

            let pairs = b.len().min(cv.len()) / 2;
            let exp_quad = (0..pairs).fold(
                (
                    BinomialExtensionField::<Goldilocks, D>::zero(),
                    BinomialExtensionField::<Goldilocks, D>::zero(),
                ),
                |(s0, s2), i| {
                    let x0 = b[2 * i];
                    let dx = b[2 * i + 1] - x0;
                    let y0 = cv[2 * i];
                    let dy = cv[2 * i + 1] - y0;
                    (s0 + x0 * y0, s2 + dx * dy)
                },
            );
            assert_eq!(
                <BinomialExtensionField<Goldilocks, D> as Field>::sumcheck_quad_pairs(&b, &cv),
                exp_quad
            );

            let row_cnt = 17usize;
            let coeffs: Vec<_> = (0..row_cnt).map(|_| next_ext()).collect();
            let base_rows: Vec<Vec<Goldilocks>> = (0..row_cnt)
                .map(|_| (0..n).map(|_| next_ext().value[0]).collect())
                .collect();
            let row_refs: Vec<&[Goldilocks]> = base_rows.iter().map(Vec::as_slice).collect();
            let mut combined = a.clone();
            let mut exp_comb = a.clone();
            BinomialExtensionField::<Goldilocks, D>::combine_base_rows(&mut combined, &coeffs, &row_refs);
            for (c, r) in coeffs.iter().zip(&row_refs) {
                for (dst, &x) in exp_comb.iter_mut().zip(*r) {
                    *dst += *c * x;
                }
            }
            assert_eq!(combined, exp_comb);

            let xs: Vec<Goldilocks> = (0..n).map(|_| next_ext().value[0]).collect();
            let exp_db = a.iter().zip(&xs).fold(
                BinomialExtensionField::<Goldilocks, D>::zero(),
                |acc, (&w, &x)| acc + w * x,
            );
            assert_eq!(BinomialExtensionField::<Goldilocks, D>::dot_base(&a, &xs), exp_db);
        }
        for (num_b, count) in [(0usize, 18usize), (1, 1), (13, 18)] {
            let weights: Vec<_> = (0..num_b).map(|_| next_ext()).collect();
            let pairs: Vec<[BinomialExtensionField<Goldilocks, D>; 2]> =
                (0..2 * num_b * count).map(|_| [next_ext(), next_ext()]).collect();
            for need_g1 in [false, true] {
                let mut exp0 = BinomialExtensionField::<Goldilocks, D>::zero();
                let mut exp1 = BinomialExtensionField::<Goldilocks, D>::zero();
                let mut exp_inf = BinomialExtensionField::<Goldilocks, D>::zero();
                for b in 0..num_b {
                    let mut p0 = BinomialExtensionField::<Goldilocks, D>::zero();
                    let mut p1 = BinomialExtensionField::<Goldilocks, D>::zero();
                    let mut pinf = BinomialExtensionField::<Goldilocks, D>::zero();
                    let base = 2 * b * count;
                    for ci in 0..count {
                        let [v0_0, v1_0] = pairs[base + ci];
                        let [v0_1, v1_1] = pairs[base + count + ci];
                        p0 += v0_0 * v1_0;
                        pinf += (v0_1 - v0_0) * (v1_1 - v1_0);
                        if need_g1 {
                            p1 += v0_1 * v1_1;
                        }
                    }
                    exp0 += weights[b] * p0;
                    exp_inf += weights[b] * pinf;
                    if need_g1 {
                        exp1 += weights[b] * p1;
                    }
                }
                assert_eq!(
                    BinomialExtensionField::<Goldilocks, D>::sumcheck_tile_pairs(
                        &weights, &pairs, count, need_g1,
                    ),
                    (exp0, exp1, exp_inf)
                );
            }
        }
    }
    check::<3>();
    check::<5>();
}

/// Fast `GoldilocksExtension6` multiplication (`F[X]/(X^6 - 7)`) using lazy 160-bit
/// accumulation and only 6 Goldilocks reductions (down from 18+ modular muls and ~30 modular adds).
/// Maximum accumulator carry `hi <= 36 < 2^32`, unconditionally safe for `reduce160`.
#[inline(always)]
fn goldilocks_ext6_mul(a: &[Goldilocks; 6], b: &[Goldilocks; 6]) -> [Goldilocks; 6] {
    use crate::modulus::reduce160;
    let a0 = a[0].0 as u128;
    let a1 = a[1].0 as u128;
    let a2 = a[2].0 as u128;
    let a3 = a[3].0 as u128;
    let a4 = a[4].0 as u128;
    let a5 = a[5].0 as u128;
    let b0 = b[0].0 as u128;
    let b1 = b[1].0 as u128;
    let b2 = b[2].0 as u128;
    let b3 = b[3].0 as u128;
    let b4 = b[4].0 as u128;
    let b5 = b[5].0 as u128;

    // c0 = a0*b0 + 7*(a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1)
    let (lo, hi) = add160(a1 * b5, 0, a2 * b4);
    let (lo, hi) = add160(lo, hi, a3 * b3);
    let (lo, hi) = add160(lo, hi, a4 * b2);
    let (lo, hi) = add160(lo, hi, a5 * b1);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b0);
    let c0 = Goldilocks::new(reduce160(lo, hi));

    // c1 = a0*b1 + a1*b0 + 7*(a2*b5 + a3*b4 + a4*b3 + a5*b2)
    let (lo, hi) = add160(a2 * b5, 0, a3 * b4);
    let (lo, hi) = add160(lo, hi, a4 * b3);
    let (lo, hi) = add160(lo, hi, a5 * b2);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b1);
    let (lo, hi) = add160(lo, hi, a1 * b0);
    let c1 = Goldilocks::new(reduce160(lo, hi));

    // c2 = a0*b2 + a1*b1 + a2*b0 + 7*(a3*b5 + a4*b4 + a5*b3)
    let (lo, hi) = add160(a3 * b5, 0, a4 * b4);
    let (lo, hi) = add160(lo, hi, a5 * b3);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b2);
    let (lo, hi) = add160(lo, hi, a1 * b1);
    let (lo, hi) = add160(lo, hi, a2 * b0);
    let c2 = Goldilocks::new(reduce160(lo, hi));

    // c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0 + 7*(a4*b5 + a5*b4)
    let (lo, hi) = add160(a4 * b5, 0, a5 * b4);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b3);
    let (lo, hi) = add160(lo, hi, a1 * b2);
    let (lo, hi) = add160(lo, hi, a2 * b1);
    let (lo, hi) = add160(lo, hi, a3 * b0);
    let c3 = Goldilocks::new(reduce160(lo, hi));

    // c4 = a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 + 7*(a5*b5)
    let (lo, hi) = mul7_160(a5 * b5, 0);
    let (lo, hi) = add160(lo, hi, a0 * b4);
    let (lo, hi) = add160(lo, hi, a1 * b3);
    let (lo, hi) = add160(lo, hi, a2 * b2);
    let (lo, hi) = add160(lo, hi, a3 * b1);
    let (lo, hi) = add160(lo, hi, a4 * b0);
    let c4 = Goldilocks::new(reduce160(lo, hi));

    // c5 = a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0
    let (lo, hi) = add160(a0 * b5, 0, a1 * b4);
    let (lo, hi) = add160(lo, hi, a2 * b3);
    let (lo, hi) = add160(lo, hi, a3 * b2);
    let (lo, hi) = add160(lo, hi, a4 * b1);
    let (lo, hi) = add160(lo, hi, a5 * b0);
    let c5 = Goldilocks::new(reduce160(lo, hi));

    [c0, c1, c2, c3, c4, c5]
}

/// Lazy 160-bit accumulator for `GoldilocksExtension6` (`F[X]/(X^6 - 7)`),
/// deferring both `* 7` and `reduce160` across up to `2^20` extension products (`hi < 2^26 << 2^31`).
#[derive(Copy, Clone, Default)]
struct Ext6Acc160 {
    u_lo: [u128; 6],
    u_hi: [u64; 6],
    w_lo: [u128; 5],
    w_hi: [u64; 5],
}

impl Ext6Acc160 {
    #[inline(always)]
    fn mac(&mut self, a: &[Goldilocks; 6], b: &[Goldilocks; 6]) {
        let a0 = a[0].0 as u128;
        let a1 = a[1].0 as u128;
        let a2 = a[2].0 as u128;
        let a3 = a[3].0 as u128;
        let a4 = a[4].0 as u128;
        let a5 = a[5].0 as u128;
        let b0 = b[0].0 as u128;
        let b1 = b[1].0 as u128;
        let b2 = b[2].0 as u128;
        let b3 = b[3].0 as u128;
        let b4 = b[4].0 as u128;
        let b5 = b[5].0 as u128;

        // c0 = a0*b0 + 7*(a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1)
        (self.u_lo[0], self.u_hi[0]) = add160(self.u_lo[0], self.u_hi[0], a0 * b0);
        let (wl0, wh0) = add160(self.w_lo[0], self.w_hi[0], a1 * b5);
        let (wl0, wh0) = add160(wl0, wh0, a2 * b4);
        let (wl0, wh0) = add160(wl0, wh0, a3 * b3);
        let (wl0, wh0) = add160(wl0, wh0, a4 * b2);
        (self.w_lo[0], self.w_hi[0]) = add160(wl0, wh0, a5 * b1);

        // c1 = a0*b1 + a1*b0 + 7*(a2*b5 + a3*b4 + a4*b3 + a5*b2)
        let (ul1, uh1) = add160(self.u_lo[1], self.u_hi[1], a0 * b1);
        (self.u_lo[1], self.u_hi[1]) = add160(ul1, uh1, a1 * b0);
        let (wl1, wh1) = add160(self.w_lo[1], self.w_hi[1], a2 * b5);
        let (wl1, wh1) = add160(wl1, wh1, a3 * b4);
        let (wl1, wh1) = add160(wl1, wh1, a4 * b3);
        (self.w_lo[1], self.w_hi[1]) = add160(wl1, wh1, a5 * b2);

        // c2 = a0*b2 + a1*b1 + a2*b0 + 7*(a3*b5 + a4*b4 + a5*b3)
        let (ul2, uh2) = add160(self.u_lo[2], self.u_hi[2], a0 * b2);
        let (ul2, uh2) = add160(ul2, uh2, a1 * b1);
        (self.u_lo[2], self.u_hi[2]) = add160(ul2, uh2, a2 * b0);
        let (wl2, wh2) = add160(self.w_lo[2], self.w_hi[2], a3 * b5);
        let (wl2, wh2) = add160(wl2, wh2, a4 * b4);
        (self.w_lo[2], self.w_hi[2]) = add160(wl2, wh2, a5 * b3);

        // c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0 + 7*(a4*b5 + a5*b4)
        let (ul3, uh3) = add160(self.u_lo[3], self.u_hi[3], a0 * b3);
        let (ul3, uh3) = add160(ul3, uh3, a1 * b2);
        let (ul3, uh3) = add160(ul3, uh3, a2 * b1);
        (self.u_lo[3], self.u_hi[3]) = add160(ul3, uh3, a3 * b0);
        let (wl3, wh3) = add160(self.w_lo[3], self.w_hi[3], a4 * b5);
        (self.w_lo[3], self.w_hi[3]) = add160(wl3, wh3, a5 * b4);

        // c4 = a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 + 7*(a5*b5)
        let (ul4, uh4) = add160(self.u_lo[4], self.u_hi[4], a0 * b4);
        let (ul4, uh4) = add160(ul4, uh4, a1 * b3);
        let (ul4, uh4) = add160(ul4, uh4, a2 * b2);
        let (ul4, uh4) = add160(ul4, uh4, a3 * b1);
        (self.u_lo[4], self.u_hi[4]) = add160(ul4, uh4, a4 * b0);
        (self.w_lo[4], self.w_hi[4]) = add160(self.w_lo[4], self.w_hi[4], a5 * b5);

        // c5 = a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0
        let (ul5, uh5) = add160(self.u_lo[5], self.u_hi[5], a0 * b5);
        let (ul5, uh5) = add160(ul5, uh5, a1 * b4);
        let (ul5, uh5) = add160(ul5, uh5, a2 * b3);
        let (ul5, uh5) = add160(ul5, uh5, a3 * b2);
        let (ul5, uh5) = add160(ul5, uh5, a4 * b1);
        (self.u_lo[5], self.u_hi[5]) = add160(ul5, uh5, a5 * b0);
    }

    #[inline(always)]
    fn finish(self) -> [Goldilocks; 6] {
        use crate::modulus::reduce160;
        let (wl0, wh0) = mul7_160(self.w_lo[0], self.w_hi[0]);
        let (lo0, hi0) = add160_wide(self.u_lo[0], self.u_hi[0], wl0, wh0);
        let (wl1, wh1) = mul7_160(self.w_lo[1], self.w_hi[1]);
        let (lo1, hi1) = add160_wide(self.u_lo[1], self.u_hi[1], wl1, wh1);
        let (wl2, wh2) = mul7_160(self.w_lo[2], self.w_hi[2]);
        let (lo2, hi2) = add160_wide(self.u_lo[2], self.u_hi[2], wl2, wh2);
        let (wl3, wh3) = mul7_160(self.w_lo[3], self.w_hi[3]);
        let (lo3, hi3) = add160_wide(self.u_lo[3], self.u_hi[3], wl3, wh3);
        let (wl4, wh4) = mul7_160(self.w_lo[4], self.w_hi[4]);
        let (lo4, hi4) = add160_wide(self.u_lo[4], self.u_hi[4], wl4, wh4);
        [
            Goldilocks::new(reduce160(lo0, hi0)),
            Goldilocks::new(reduce160(lo1, hi1)),
            Goldilocks::new(reduce160(lo2, hi2)),
            Goldilocks::new(reduce160(lo3, hi3)),
            Goldilocks::new(reduce160(lo4, hi4)),
            Goldilocks::new(reduce160(self.u_lo[5], self.u_hi[5])),
        ]
    }
}

#[inline]
pub(super) fn goldilocks_ext6_dot_scalar(a: &[[Goldilocks; 6]], b: &[[Goldilocks; 6]]) -> [Goldilocks; 6] {
    let n = a.len().min(b.len());
    let mut total = [Goldilocks::zero(); 6];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext6Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext6_dot(a: &[[Goldilocks; 6]], b: &[[Goldilocks; 6]]) -> [Goldilocks; 6] {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext6_dot_avx512(a, b) };
        }
    }
    goldilocks_ext6_dot_scalar(a, b)
}

#[inline]
fn goldilocks_ext6_dot_stride2(a: &[[Goldilocks; 6]], b: &[[Goldilocks; 6]]) -> [Goldilocks; 6] {
    #[cfg(target_arch = "x86_64")]
    if a.len().min(b.len() / 2) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext6_dot_stride2_avx512(a, b) };
    }
    let n = a.len().min(b.len().div_ceil(2));
    let mut total = [Goldilocks::zero(); 6];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext6Acc160::default();
        for i in start..end {
            acc.mac(&a[i], &b[2 * i]);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
fn goldilocks_ext6_dot_quad_diff(w: &[[Goldilocks; 6]], cv: &[[Goldilocks; 6]]) -> [Goldilocks; 6] {
    #[cfg(target_arch = "x86_64")]
    if w.len().min(cv.len() / 4) >= 16 && has_avx512_dq_vl() {
        return unsafe { super::simd_avx512::ext6_dot_quad_diff_avx512(w, cv) };
    }
    let n = w.len().min(cv.len() / 4);
    let mut total = [Goldilocks::zero(); 6];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc = Ext6Acc160::default();
        for i in start..end {
            let dv0 = ext_sub(&cv[4 * i + 2], &cv[4 * i]);
            let dv1 = ext_sub(&cv[4 * i + 3], &cv[4 * i + 1]);
            let prod = goldilocks_ext6_mul(&dv0, &dv1);
            acc.mac(&w[i], &prod);
        }
        let part = acc.finish();
        total = if start == 0 { part } else { ext_add(total, part) };
        start = end;
    }
    total
}

#[inline]
pub(super) fn goldilocks_ext6_sum_prod_and_diff_pairs_scalar(
    row0_flat: &[[Goldilocks; 6]],
    row1_flat: &[[Goldilocks; 6]],
    need_g1: bool,
) -> ([Goldilocks; 6], [Goldilocks; 6], [Goldilocks; 6]) {
    let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
    let mut p0_tot = [Goldilocks::zero(); 6];
    let mut p1_tot = [Goldilocks::zero(); 6];
    let mut pinf_tot = [Goldilocks::zero(); 6];
    let mut start = 0usize;
    while start < n {
        let end = (start + EXT_DOT_TILE).min(n);
        let mut acc0 = Ext6Acc160::default();
        let mut acc1 = Ext6Acc160::default();
        let mut acc_inf = Ext6Acc160::default();
        for i in start..end {
            let v0_0 = &row0_flat[2 * i];
            let v1_0 = &row0_flat[2 * i + 1];
            let v0_1 = &row1_flat[2 * i];
            let v1_1 = &row1_flat[2 * i + 1];
            acc0.mac(v0_0, v1_0);
            let dv0 = ext_sub(v0_1, v0_0);
            let dv1 = ext_sub(v1_1, v1_0);
            acc_inf.mac(&dv0, &dv1);
            if need_g1 {
                acc1.mac(v0_1, v1_1);
            }
        }
        let f0 = acc0.finish();
        let finf = acc_inf.finish();
        p0_tot = if start == 0 { f0 } else { ext_add(p0_tot, f0) };
        pinf_tot = if start == 0 { finf } else { ext_add(pinf_tot, finf) };
        if need_g1 {
            let f1 = acc1.finish();
            p1_tot = if start == 0 { f1 } else { ext_add(p1_tot, f1) };
        }
        start = end;
    }
    (p0_tot, p1_tot, pinf_tot)
}

#[inline]
fn goldilocks_ext6_sum_prod_and_diff_pairs(
    row0_flat: &[[Goldilocks; 6]],
    row1_flat: &[[Goldilocks; 6]],
    need_g1: bool,
) -> ([Goldilocks; 6], [Goldilocks; 6], [Goldilocks; 6]) {
    #[cfg(target_arch = "x86_64")]
    {
        if (row0_flat.len() / 2).min(row1_flat.len() / 2) >= 16
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe {
                super::simd_avx512::ext6_sum_prod_and_diff_pairs_avx512(
                    row0_flat, row1_flat, need_g1,
                )
            };
        }
    }
    goldilocks_ext6_sum_prod_and_diff_pairs_scalar(row0_flat, row1_flat, need_g1)
}

#[inline]
fn goldilocks_ext6_sumcheck_tile_pairs(
    weights: &[[Goldilocks; 6]],
    pairs_flat: &[[Goldilocks; 6]],
    count: usize,
    need_g1: bool,
) -> ([Goldilocks; 6], [Goldilocks; 6], [Goldilocks; 6]) {
    let row_stride = 2 * count;
    let num_b = weights.len().min(pairs_flat.len() / (2 * row_stride));
    #[cfg(target_arch = "x86_64")]
    if !need_g1 && count <= 64 && num_b >= 8 && has_avx512_dq_vl() {
        let (s0, sinf) = unsafe {
            super::simd_avx512::ext6_sumcheck_tile_pairs_avx512(weights, pairs_flat, count)
        };
        return (s0, [Goldilocks::zero(); 6], sinf);
    }
    let mut s0_tot = [Goldilocks::zero(); 6];
    let mut s1_tot = [Goldilocks::zero(); 6];
    let mut sinf_tot = [Goldilocks::zero(); 6];
    let mut start_b = 0usize;
    while start_b < num_b {
        let end_b = (start_b + EXT_DOT_TILE).min(num_b);
        let mut s0_acc = Ext6Acc160::default();
        let mut s1_acc = Ext6Acc160::default();
        let mut sinf_acc = Ext6Acc160::default();
        for b in start_b..end_b {
            let base = 2 * b * row_stride;
            let row0 = &pairs_flat[base..base + row_stride];
            let row1 = &pairs_flat[base + row_stride..base + 2 * row_stride];
            let (p0, p1, pinf) = if count >= 16 || count > EXT_DOT_TILE {
                goldilocks_ext6_sum_prod_and_diff_pairs(row0, row1, need_g1)
            } else {
                let mut acc0 = Ext6Acc160::default();
                let mut acc1 = Ext6Acc160::default();
                let mut acc_inf = Ext6Acc160::default();
                for i in 0..count {
                    let v0_0 = &row0[2 * i];
                    let v1_0 = &row0[2 * i + 1];
                    let v0_1 = &row1[2 * i];
                    let v1_1 = &row1[2 * i + 1];
                    acc0.mac(v0_0, v1_0);
                    let dv0 = ext_sub(v0_1, v0_0);
                    let dv1 = ext_sub(v1_1, v1_0);
                    acc_inf.mac(&dv0, &dv1);
                    if need_g1 {
                        acc1.mac(v0_1, v1_1);
                    }
                }
                (
                    acc0.finish(),
                    if need_g1 { acc1.finish() } else { [Goldilocks::zero(); 6] },
                    acc_inf.finish(),
                )
            };
            let w = &weights[b];
            s0_acc.mac(w, &p0);
            sinf_acc.mac(w, &pinf);
            if need_g1 {
                s1_acc.mac(w, &p1);
            }
        }
        let f0 = s0_acc.finish();
        let finf = sinf_acc.finish();
        s0_tot = if start_b == 0 { f0 } else { ext_add(s0_tot, f0) };
        sinf_tot = if start_b == 0 { finf } else { ext_add(sinf_tot, finf) };
        if need_g1 {
            let f1 = s1_acc.finish();
            s1_tot = if start_b == 0 { f1 } else { ext_add(s1_tot, f1) };
        }
        start_b = end_b;
    }
    (s0_tot, s1_tot, sinf_tot)
}

#[inline]
pub(super) fn goldilocks_ext6_sumcheck_quad_pairs_scalar(
    a: &[[Goldilocks; 6]],
    b: &[[Goldilocks; 6]],
) -> ([Goldilocks; 6], [Goldilocks; 6]) {
    let pairs = a.len().min(b.len()) / 2;
    let mut s0_tot = [Goldilocks::zero(); 6];
    let mut s2_tot = [Goldilocks::zero(); 6];
    let mut start = 0usize;
    while start < pairs {
        let end = (start + EXT_DOT_TILE).min(pairs);
        let mut acc0 = Ext6Acc160::default();
        let mut acc2 = Ext6Acc160::default();
        for i in start..end {
            let a0 = &a[2 * i];
            let b0 = &b[2 * i];
            acc0.mac(a0, b0);
            let da = ext_sub(&a[2 * i + 1], a0);
            let db = ext_sub(&b[2 * i + 1], b0);
            acc2.mac(&da, &db);
        }
        let f0 = acc0.finish();
        let f2 = acc2.finish();
        s0_tot = if start == 0 { f0 } else { ext_add(s0_tot, f0) };
        s2_tot = if start == 0 { f2 } else { ext_add(s2_tot, f2) };
        start = end;
    }
    (s0_tot, s2_tot)
}

#[inline]
fn goldilocks_ext6_sumcheck_quad_pairs(
    a: &[[Goldilocks; 6]],
    b: &[[Goldilocks; 6]],
) -> ([Goldilocks; 6], [Goldilocks; 6]) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len().min(b.len()) >= 32
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return unsafe { super::simd_avx512::ext6_sumcheck_quad_pairs_avx512(a, b) };
        }
    }
    goldilocks_ext6_sumcheck_quad_pairs_scalar(a, b)
}

impl crate::BinomialExtensionParameters<6> for Goldilocks {
    // Verified: 7^((p-1)/2) != 1 and 7^((p-1)/3) != 1 mod p, so X^6 - 7 is irreducible over GF(p).
    fn binomial_w() -> Self {
        Self::new(7)
    }
    // 7^((p - 1) / 6) mod p (primitive 6th root of unity in Goldilocks).
    fn binomial_dth_root() -> Self {
        Self::new(18446744065119617026)
    }
    #[inline(always)]
    fn specialized_mul(a: &[Self; 6], b: &[Self; 6]) -> Option<[Self; 6]> {
        Some(goldilocks_ext6_mul(a, b))
    }
    #[inline]
    fn specialized_dot_base(ws: &[[Self; 6]], xs: &[Self]) -> Option<[Self; 6]> {
        goldilocks_dot_base_160::<6>(ws, xs)
    }
    #[inline]
    fn specialized_dot_base_multi(
        ws_list: &[&[[Self; 6]]],
        xs: &[Self],
    ) -> Option<Vec<[Self; 6]>> {
        goldilocks_dot_base_multi_160::<6>(ws_list, xs)
    }
    #[inline]
    fn specialized_combine_base_rows(
        out: &mut [[Self; 6]],
        coeffs: &[[Self; 6]],
        rows: &[&[Self]],
    ) -> bool {
        goldilocks_combine_base_rows_160::<6>(out, coeffs, rows)
    }
    #[inline]
    fn specialized_dot_ext(a: &[[Self; 6]], b: &[[Self; 6]]) -> Option<[Self; 6]> {
        Some(goldilocks_ext6_dot(a, b))
    }
    #[inline]
    fn specialized_dot_ext_stride2(a: &[[Self; 6]], b: &[[Self; 6]]) -> Option<[Self; 6]> {
        Some(goldilocks_ext6_dot_stride2(a, b))
    }
    #[inline]
    fn specialized_dot_ext_quad_diff(w: &[[Self; 6]], cv: &[[Self; 6]]) -> Option<[Self; 6]> {
        Some(goldilocks_ext6_dot_quad_diff(w, cv))
    }
    #[inline]
    fn specialized_sum_prod_and_diff_pairs(
        row0_flat: &[[Self; 6]],
        row1_flat: &[[Self; 6]],
        need_g1: bool,
    ) -> Option<([Self; 6], [Self; 6], [Self; 6])> {
        Some(goldilocks_ext6_sum_prod_and_diff_pairs(
            row0_flat, row1_flat, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_tile_pairs(
        weights: &[[Self; 6]],
        pairs_flat: &[[Self; 6]],
        count: usize,
        need_g1: bool,
    ) -> Option<([Self; 6], [Self; 6], [Self; 6])> {
        Some(goldilocks_ext6_sumcheck_tile_pairs(
            weights, pairs_flat, count, need_g1,
        ))
    }
    #[inline]
    fn specialized_sumcheck_quad_pairs(
        a: &[[Self; 6]],
        b: &[[Self; 6]],
    ) -> Option<([Self; 6], [Self; 6])> {
        Some(goldilocks_ext6_sumcheck_quad_pairs(a, b))
    }
    #[inline]
    fn specialized_logup_gkr_leaf_round0_chunk(
        tail_eq: &[[Self; 6]],
        qn: &[[Self; 6]],
    ) -> Option<([Self; 6], [Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe { super::simd_avx512::ext6_logup_gkr_leaf_round0_avx512(tail_eq, qn) });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_chunk(
        tail_eq: &[[Self; 6]],
        pc: &[[Self; 6]],
        qc: &[[Self; 6]],
        batch_alpha: &[Self; 6],
    ) -> Option<([Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext6_logup_gkr_internal_round0_avx512(tail_eq, pc, qc, batch_alpha)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_leaf_projective_chunk(
        tail_eq: &[[Self; 6]],
        q0: &[[Self; 6]],
        q1: &[[Self; 6]],
    ) -> Option<([Self; 6], [Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext6_logup_gkr_leaf_projective_avx512(tail_eq, q0, q1)
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_projective_chunk(
        tail_eq: &[[Self; 6]],
        p0: &[[Self; 6]],
        p1: &[[Self; 6]],
        q0: &[[Self; 6]],
        q1: &[[Self; 6]],
        batch_alpha: &[Self; 6],
    ) -> Option<([Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext6_logup_gkr_projective_avx512(
                    tail_eq, p0, p1, q0, q1, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_fold_pairs_linear(
        dst: &mut [[Self; 6]],
        src: &[[Self; 6]],
        alpha: &[Self; 6],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len() >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext6_fold_pairs_linear_avx512(dst, src, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_pairs_linear_inplace(
        buf: &mut [[Self; 6]],
        len: usize,
        alpha: &[Self; 6],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if len >= 16 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext6_fold_pairs_linear_inplace_avx512(buf, len, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_fold_rows_linear(
        dst: &mut [[Self; 6]],
        row0: &[[Self; 6]],
        row1: &[[Self; 6]],
        alpha: &[Self; 6],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if dst.len().min(row0.len()).min(row1.len()) >= 8 && has_avx512_dq_vl() {
            unsafe { super::simd_avx512::ext6_fold_rows_linear_avx512(dst, row0, row1, alpha) };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_mult_gkr_fold_quads_strided(
        dst_flat: &mut [[Self; 6]],
        src: &[[Self; 6]],
        stride: usize,
        col_off: usize,
        a_scale: &[Self; 6],
        rho: &[Self; 6],
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if src.len() >= 32 && has_avx512_dq_vl() {
            unsafe {
                super::simd_avx512::ext6_mult_gkr_fold_quads_strided_avx512(
                    dst_flat, src, stride, col_off, a_scale, rho,
                )
            };
            return true;
        }
        false
    }
    #[inline]
    fn specialized_logup_gkr_internal_round0_with_parent_chunk(
        tail_eq: &[[Self; 6]],
        pp_v: &[[Self; 6]],
        pq_v: &[[Self; 6]],
        pc: &[[Self; 6]],
        qc: &[[Self; 6]],
        batch_alpha: &[Self; 6],
    ) -> Option<([Self; 6], [Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext6_logup_gkr_int_r0_parent_avx512(
                    tail_eq, pp_v, pq_v, pc, qc, batch_alpha,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_leaf_tile(
        tail_eq: &[[Self; 6]],
        alpha_p: &[[Self; 6]],
        u0_vecs: &[&[[Self; 6]]],
        q1_vecs: &[&[[Self; 6]]],
    ) -> Option<([Self; 6], [Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext6_logup_gkr_scaled_leaf_avx512(
                    tail_eq, alpha_p, u0_vecs, q1_vecs,
                )
            });
        }
        None
    }
    #[inline]
    fn specialized_logup_gkr_scaled_interior_tile(
        tail_eq: &[[Self; 6]],
        p0_vecs: &[&[[Self; 6]]],
        p1_vecs: &[&[[Self; 6]]],
        q0_vecs: &[&[[Self; 6]]],
        q1_vecs: &[&[[Self; 6]]],
    ) -> Option<([Self; 6], [Self; 6])> {
        #[cfg(target_arch = "x86_64")]
        if tail_eq.len() >= 16 && has_avx512_dq_vl() {
            return Some(unsafe {
                super::simd_avx512::ext6_logup_gkr_scaled_interior_avx512(
                    tail_eq, p0_vecs, p1_vecs, q0_vecs, q1_vecs,
                )
            });
        }
        None
    }
}
/// Degree-6 polynomial-basis extension defined by X^6-7 (`|E| = p^6 ≈ 2^384`),
/// enabling full 128-bit adaptive post-quantum QROM security under `refs/2025-2166.pdf`.
pub type GoldilocksExtension6 = BinomialExtensionField<Goldilocks, 6>;

#[test]
fn ext6_lazy_kernels_match_naive() {
    use crate::AbstractExtensionField;
    let mut seed = 0x517c_c1b7_2722_0a95u64;
    let mut next_ext = || -> GoldilocksExtension6 {
        let vals = core::array::from_fn(|d| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            if d == 0 && (seed & 7) == 0 {
                Goldilocks::new(u64::MAX)
            } else {
                Goldilocks::new(seed)
            }
        });
        GoldilocksExtension6 { value: vals }
    };

    for n in [0usize, 1, 2, 3, 19, 257] {
        let a: Vec<_> = (0..n).map(|_| next_ext()).collect();
        let b: Vec<_> = (0..2 * n + 3).map(|_| next_ext()).collect();
        let cv: Vec<_> = (0..4 * n + 3).map(|_| next_ext()).collect();

        let expected_dot = a
            .iter()
            .zip(&b)
            .fold(GoldilocksExtension6::zero(), |acc, (&x, &y)| acc + x * y);
        assert_eq!(GoldilocksExtension6::dot_ext(&a, &b), expected_dot);

        let quad_pairs = b.len().min(cv.len()) / 2;
        let expected_quad = (0..quad_pairs).fold(
            (GoldilocksExtension6::zero(), GoldilocksExtension6::zero()),
            |(s0, s2), i| {
                let x0 = b[2 * i];
                let dx = b[2 * i + 1] - x0;
                let y0 = cv[2 * i];
                let dy = cv[2 * i + 1] - y0;
                (s0 + x0 * y0, s2 + dx * dy)
            },
        );
        assert_eq!(
            <GoldilocksExtension6 as Field>::sumcheck_quad_pairs(&b, &cv),
            expected_quad
        );

        let row_cnt = 17usize;
        let coeffs: Vec<_> = (0..row_cnt).map(|_| next_ext()).collect();
        let base_rows: Vec<Vec<Goldilocks>> = (0..row_cnt)
            .map(|_| (0..n).map(|_| next_ext().value[0]).collect())
            .collect();
        let row_refs: Vec<&[Goldilocks]> = base_rows.iter().map(Vec::as_slice).collect();
        let mut combined = a.clone();
        let mut expected_combined = a.clone();
        GoldilocksExtension6::combine_base_rows(&mut combined, &coeffs, &row_refs);
        for (c, r) in coeffs.iter().zip(&row_refs) {
            for (dst, &x) in expected_combined.iter_mut().zip(*r) {
                *dst += *c * x;
            }
        }
        assert_eq!(combined, expected_combined);

        let expected_s2 = (0..n).fold(GoldilocksExtension6::zero(), |acc, i| acc + a[i] * b[2 * i]);
        assert_eq!(GoldilocksExtension6::dot_ext_stride2(&a, &b[..2 * n]), expected_s2);

        let expected_qd = (0..n).fold(GoldilocksExtension6::zero(), |acc, i| {
            acc + a[i] * ((cv[4 * i + 2] - cv[4 * i]) * (cv[4 * i + 3] - cv[4 * i + 1]))
        });
        assert_eq!(GoldilocksExtension6::dot_ext_quad_diff(&a, &cv[..4 * n]), expected_qd);
    }

    for (num_b, count) in [(0usize, 18usize), (1, 1), (13, 9), (32, 18)] {
        let weights: Vec<_> = (0..num_b).map(|_| next_ext()).collect();
        let pairs: Vec<[GoldilocksExtension6; 2]> =
            (0..2 * num_b * count).map(|_| [next_ext(), next_ext()]).collect();
        for need_g1 in [false, true] {
            let mut exp0 = GoldilocksExtension6::zero();
            let mut exp1 = GoldilocksExtension6::zero();
            let mut exp_inf = GoldilocksExtension6::zero();
            for b in 0..num_b {
                let mut p0 = GoldilocksExtension6::zero();
                let mut p1 = GoldilocksExtension6::zero();
                let mut pinf = GoldilocksExtension6::zero();
                let base = 2 * b * count;
                for ci in 0..count {
                    let [v0_0, v1_0] = pairs[base + ci];
                    let [v0_1, v1_1] = pairs[base + count + ci];
                    p0 += v0_0 * v1_0;
                    pinf += (v0_1 - v0_0) * (v1_1 - v1_0);
                    if need_g1 {
                        p1 += v0_1 * v1_1;
                    }
                }
                assert_eq!(
                    GoldilocksExtension6::sum_prod_and_diff_pairs(
                        &pairs[base..base + count],
                        &pairs[base + count..base + 2 * count],
                        need_g1,
                    ),
                    (p0, p1, pinf)
                );
                exp0 += weights[b] * p0;
                exp_inf += weights[b] * pinf;
                if need_g1 {
                    exp1 += weights[b] * p1;
                }
            }
            assert_eq!(
                GoldilocksExtension6::sumcheck_tile_pairs(&weights, &pairs, count, need_g1),
                (exp0, exp1, exp_inf)
            );
        }
    }
}

#[test]
fn avx512_logup_gkr_and_fold_kernels_match_scalar() {
    use crate::AbstractExtensionField;

    fn check_ext<const D: usize>()
    where
        Goldilocks: crate::BinomialExtensionParameters<D>,
        BinomialExtensionField<Goldilocks, D>: AbstractExtensionField<Goldilocks>,
    {
        type Ext<const D: usize> = BinomialExtensionField<Goldilocks, D>;
        let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ (D as u64);
        let mut next_f = || -> Goldilocks {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            if (seed & 15) == 0 {
                Goldilocks::new(u64::MAX)
            } else {
                Goldilocks::new(seed)
            }
        };
        let mut next_e = || -> Ext<D> {
            Ext::<D> {
                value: core::array::from_fn(|_| next_f()),
            }
        };

        for n in [0usize, 1, 7, 15, 16, 17, 33, 64] {
            let tail_eq: Vec<_> = (0..n).map(|_| next_e()).collect();
            let qn: Vec<_> = (0..4 * n).map(|_| next_e()).collect();
            let pc: Vec<_> = (0..4 * n).map(|_| next_e()).collect();
            let p0: Vec<_> = (0..2 * n).map(|_| next_e()).collect();
            let p1: Vec<_> = (0..2 * n).map(|_| next_e()).collect();
            let q0: Vec<_> = (0..2 * n).map(|_| next_e()).collect();
            let q1: Vec<_> = (0..2 * n).map(|_| next_e()).collect();
            let alpha = next_e();

            // 1. leaf_round0
            let mut exp_sp0 = Ext::<D>::zero();
            let mut exp_sq0 = Ext::<D>::zero();
            let mut exp_sqinf = Ext::<D>::zero();
            for b in 0..n {
                let w = tail_eq[b];
                let q0_0 = qn[4 * b];
                let q1_0 = qn[4 * b + 1];
                let dq0 = qn[4 * b + 2] - q0_0;
                let dq1 = qn[4 * b + 3] - q1_0;
                exp_sp0 += w * (q0_0 + q1_0);
                exp_sq0 += w * (q0_0 * q1_0);
                exp_sqinf += w * (dq0 * dq1);
            }
            assert_eq!(
                Ext::<D>::logup_gkr_leaf_round0_chunk(&tail_eq, &qn),
                (exp_sp0, exp_sq0, exp_sqinf)
            );

            // 2. internal_round0
            let mut exp_s0 = Ext::<D>::zero();
            let mut exp_sinf = Ext::<D>::zero();
            for b in 0..n {
                let w = tail_eq[b];
                let p0_0 = pc[4 * b];
                let p1_0 = pc[4 * b + 1];
                let dp0 = pc[4 * b + 2] - p0_0;
                let dp1 = pc[4 * b + 3] - p1_0;
                let q0_0 = qn[4 * b];
                let q1_0 = qn[4 * b + 1];
                let dq0 = qn[4 * b + 2] - q0_0;
                let dq1 = qn[4 * b + 3] - q1_0;
                exp_s0 += w * (p0_0 * q1_0 + q0_0 * (p1_0 + alpha * q1_0));
                exp_sinf += w * (dp0 * dq1 + dq0 * (dp1 + alpha * dq1));
            }
            assert_eq!(
                Ext::<D>::logup_gkr_internal_round0_chunk(&tail_eq, &pc, &qn, alpha),
                (exp_s0, exp_sinf)
            );

            // 3. leaf_projective
            let mut lp_sp0 = Ext::<D>::zero();
            let mut lp_sq0 = Ext::<D>::zero();
            let mut lp_sqinf = Ext::<D>::zero();
            for b in 0..n {
                let w = tail_eq[b];
                lp_sp0 += w * (q0[2 * b] + q1[2 * b]);
                lp_sq0 += w * (q0[2 * b] * q1[2 * b]);
                lp_sqinf += w * (q0[2 * b + 1] * q1[2 * b + 1]);
            }
            assert_eq!(
                Ext::<D>::logup_gkr_leaf_projective_chunk(&tail_eq, &q0, &q1),
                (lp_sp0, lp_sq0, lp_sqinf)
            );

            // 4. general projective
            let mut gp_s0 = Ext::<D>::zero();
            let mut gp_sinf = Ext::<D>::zero();
            for b in 0..n {
                let w = tail_eq[b];
                gp_s0 += w * (p0[2 * b] * q1[2 * b] + q0[2 * b] * (p1[2 * b] + alpha * q1[2 * b]));
                gp_sinf += w
                    * (p0[2 * b + 1] * q1[2 * b + 1]
                        + q0[2 * b + 1] * (p1[2 * b + 1] + alpha * q1[2 * b + 1]));
            }
            assert_eq!(
                Ext::<D>::logup_gkr_projective_chunk(&tail_eq, &p0, &p1, &q0, &q1, alpha),
                (gp_s0, gp_sinf)
            );

            // 5. fold_pairs_linear & fold_pairs_linear_inplace
            let mut dst = vec![Ext::<D>::zero(); n];
            Ext::<D>::fold_pairs_linear(&mut dst, &p0, alpha);
            let mut inplace = p0.clone();
            Ext::<D>::fold_pairs_linear_inplace(&mut inplace, n, alpha);
            for i in 0..n {
                let exp = p0[2 * i] + alpha * (p0[2 * i + 1] - p0[2 * i]);
                assert_eq!(dst[i], exp);
                assert_eq!(inplace[i], exp);
            }

            // 6. internal_round0_with_parent
            let mut exp_pp = Ext::<D>::zero();
            let mut exp_pq = Ext::<D>::zero();
            let mut exp_inf = Ext::<D>::zero();
            for b in 0..n {
                let w = tail_eq[b];
                exp_pp += w * p0[2 * b];
                exp_pq += w * q0[2 * b];
                let dp0 = pc[4 * b + 2] - pc[4 * b];
                let dp1 = pc[4 * b + 3] - pc[4 * b + 1];
                let dq0 = qn[4 * b + 2] - qn[4 * b];
                let dq1 = qn[4 * b + 3] - qn[4 * b + 1];
                exp_inf += w * (dp0 * dq1 + dq0 * (dp1 + alpha * dq1));
            }
            assert_eq!(
                Ext::<D>::logup_gkr_internal_round0_with_parent_chunk(
                    &tail_eq, &p0, &q0, &pc, &qn, alpha
                ),
                (exp_pp, exp_pq, exp_inf)
            );

            // 7. scaled_leaf_tile & scaled_interior_tile across 5 columns
            let cols = 5usize;
            let alpha_p: Vec<Ext<D>> = (0..cols).map(|_| next_e()).collect();
            let col_p0: Vec<Vec<Ext<D>>> = (0..cols).map(|_| (0..2 * n).map(|_| next_e()).collect()).collect();
            let col_p1: Vec<Vec<Ext<D>>> = (0..cols).map(|_| (0..2 * n).map(|_| next_e()).collect()).collect();
            let col_q0: Vec<Vec<Ext<D>>> = (0..cols).map(|_| (0..2 * n).map(|_| next_e()).collect()).collect();
            let col_q1: Vec<Vec<Ext<D>>> = (0..cols).map(|_| (0..2 * n).map(|_| next_e()).collect()).collect();
            let p0_refs: Vec<&[Ext<D>]> = col_p0.iter().map(Vec::as_slice).collect();
            let p1_refs: Vec<&[Ext<D>]> = col_p1.iter().map(Vec::as_slice).collect();
            let q0_refs: Vec<&[Ext<D>]> = col_q0.iter().map(Vec::as_slice).collect();
            let q1_refs: Vec<&[Ext<D>]> = col_q1.iter().map(Vec::as_slice).collect();
            let (mut sl_u, mut sl_0, mut sl_inf) = (Ext::<D>::zero(), Ext::<D>::zero(), Ext::<D>::zero());
            let (mut si_0, mut si_inf) = (Ext::<D>::zero(), Ext::<D>::zero());
            for b in 0..n {
                let w = tail_eq[b];
                let (mut au, mut a0, mut ainf) = (Ext::<D>::zero(), Ext::<D>::zero(), Ext::<D>::zero());
                let (mut b0, mut binf) = (Ext::<D>::zero(), Ext::<D>::zero());
                for ci in 0..cols {
                    au += col_q0[ci][2 * b];
                    a0 += (alpha_p[ci] + col_q0[ci][2 * b]) * col_q1[ci][2 * b];
                    ainf += (col_q0[ci][2 * b + 1] - col_q0[ci][2 * b])
                        * (col_q1[ci][2 * b + 1] - col_q1[ci][2 * b]);
                    b0 += col_p0[ci][2 * b] * col_q1[ci][2 * b]
                        + col_q0[ci][2 * b] * col_p1[ci][2 * b];
                    binf += (col_p0[ci][2 * b + 1] - col_p0[ci][2 * b])
                        * (col_q1[ci][2 * b + 1] - col_q1[ci][2 * b])
                        + (col_q0[ci][2 * b + 1] - col_q0[ci][2 * b])
                            * (col_p1[ci][2 * b + 1] - col_p1[ci][2 * b]);
                }
                sl_u += w * au;
                sl_0 += w * a0;
                sl_inf += w * ainf;
                si_0 += w * b0;
                si_inf += w * binf;
            }
            assert_eq!(
                Ext::<D>::logup_gkr_scaled_leaf_tile(&tail_eq, &alpha_p, &q0_refs, &q1_refs),
                (sl_u, sl_0, sl_inf)
            );
            assert_eq!(
                Ext::<D>::logup_gkr_scaled_interior_tile(&tail_eq, &p0_refs, &p1_refs, &q0_refs, &q1_refs),
                (si_0, si_inf)
            );

            // 8. dot_base_multi across 5 vectors (BEEP m=5)
            let xs: Vec<_> = (0..4 * n).map(|_| next_e().value[0]).collect();
            let ws_vecs: Vec<Vec<Ext<D>>> = (0..5)
                .map(|_| (0..4 * n).map(|_| next_e()).collect())
                .collect();
            let ws_refs: Vec<&[Ext<D>]> = ws_vecs.iter().map(Vec::as_slice).collect();
            let got = Ext::<D>::dot_base_multi(&ws_refs, &xs);
            for k in 0..5 {
                let expected = ws_vecs[k]
                    .iter()
                    .zip(&xs)
                    .fold(Ext::<D>::zero(), |acc, (&w, &x)| acc + w * x);
                assert_eq!(got[k], expected);
            }

            // 9. dot_ext_stride2 (even and odd-length b), dot_ext_quad_diff, fold_rows_linear,
            //    mult_gkr_fold_quads_strided, and b-wide sumcheck_tile_pairs
            let exp_s2 = (0..n).fold(Ext::<D>::zero(), |acc, i| acc + tail_eq[i] * p0[2 * i]);
            assert_eq!(Ext::<D>::dot_ext_stride2(&tail_eq, &p0), exp_s2);
            if n > 0 {
                let exp_s2_odd =
                    (0..n).fold(Ext::<D>::zero(), |acc, i| acc + tail_eq[i] * p0[2 * i + 1]);
                assert_eq!(Ext::<D>::dot_ext_stride2(&tail_eq, &p0[1..]), exp_s2_odd);
            }
            let exp_qd = (0..n).fold(Ext::<D>::zero(), |acc, i| {
                acc + tail_eq[i] * ((pc[4 * i + 2] - pc[4 * i]) * (pc[4 * i + 3] - pc[4 * i + 1]))
            });
            assert_eq!(Ext::<D>::dot_ext_quad_diff(&tail_eq, &pc), exp_qd);

            let mut row_dst = vec![Ext::<D>::zero(); 2 * n];
            Ext::<D>::fold_rows_linear(&mut row_dst, &p0, &q0, alpha);
            for i in 0..2 * n {
                assert_eq!(row_dst[i], p0[i] + alpha * (q0[i] - p0[i]));
            }

            let stride = 7usize;
            let col_off = 3usize;
            let a_scale = next_e();
            let mut strided = vec![[Ext::<D>::zero(); 2]; n * stride];
            Ext::<D>::mult_gkr_fold_quads_strided(&mut strided, &pc, stride, col_off, a_scale, alpha);
            for lb in 0..n {
                let a0 = pc[4 * lb];
                let b0 = pc[4 * lb + 1];
                let a1 = pc[4 * lb + 2];
                let b1 = pc[4 * lb + 3];
                assert_eq!(
                    strided[lb * stride + col_off],
                    [a_scale * (a0 + alpha * (a1 - a0)), b0 + alpha * (b1 - b0)]
                );
            }

            for count in [1usize, 7, 18] {
                let pairs: Vec<[Ext<D>; 2]> =
                    (0..2 * n * count).map(|_| [next_e(), next_e()]).collect();
                let mut exp0 = Ext::<D>::zero();
                let mut expinf = Ext::<D>::zero();
                for b in 0..n {
                    let mut sp0 = Ext::<D>::zero();
                    let mut spinf = Ext::<D>::zero();
                    let base = 2 * b * count;
                    for ci in 0..count {
                        let [v0_0, v1_0] = pairs[base + ci];
                        let [v0_1, v1_1] = pairs[base + count + ci];
                        sp0 += v0_0 * v1_0;
                        spinf += (v0_1 - v0_0) * (v1_1 - v1_0);
                    }
                    exp0 += tail_eq[b] * sp0;
                    expinf += tail_eq[b] * spinf;
                }
                let (g0, g1, ginf) = Ext::<D>::sumcheck_tile_pairs(&tail_eq, &pairs, count, false);
                assert_eq!((g0, g1, ginf), (exp0, Ext::<D>::zero(), expinf));
            }
        }
    }

    check_ext::<3>();
    check_ext::<4>();
    check_ext::<5>();
    check_ext::<6>();
}
