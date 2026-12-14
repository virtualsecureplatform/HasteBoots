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

/// 4-way unrolled lazy 160-bit base-extension inner product `sum_i ws[i] * xs[i]` with ZERO
/// intermediate Goldilocks reductions (valid for `len < 2^30`).
#[inline]
fn goldilocks_dot_base_160<const D: usize>(
    ws: &[[Goldilocks; D]],
    xs: &[Goldilocks],
) -> Option<[Goldilocks; D]> {
    use crate::modulus::reduce160;
    let n = ws.len().min(xs.len());
    if n >= (1usize << 30) {
        return None;
    }
    let mut lo0 = [0u128; D];
    let mut hi0 = [0u64; D];
    let mut lo1 = [0u128; D];
    let mut hi1 = [0u64; D];
    let n4 = n & !3;
    let mut i = 0usize;
    while i < n4 {
        let x0 = xs[i].0 as u128;
        let x1 = xs[i + 1].0 as u128;
        let x2 = xs[i + 2].0 as u128;
        let x3 = xs[i + 3].0 as u128;
        let w0 = &ws[i];
        let w1 = &ws[i + 1];
        let w2 = &ws[i + 2];
        let w3 = &ws[i + 3];
        for d in 0..D {
            let (l, h) = add160(lo0[d], hi0[d], (w0[d].0 as u128) * x0);
            let (l, h) = add160(l, h, (w2[d].0 as u128) * x2);
            lo0[d] = l;
            hi0[d] = h;
            let (l, h) = add160(lo1[d], hi1[d], (w1[d].0 as u128) * x1);
            let (l, h) = add160(l, h, (w3[d].0 as u128) * x3);
            lo1[d] = l;
            hi1[d] = h;
        }
        i += 4;
    }
    for j in n4..n {
        let xv = xs[j].0 as u128;
        let w = &ws[j];
        for d in 0..D {
            let (l, h) = add160(lo0[d], hi0[d], (w[d].0 as u128) * xv);
            lo0[d] = l;
            hi0[d] = h;
        }
    }
    Some(core::array::from_fn(|d| {
        let (l, c) = lo0[d].overflowing_add(lo1[d]);
        let h = hi0[d] + hi1[d] + u64::from(c);
        Goldilocks::new(reduce160(l, h))
    }))
}

/// Cache-tiled lazy 160-bit multi-vector inner product `[sum_i ws_list[k][i] * xs[i]]_k`,
/// streaming `xs` once in L1 tiles with ONE `reduce160` per output coordinate.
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

/// Stack-tiled lazy 160-bit base-row combination `out[j] += sum_r coeffs[r] * rows[r][j]`
/// with ZERO heap allocations and ONE `reduce160` per output coordinate.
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
    const TILE: usize = 128;
    let mut offset = 0usize;
    while offset < out.len() {
        let len = (out.len() - offset).min(TILE);
        let mut acc_lo = [[0u128; D]; TILE];
        let mut acc_hi = [[0u64; D]; TILE];
        for (c, &row) in coeffs.iter().zip(rows.iter()) {
            let cv: [u128; D] = core::array::from_fn(|d| c[d].0 as u128);
            let src = &row[offset..offset + len];
            for j in 0..len {
                let xv = src[j].0 as u128;
                for d in 0..D {
                    let (l, h) = add160(acc_lo[j][d], acc_hi[j][d], cv[d] * xv);
                    acc_lo[j][d] = l;
                    acc_hi[j][d] = h;
                }
            }
        }
        for j in 0..len {
            for d in 0..D {
                out[offset + j][d] += Goldilocks::new(reduce160(acc_lo[j][d], acc_hi[j][d]));
            }
        }
        offset += len;
    }
    true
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
}
/// Degree-4 polynomial-basis extension defined by X^4-7.
/// Field size alone is not a composed proof security certificate.
pub type GoldilocksExtension4 = BinomialExtensionField<Goldilocks, 4>;
impl crate::BinomialExtensionParameters<5> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(3)
    }
    fn binomial_dth_root() -> Self {
        Self::new(1041288259238279555)
    }
}
/// Degree-5 polynomial-basis extension defined by X^5-3.
/// Field size alone is not a composed proof security certificate.
pub type GoldilocksExtension5 = BinomialExtensionField<Goldilocks, 5>;

impl crate::BinomialExtensionParameters<3> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(7)
    }
    fn binomial_dth_root() -> Self {
        Self::new(18446744065119617025)
    }
}
/// Degree-3 polynomial-basis extension defined by X^3-7.
/// No primitive-generator capability or composed security level is asserted.
pub type GoldilocksExtension3 = BinomialExtensionField<Goldilocks, 3>;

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
}
/// Degree-6 polynomial-basis extension defined by X^6-7 (`|E| = p^6 ≈ 2^384`),
/// enabling full 128-bit adaptive post-quantum QROM security under `refs/2025-2166.pdf`.
pub type GoldilocksExtension6 = BinomialExtensionField<Goldilocks, 6>;
