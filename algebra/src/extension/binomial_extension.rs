use core::fmt;
use std::{
    array,
    fmt::Display,
    ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

use bytemuck::TransparentWrapper;
use itertools::Itertools;
use num_traits::{Inv, One, Pow, Zero};
use rand::{CryptoRng, Rng};
use rand_distr::{Distribution, StandardUniform};
use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{SeqAccess, Visitor},
    ser::SerializeSeq,
};

use crate::{
    AbstractExtensionField, ExtensionField, Field, HasFrobenius,
    HasTwoAdicBionmialExtension, PackedField, TwoAdicField, field_to_array, powers,
};

use super::{BinomialExtensionParameters, Packable};

/// Binomial extension field
#[derive(Copy, Clone, Eq, PartialEq, PartialOrd, Ord, Hash, Debug, TransparentWrapper)]
#[repr(transparent)]
pub struct BinomialExtensionField<F, const D: usize> {
    pub(crate) value: [F; D],
}

#[inline]
fn copy_extension<F: Copy, const D: usize>(bs: &[F]) -> BinomialExtensionField<F, D> {
    match bs.try_into() {
        Ok(value) => BinomialExtensionField { value },
        Err(_) => panic!("slice has wrong length"),
    }
}

// Draw in basis order, sharing one stateful source across all coordinates.
#[inline]
fn draw_extension<F: Copy, const D: usize, S: FnMut() -> F>(
    zero: F,
    draw: &mut S,
) -> BinomialExtensionField<F, D> {
    let mut value = [zero; D];
    let mut i = 0;
    while i < D {
        value[i] = draw();
        i += 1;
    }
    BinomialExtensionField { value }
}

impl<F: Field, const D: usize> Default for BinomialExtensionField<F, D> {
    #[inline]
    fn default() -> Self {
        Self {
            value: array::from_fn(|_| F::zero()),
        }
    }
}

impl<F: Field, const D: usize> From<F> for BinomialExtensionField<F, D> {
    #[inline]
    fn from(x: F) -> Self {
        Self {
            value: field_to_array(x),
        }
    }
}

impl<F: BinomialExtensionParameters<D>, const D: usize> Packable for BinomialExtensionField<F, D> {}

impl<F: BinomialExtensionParameters<D> + PackedField<Scalar = F> + Packable, const D: usize>
    ExtensionField<F> for BinomialExtensionField<F, D>
{
    type ExtensionPacking = BinomialExtensionField<F, D>;
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> HasFrobenius<F>
    for BinomialExtensionField<F, D>
{
    /// FrobeniusField automorphisms: x -> x^n, where n is the order of BaseField.
    fn frobenius(&self) -> Self {
        self.repeated_frobenius(1)
    }

    /// Repeated Frobenius automorphisms: x -> x^(n^count).
    ///
    /// Follows precomputation suggestion in Section 11.3.3 of the
    /// Handbook of Elliptic and Hyperelliptic Curve Cryptography.
    fn repeated_frobenius(&self, count: usize) -> Self {
        if count == 0 {
            return *self;
        } else if count >= D {
            // x |-> x^(n^D) is the identity, so x^(n^count) ==
            // x^(n^(count % D))
            return self.repeated_frobenius(count % D);
        }
        let arr: &[F] = self.as_base_slice();

        // z0 = DTH_ROOT^count = W^(k * count) where k = floor((n-1)/D)
        let mut z0 = F::binomial_dth_root();
        for _ in 1..count {
            z0 *= F::binomial_dth_root();
        }

        let mut res = [F::zero(); D];
        for (i, z) in powers(&z0).take(D).enumerate() {
            res[i] = arr[i] * z;
        }

        Self::from_base_slice(&res)
    }

    /// Algorithm 11.3.4 in Handbook of Elliptic and Hyperelliptic Curve Cryptography.
    fn frobenius_inv(&self) -> Self {
        // Writing 'a' for self, we need to compute a^(r-1):
        // r = n^D-1/n-1 = n^(D-1)+n^(D-2)+...+n
        let mut f = Self::one();
        for _ in 1..D {
            f = (f * *self).frobenius();
        }

        // g = a^r is in the base field, so only compute that
        // coefficient rather than the full product.
        let a = self.value;
        let b = f.value;
        let mut g = F::zero();
        for i in 1..D {
            g += a[i] * b[D - i];
        }
        g *= F::binomial_w();
        g += a[0] * b[0];
        debug_assert_eq!(Self::from(g), *self * f);

        f * g.inv()
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> AbstractExtensionField<F>
    for BinomialExtensionField<F, D>
{
    const D: usize = D;

    #[inline]
    fn from_base(b: F) -> Self {
        Self {
            value: field_to_array(b),
        }
    }

    #[inline]
    fn from_base_slice(bs: &[F]) -> Self {
        copy_extension(bs)
    }

    #[inline]
    fn from_base_fn<Fn: FnMut(usize) -> F>(f: Fn) -> Self {
        Self {
            value: array::from_fn(f),
        }
    }

    #[inline]
    fn as_base_slice(&self) -> &[F] {
        &self.value
    }

    #[inline]
    fn with_base_component(mut self, d: usize, value: F) -> Self {
        self.value[d] = value;
        self
    }

    #[inline]
    fn dot_base(ws: &[Self], xs: &[F]) -> Self {
        let ws_raw = Self::peel_slice(ws);
        if let Some(value) = F::specialized_dot_base(ws_raw, xs) {
            return Self { value };
        }
        let mut acc = Self::zero();
        for (&w, &x) in ws.iter().zip(xs.iter()) {
            acc += w * x;
        }
        acc
    }

    #[inline]
    fn dot_base_multi(ws_list: &[&[Self]], xs: &[F]) -> Vec<Self> {
        let raw_list: Vec<_> = ws_list.iter().map(|ws| Self::peel_slice(ws)).collect();
        if let Some(vals) = F::specialized_dot_base_multi(&raw_list, xs) {
            return vals.into_iter().map(|value| Self { value }).collect();
        }
        let m = ws_list.len();
        let mut accs = vec![Self::zero(); m];
        let tile = 256usize.min(xs.len()).max(1);
        let mut j0 = 0usize;
        while j0 < xs.len() {
            let j1 = (j0 + tile).min(xs.len());
            let x_tile = &xs[j0..j1];
            for (k, ws) in ws_list.iter().enumerate() {
                let mut acc = accs[k];
                for (&w, &x) in ws[j0..j1].iter().zip(x_tile.iter()) {
                    acc += w * x;
                }
                accs[k] = acc;
            }
            j0 = j1;
        }
        accs
    }

    #[inline]
    fn combine_base_rows(out: &mut [Self], coeffs: &[Self], rows: &[&[F]]) {
        let out_raw = Self::peel_slice_mut(out);
        let coeffs_raw = Self::peel_slice(coeffs);
        if F::specialized_combine_base_rows(out_raw, coeffs_raw, rows) {
            return;
        }
        for (&c, &row) in coeffs.iter().zip(rows.iter()) {
            for (dst, &x) in out.iter_mut().zip(row.iter()) {
                *dst += c * x;
            }
        }
    }

    #[inline]
    fn dot_ext(a: &[Self], b: &[Self]) -> Self {
        if let Some(value) = F::specialized_dot_ext(Self::peel_slice(a), Self::peel_slice(b)) {
            return Self { value };
        }
        let mut acc = Self::zero();
        for (&x, &y) in a.iter().zip(b.iter()) {
            acc += x * y;
        }
        acc
    }

    #[inline]
    fn dot_ext_stride2(a: &[Self], b: &[Self]) -> Self {
        if let Some(value) = F::specialized_dot_ext_stride2(Self::peel_slice(a), Self::peel_slice(b))
        {
            return Self { value };
        }
        let n = a.len().min(b.len().div_ceil(2));
        let mut acc = Self::zero();
        for i in 0..n {
            acc += a[i] * b[2 * i];
        }
        acc
    }

    #[inline]
    fn dot_ext_quad_diff(w: &[Self], cv: &[Self]) -> Self {
        if let Some(value) =
            F::specialized_dot_ext_quad_diff(Self::peel_slice(w), Self::peel_slice(cv))
        {
            return Self { value };
        }
        let n = w.len().min(cv.len() / 4);
        let mut acc = Self::zero();
        for i in 0..n {
            let dv0 = cv[4 * i + 2] - cv[4 * i];
            let dv1 = cv[4 * i + 3] - cv[4 * i + 1];
            acc += w[i] * (dv0 * dv1);
        }
        acc
    }

    #[inline]
    fn sum_prod_and_diff_pairs(
        row0: &[[Self; 2]],
        row1: &[[Self; 2]],
        need_g1: bool,
    ) -> (Self, Self, Self) {
        if let Some((p0, p1, pinf)) = F::specialized_sum_prod_and_diff_pairs(
            Self::peel_slice(row0.as_flattened()),
            Self::peel_slice(row1.as_flattened()),
            need_g1,
        ) {
            return (
                Self { value: p0 },
                Self { value: p1 },
                Self { value: pinf },
            );
        }
        let n = row0.len().min(row1.len());
        let mut p0 = Self::zero();
        let mut p1 = Self::zero();
        let mut pinf = Self::zero();
        for i in 0..n {
            let [v0_0, v1_0] = row0[i];
            let [v0_1, v1_1] = row1[i];
            p0 += v0_0 * v1_0;
            pinf += (v0_1 - v0_0) * (v1_1 - v1_0);
            if need_g1 {
                p1 += v0_1 * v1_1;
            }
        }
        (p0, p1, pinf)
    }

    #[inline]
    fn sumcheck_tile_pairs(
        weights: &[Self],
        pairs: &[[Self; 2]],
        count: usize,
        need_g1: bool,
    ) -> (Self, Self, Self) {
        if count == 0 {
            return (Self::zero(), Self::zero(), Self::zero());
        }
        if let Some((s0, s1, sinf)) = F::specialized_sumcheck_tile_pairs(
            Self::peel_slice(weights),
            Self::peel_slice(pairs.as_flattened()),
            count,
            need_g1,
        ) {
            return (
                Self { value: s0 },
                Self { value: s1 },
                Self { value: sinf },
            );
        }
        let num_b = weights.len().min(pairs.len() / (2 * count));
        let mut s0 = Self::zero();
        let mut s1 = Self::zero();
        let mut sinf = Self::zero();
        for (b, &w) in weights[..num_b].iter().enumerate() {
            let base = 2 * b * count;
            let row0 = &pairs[base..base + count];
            let row1 = &pairs[base + count..base + 2 * count];
            let (p0, p1, pinf) = Self::sum_prod_and_diff_pairs(row0, row1, need_g1);
            s0 += w * p0;
            sinf += w * pinf;
            if need_g1 {
                s1 += w * p1;
            }
        }
        (s0, s1, sinf)
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> Field
    for BinomialExtensionField<F, D>
{
    type Value = F::Value;
    type Order = u128;

    #[inline]
    fn neg_one() -> Self {
        Self {
            value: field_to_array::<F, D>(F::neg_one()),
        }
    }

    #[inline]
    fn new(value: Self::Value) -> Self {
        Self {
            value: field_to_array(F::new(value)),
        }
    }

    const MODULUS_VALUE: Self::Value = F::MODULUS_VALUE;

    fn random<R: CryptoRng + Rng>(rng: &mut R) -> Self {
        draw_extension(F::zero(), &mut || F::random(rng))
    }

    /// This part is inaccurate.
    #[inline]
    fn value(self) -> Self::Value {
        self.value[0].value()
    }

    #[inline]
    fn canonicalized(self) -> Self {
        Self {
            value: self.value.map(Field::canonicalized),
        }
    }

    #[inline]
    fn is_canonical(self) -> bool {
        self.value.iter().all(|v| v.is_canonical())
    }

    #[inline]
    fn sumcheck_quad_pairs(a: &[Self], b: &[Self]) -> (Self, Self) {
        if let Some((s0, s2)) =
            F::specialized_sumcheck_quad_pairs(Self::peel_slice(a), Self::peel_slice(b))
        {
            return (Self { value: s0 }, Self { value: s2 });
        }
        let pairs = a.len().min(b.len()) / 2;
        let mut s0 = Self::zero();
        let mut s2 = Self::zero();
        for i in 0..pairs {
            let a0 = a[2 * i];
            let da = a[2 * i + 1] - a0;
            let b0 = b[2 * i];
            let db = b[2 * i + 1] - b0;
            s0 += a0 * b0;
            s2 += da * db;
        }
        (s0, s2)
    }

    #[inline]
    fn logup_gkr_leaf_round0_chunk(tail_eq: &[Self], qn: &[Self]) -> (Self, Self, Self) {
        if let Some((sp0, sq0, sqinf)) = F::specialized_logup_gkr_leaf_round0_chunk(
            Self::peel_slice(tail_eq),
            Self::peel_slice(qn),
        ) {
            return (
                Self { value: sp0 },
                Self { value: sq0 },
                Self { value: sqinf },
            );
        }
        let n = tail_eq.len().min(qn.len() / 4);
        let mut sp0 = Self::zero();
        let mut sq0 = Self::zero();
        let mut sqinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let base = 4 * b;
            let q0_0 = qn[base];
            let q1_0 = qn[base + 1];
            let dq0 = qn[base + 2] - q0_0;
            let dq1 = qn[base + 3] - q1_0;
            sp0 += w * (q1_0 + q0_0);
            sq0 += w * (q0_0 * q1_0);
            sqinf += w * (dq0 * dq1);
        }
        (sp0, sq0, sqinf)
    }

    #[inline]
    fn logup_gkr_internal_round0_chunk(
        tail_eq: &[Self],
        pc: &[Self],
        qc: &[Self],
        batch_alpha: Self,
    ) -> (Self, Self) {
        if let Some((s0, sinf)) = F::specialized_logup_gkr_internal_round0_chunk(
            Self::peel_slice(tail_eq),
            Self::peel_slice(pc),
            Self::peel_slice(qc),
            &batch_alpha.value,
        ) {
            return (Self { value: s0 }, Self { value: sinf });
        }
        let n = tail_eq.len().min(pc.len() / 4).min(qc.len() / 4);
        let mut s0 = Self::zero();
        let mut sinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let base = 4 * b;
            let p0_0 = pc[base];
            let p1_0 = pc[base + 1];
            let dp0 = pc[base + 2] - p0_0;
            let dp1 = pc[base + 3] - p1_0;
            let q0_0 = qc[base];
            let q1_0 = qc[base + 1];
            let dq0 = qc[base + 2] - q0_0;
            let dq1 = qc[base + 3] - q1_0;
            let t0 = p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0);
            let tinf = dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1);
            s0 += w * t0;
            sinf += w * tinf;
        }
        (s0, sinf)
    }

    #[inline]
    fn logup_gkr_leaf_projective_chunk(
        tail_eq: &[Self],
        q0: &[Self],
        q1: &[Self],
    ) -> (Self, Self, Self) {
        if let Some((sp0, sq0, sqinf)) = F::specialized_logup_gkr_leaf_projective_chunk(
            Self::peel_slice(tail_eq),
            Self::peel_slice(q0),
            Self::peel_slice(q1),
        ) {
            return (
                Self { value: sp0 },
                Self { value: sq0 },
                Self { value: sqinf },
            );
        }
        let n = tail_eq.len().min(q0.len() / 2).min(q1.len() / 2);
        let mut sp0 = Self::zero();
        let mut sq0 = Self::zero();
        let mut sqinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let q0_0 = q0[2 * b];
            let dq0 = q0[2 * b + 1];
            let q1_0 = q1[2 * b];
            let dq1 = q1[2 * b + 1];
            sp0 += w * (q1_0 + q0_0);
            sq0 += w * (q0_0 * q1_0);
            sqinf += w * (dq0 * dq1);
        }
        (sp0, sq0, sqinf)
    }

    #[inline]
    fn logup_gkr_projective_chunk(
        tail_eq: &[Self],
        p0: &[Self],
        p1: &[Self],
        q0: &[Self],
        q1: &[Self],
        batch_alpha: Self,
    ) -> (Self, Self) {
        if let Some((s0, sinf)) = F::specialized_logup_gkr_projective_chunk(
            Self::peel_slice(tail_eq),
            Self::peel_slice(p0),
            Self::peel_slice(p1),
            Self::peel_slice(q0),
            Self::peel_slice(q1),
            &batch_alpha.value,
        ) {
            return (Self { value: s0 }, Self { value: sinf });
        }
        let n = tail_eq
            .len()
            .min(p0.len() / 2)
            .min(p1.len() / 2)
            .min(q0.len() / 2)
            .min(q1.len() / 2);
        let mut s0 = Self::zero();
        let mut sinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let p0_0 = p0[2 * b];
            let dp0 = p0[2 * b + 1];
            let p1_0 = p1[2 * b];
            let dp1 = p1[2 * b + 1];
            let q0_0 = q0[2 * b];
            let dq0 = q0[2 * b + 1];
            let q1_0 = q1[2 * b];
            let dq1 = q1[2 * b + 1];
            let t0 = p0_0 * q1_0 + q0_0 * (p1_0 + batch_alpha * q1_0);
            let tinf = dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1);
            s0 += w * t0;
            sinf += w * tinf;
        }
        (s0, sinf)
    }

    #[inline]
    fn fold_pairs_linear(dst: &mut [Self], src: &[Self], alpha: Self) {
        if F::specialized_fold_pairs_linear(
            Self::peel_slice_mut(dst),
            Self::peel_slice(src),
            &alpha.value,
        ) {
            return;
        }
        let n = dst.len().min(src.len() / 2);
        for i in 0..n {
            let a = src[2 * i];
            dst[i] = a + alpha * (src[2 * i + 1] - a);
        }
    }

    #[inline]
    fn fold_pairs_linear_inplace(buf: &mut [Self], len: usize, alpha: Self) {
        if F::specialized_fold_pairs_linear_inplace(Self::peel_slice_mut(buf), len, &alpha.value) {
            return;
        }
        let n = len.min(buf.len() / 2);
        for i in 0..n {
            let a = buf[2 * i];
            buf[i] = a + alpha * (buf[2 * i + 1] - a);
        }
    }

    #[inline]
    fn fold_rows_linear(dst: &mut [Self], row0: &[Self], row1: &[Self], alpha: Self) {
        if F::specialized_fold_rows_linear(
            Self::peel_slice_mut(dst),
            Self::peel_slice(row0),
            Self::peel_slice(row1),
            &alpha.value,
        ) {
            return;
        }
        let n = dst.len().min(row0.len()).min(row1.len());
        for i in 0..n {
            let a = row0[i];
            dst[i] = a + alpha * (row1[i] - a);
        }
    }

    #[inline]
    fn mult_gkr_fold_quads_strided(
        dst: &mut [[Self; 2]],
        src: &[Self],
        stride: usize,
        col_off: usize,
        a_scale: Self,
        rho: Self,
    ) {
        if stride == 0 || col_off >= stride {
            return;
        }
        if F::specialized_mult_gkr_fold_quads_strided(
            Self::peel_slice_mut(dst.as_flattened_mut()),
            Self::peel_slice(src),
            stride,
            col_off,
            &a_scale.value,
            &rho.value,
        ) {
            return;
        }
        let n = (src.len() / 4).min((dst.len() - col_off).div_ceil(stride));
        for lb in 0..n {
            let base = 4 * lb;
            let a0 = src[base];
            let b0 = src[base + 1];
            let a1 = src[base + 2];
            let b1 = src[base + 3];
            dst[lb * stride + col_off] = [
                a_scale * (a0 + rho * (a1 - a0)),
                b0 + rho * (b1 - b0),
            ];
        }
    }

    #[inline]
    fn logup_gkr_internal_round0_with_parent_chunk(
        tail_eq: &[Self],
        pp_v: &[Self],
        pq_v: &[Self],
        pc: &[Self],
        qc: &[Self],
        batch_alpha: Self,
    ) -> (Self, Self, Self) {
        if let Some((sp0, sq0, sinf)) = F::specialized_logup_gkr_internal_round0_with_parent_chunk(
            Self::peel_slice(tail_eq),
            Self::peel_slice(pp_v),
            Self::peel_slice(pq_v),
            Self::peel_slice(pc),
            Self::peel_slice(qc),
            &batch_alpha.value,
        ) {
            return (
                Self { value: sp0 },
                Self { value: sq0 },
                Self { value: sinf },
            );
        }
        let n = tail_eq
            .len()
            .min(pp_v.len() / 2)
            .min(pq_v.len() / 2)
            .min(pc.len() / 4)
            .min(qc.len() / 4);
        let mut sp0 = Self::zero();
        let mut sq0 = Self::zero();
        let mut sinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let base = 4 * b;
            sp0 += w * pp_v[2 * b];
            sq0 += w * pq_v[2 * b];
            let dp0 = pc[base + 2] - pc[base];
            let dp1 = pc[base + 3] - pc[base + 1];
            let dq0 = qc[base + 2] - qc[base];
            let dq1 = qc[base + 3] - qc[base + 1];
            sinf += w * (dp0 * dq1 + dq0 * (dp1 + batch_alpha * dq1));
        }
        (sp0, sq0, sinf)
    }

    #[inline]
    fn logup_gkr_scaled_leaf_tile(
        tail_eq: &[Self],
        alpha_p: &[Self],
        u0_vecs: &[&[Self]],
        q1_vecs: &[&[Self]],
    ) -> (Self, Self, Self) {
        let u0_raw: Vec<&[[F; D]]> = u0_vecs.iter().map(|s| Self::peel_slice(s)).collect();
        let q1_raw: Vec<&[[F; D]]> = q1_vecs.iter().map(|s| Self::peel_slice(s)).collect();
        if let Some((s0_u, s0, sinf)) = F::specialized_logup_gkr_scaled_leaf_tile(
            Self::peel_slice(tail_eq),
            Self::peel_slice(alpha_p),
            &u0_raw,
            &q1_raw,
        ) {
            return (
                Self { value: s0_u },
                Self { value: s0 },
                Self { value: sinf },
            );
        }
        let count = alpha_p.len().min(u0_vecs.len()).min(q1_vecs.len());
        let mut n = tail_eq.len();
        for ci in 0..count {
            n = n.min(u0_vecs[ci].len() / 2).min(q1_vecs[ci].len() / 2);
        }
        let mut s0_u = Self::zero();
        let mut s0 = Self::zero();
        let mut sinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let mut acc_u0 = Self::zero();
            let mut acc0 = Self::zero();
            let mut accinf = Self::zero();
            for ci in 0..count {
                let ap = alpha_p[ci];
                let u0_0 = u0_vecs[ci][2 * b];
                let u0_1 = u0_vecs[ci][2 * b + 1];
                let q1_0 = q1_vecs[ci][2 * b];
                let q1_1 = q1_vecs[ci][2 * b + 1];
                acc_u0 += u0_0;
                acc0 += (ap + u0_0) * q1_0;
                accinf += (u0_1 - u0_0) * (q1_1 - q1_0);
            }
            s0_u += w * acc_u0;
            s0 += w * acc0;
            sinf += w * accinf;
        }
        (s0_u, s0, sinf)
    }

    #[inline]
    fn logup_gkr_scaled_interior_tile(
        tail_eq: &[Self],
        p0_vecs: &[&[Self]],
        p1_vecs: &[&[Self]],
        q0_vecs: &[&[Self]],
        q1_vecs: &[&[Self]],
    ) -> (Self, Self) {
        let p0_raw: Vec<&[[F; D]]> = p0_vecs.iter().map(|s| Self::peel_slice(s)).collect();
        let p1_raw: Vec<&[[F; D]]> = p1_vecs.iter().map(|s| Self::peel_slice(s)).collect();
        let q0_raw: Vec<&[[F; D]]> = q0_vecs.iter().map(|s| Self::peel_slice(s)).collect();
        let q1_raw: Vec<&[[F; D]]> = q1_vecs.iter().map(|s| Self::peel_slice(s)).collect();
        if let Some((s0, sinf)) = F::specialized_logup_gkr_scaled_interior_tile(
            Self::peel_slice(tail_eq),
            &p0_raw,
            &p1_raw,
            &q0_raw,
            &q1_raw,
        ) {
            return (Self { value: s0 }, Self { value: sinf });
        }
        let count = p0_vecs
            .len()
            .min(p1_vecs.len())
            .min(q0_vecs.len())
            .min(q1_vecs.len());
        let mut n = tail_eq.len();
        for ci in 0..count {
            n = n
                .min(p0_vecs[ci].len() / 2)
                .min(p1_vecs[ci].len() / 2)
                .min(q0_vecs[ci].len() / 2)
                .min(q1_vecs[ci].len() / 2);
        }
        let mut s0 = Self::zero();
        let mut sinf = Self::zero();
        for b in 0..n {
            let w = tail_eq[b];
            let mut acc0 = Self::zero();
            let mut accinf = Self::zero();
            for ci in 0..count {
                let p0_0 = p0_vecs[ci][2 * b];
                let p0_1 = p0_vecs[ci][2 * b + 1];
                let p1_0 = p1_vecs[ci][2 * b];
                let p1_1 = p1_vecs[ci][2 * b + 1];
                let q0_0 = q0_vecs[ci][2 * b];
                let q0_1 = q0_vecs[ci][2 * b + 1];
                let q1_0 = q1_vecs[ci][2 * b];
                let q1_1 = q1_vecs[ci][2 * b + 1];
                acc0 += p0_0 * q1_0 + q0_0 * p1_0;
                accinf += (p0_1 - p0_0) * (q1_1 - q1_0) + (q0_1 - q0_0) * (p1_1 - p1_0);
            }
            s0 += w * acc0;
            sinf += w * accinf;
        }
        (s0, sinf)
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> Display
    for BinomialExtensionField<F, D>
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if *self == Self::zero() {
            write!(f, "0")
        } else {
            let str = self
                .value
                .iter()
                .enumerate()
                .filter(|(_, x)| !x.is_zero())
                .map(|(i, x)| match (i, x.is_one()) {
                    (0, _) => format!("{x}"),
                    (1, true) => "X".to_string(),
                    (1, false) => format!("{x} X"),
                    (_, true) => format!("X^{i}"),
                    (_, false) => format!("{x} X^{i}"),
                })
                .join(" + ");
            write!(f, "{}", str)
        }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Neg
    for BinomialExtensionField<F, D>
{
    type Output = Self;
    #[inline]
    fn neg(self) -> Self::Output {
        Self {
            value: self.value.map(F::neg),
        }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Add
    for BinomialExtensionField<F, D>
{
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        let mut res = self.value;
        let mut i = 0;
        while i < D {
            res[i] += rhs.value[i];
            i += 1;
        }
        Self { value: res }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Add<F>
    for BinomialExtensionField<F, D>
{
    type Output = Self;
    #[inline]
    fn add(self, rhs: F) -> Self::Output {
        let mut res = self.value;
        res[0] += rhs;
        Self { value: res }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> AddAssign
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Add<&Self>
    for BinomialExtensionField<F, D>
{
    type Output = Self;
    #[inline]
    fn add(self, rhs: &Self) -> Self::Output {
        self + *rhs
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> AddAssign<&Self>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn add_assign(&mut self, rhs: &Self) {
        *self += *rhs
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> AddAssign<F>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn add_assign(&mut self, rhs: F) {
        *self = *self + rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Sub
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        let mut res = self.value;
        let mut i = 0;
        while i < D {
            res[i] -= rhs.value[i];
            i += 1;
        }
        Self { value: res }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Sub<F>
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn sub(self, rhs: F) -> Self {
        let mut res = self.value;
        res[0] -= rhs;
        Self { value: res }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Sub<&Self>
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn sub(self, rhs: &Self) -> Self::Output {
        self - *rhs
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> SubAssign<&Self>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn sub_assign(&mut self, rhs: &Self) {
        *self -= *rhs
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> SubAssign
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> SubAssign<F>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn sub_assign(&mut self, rhs: F) {
        *self = *self - rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Mul
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self::Output {
        let a = self.value;
        let b = rhs.value;
        if let Some(value) = F::specialized_mul(&a, &b) {
            return Self { value };
        }
        let w = F::binomial_w();
        let w_af = w;

        match D {
            2 => {
                let mut res = Self::default();
                res.value[0] = a[0] * b[0] + a[1] * w_af * b[1];
                res.value[1] = a[0] * b[1] + a[1] * b[0];
                res
            }
            3 => {
                let mut res = Self::default();
                res.value[..3].copy_from_slice(&cubic_mul(&a, &b, w));
                res
            }
            4 => {
                let mut res = Self::default();
                res.value[..4].copy_from_slice(&quartic_mul(&a, &b, w));
                res
            }
            6 => {
                let mut res = Self::default();
                res.value[..6].copy_from_slice(&sextic_mul(&a, &b, w));
                res
            }
            _ => {
                let mut res = Self::default();
                #[allow(clippy::needless_range_loop)]
                for i in 0..D {
                    for j in 0..D {
                        if i + j >= D {
                            res.value[i + j - D] += a[i] * w_af * b[j];
                        } else {
                            res.value[i + j] += a[i] * b[j];
                        }
                    }
                }
                res
            }
        }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Mul<F>
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn mul(self, rhs: F) -> Self::Output {
        Self {
            value: self.value.map(|x| x * rhs),
        }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Mul<&Self>
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn mul(self, rhs: &Self) -> Self::Output {
        self * (*rhs)
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> MulAssign<&Self>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn mul_assign(&mut self, rhs: &Self) {
        *self *= *rhs
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> MulAssign
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> MulAssign<F>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn mul_assign(&mut self, rhs: F) {
        *self = *self * rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> Div
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, rhs: Self) -> Self::Output {
        self * (rhs.inv())
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> Div<&Self>
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn div(self, rhs: &Self) -> Self::Output {
        self / (*rhs)
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> DivAssign
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn div_assign(&mut self, rhs: Self) {
        *self = *self / rhs
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> DivAssign<&Self>
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn div_assign(&mut self, rhs: &Self) {
        *self /= *rhs;
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> Inv
    for BinomialExtensionField<F, D>
{
    type Output = Self;
    #[inline]
    fn inv(self) -> Self::Output {
        self.try_inverse().expect("Tried to invert zero")
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize>
    BinomialExtensionField<F, D>
{
    #[inline]
    fn try_inverse(&self) -> Option<Self> {
        match D {
            2 => Some(Self {
                value: qudratic_inv(&self.value, F::binomial_w())
                    .to_vec()
                    .try_into()
                    .unwrap(),
            }),
            3 => Some(Self {
                value: cubic_inv(&self.value, F::binomial_w())
                    .to_vec()
                    .try_into()
                    .unwrap(),
            }),
            4 => {
                let mut res = Self::default();
                res.value[..4].copy_from_slice(&quartic_inv(&self.value, F::binomial_w()));
                Some(res)
            }
            _ => Some(self.frobenius_inv()),
        }
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> Zero
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn is_zero(&self) -> bool {
        *self == Self::zero()
    }

    #[inline]
    fn set_zero(&mut self) {
        *self = Self::zero();
    }

    #[inline]
    fn zero() -> Self {
        Self {
            value: field_to_array(F::zero()),
        }
    }
}

impl<F: Field + BinomialExtensionParameters<D>, const D: usize> Pow<u128>
    for BinomialExtensionField<F, D>
{
    type Output = Self;

    #[inline]
    fn pow(self, mut exponent: u128) -> Self::Output {
        let mut base = self;
        let mut out = Self {
            value: field_to_array(F::one()),
        };
        while exponent > 0 {
            if exponent & 1 != 0 {
                out *= base;
            }
            exponent >>= 1;
            if exponent > 0 {
                base *= base;
            }
        }
        out
    }
}
impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize> One
    for BinomialExtensionField<F, D>
{
    #[inline]
    fn is_one(&self) -> bool
    where
        Self: PartialEq,
    {
        *self == Self::one()
    }

    #[inline]
    fn one() -> Self {
        Self {
            value: field_to_array(F::one()),
        }
    }

    #[inline]
    fn set_one(&mut self) {
        *self = Self::one();
    }
}

impl<F: Field + BinomialExtensionParameters<D> + Packable, const D: usize>
    BinomialExtensionField<F, D>
{
    /// square
    #[inline(always)]
    pub fn square(&self) -> Self {
        match D {
            2 => {
                let a = self.value;
                let mut res = Self::default();
                res.value[0] = a[0] * a[0] + a[1] * a[1] * F::binomial_w();
                res.value[1] = (a[0] * a[1]) + (a[0] * a[1]);

                res
            }
            3 => Self {
                value: cubic_square(&self.value, F::binomial_w())
                    .to_vec()
                    .try_into()
                    .unwrap(),
            },
            _ => <Self as Mul<Self>>::mul(*self, *self),
        }
    }

    /// Returns a uniform random element.
    pub fn random<R: Rng + CryptoRng>(rng: &mut R) -> Self {
        draw_extension(F::zero(), &mut || F::random(rng))
    }
}

impl<F: BinomialExtensionParameters<D> + Packable, const D: usize>
    Distribution<BinomialExtensionField<F, D>> for StandardUniform
where
    StandardUniform: Distribution<F>,
{
    fn sample<R: rand::Rng + ?Sized>(&self, rng: &mut R) -> BinomialExtensionField<F, D> {
        draw_extension(F::zero(), &mut || StandardUniform.sample(rng))
    }
}

impl<F: Field + HasTwoAdicBionmialExtension<D> + Packable, const D: usize> TwoAdicField
    for BinomialExtensionField<F, D>
{
    const TWO_ADICITY: usize = F::EXT_TWO_ADICITY;

    fn two_adic_generator(bits: usize) -> Self {
        Self {
            value: F::ext_two_adic_generator(bits),
        }
    }
}

impl<F: Serialize, const D: usize> Serialize for BinomialExtensionField<F, D> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut seq = serializer.serialize_seq(Some(D))?;
        for item in &self.value {
            seq.serialize_element(item)?;
        }
        seq.end()
    }
}

impl<'de, F: Deserialize<'de> + Default + Copy, const D: usize> Deserialize<'de>
    for BinomialExtensionField<F, D>
{
    fn deserialize<DE>(deserializer: DE) -> Result<Self, DE::Error>
    where
        DE: Deserializer<'de>,
    {
        struct ArrayVisitor<F, const D: usize> {
            marker: std::marker::PhantomData<F>,
        }

        impl<'de, F: Copy + Deserialize<'de> + Default, const D: usize> Visitor<'de>
            for ArrayVisitor<F, D>
        {
            type Value = BinomialExtensionField<F, D>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str(&format!("an array of length {}", D))
            }

            fn visit_seq<V>(self, mut seq: V) -> Result<Self::Value, V::Error>
            where
                V: SeqAccess<'de>,
            {
                let mut value = [F::default(); D];
                for (i, v) in value.iter_mut().enumerate().take(D) {
                    *v = seq
                        .next_element()?
                        .ok_or_else(|| serde::de::Error::invalid_length(i, &self))?;
                }
                if seq.next_element::<F>()?.is_some() {
                    return Err(serde::de::Error::invalid_length(D + 1, &self));
                }
                Ok(BinomialExtensionField { value })
            }
        }

        deserializer.deserialize_seq(ArrayVisitor {
            marker: std::marker::PhantomData,
        })
    }
}

/// Section 11.3.6b in Handbook of Elliptic and Hyperelliptic Curve Cryptography.
#[inline]
fn qudratic_inv<F: Field>(a: &[F], w: F) -> [F; 2] {
    let scalar = (a[0] * a[0] - w * a[1] * a[1]).inv();
    [a[0] * scalar, -a[1] * scalar]
}

/// Section 11.3.6b in Handbook of Elliptic and Hyperelliptic Curve Cryptography.
#[inline]
fn cubic_inv<F: Field>(a: &[F], w: F) -> [F; 3] {
    let a0_square = a[0] * a[0];
    let a1_square = a[1] * a[1];
    let a2_w = w * a[2];
    let a0_a1 = a[0] * a[1];

    // scalar = (a0^3+wa1^3+w^2a2^3-3wa0a1a2)^-1
    let scalar = (a0_square * a[0] + w * a[1] * a1_square + a2_w * a2_w * a[2]
        - (F::one() + F::one() + F::one()) * a2_w * a0_a1)
        .inv();

    // scalar*[a0^2-wa1a2, wa2^2-a0a1, a1^2-a0a2]
    [
        scalar * (a0_square - a[1] * a2_w),
        scalar * (a2_w * a[2] - a0_a1),
        scalar * (a1_square - a[0] * a[2]),
    ]
}

/// Ordinary quadratic-polynomial product, without binomial reduction.
/// Three diagonal and three cross products replace nine base multiplications.
#[inline]
fn quadratic_product<F: Field>(a: [F; 3], b: [F; 3]) -> [F; 5] {
    let diagonal = [a[0] * b[0], a[1] * b[1], a[2] * b[2]];
    [
        diagonal[0],
        (a[0] + a[1]) * (b[0] + b[1]) - diagonal[0] - diagonal[1],
        (a[0] + a[2]) * (b[0] + b[2]) - diagonal[0] - diagonal[2] + diagonal[1],
        (a[1] + a[2]) * (b[1] + b[2]) - diagonal[1] - diagonal[2],
        diagonal[2],
    ]
}

/// Split A=A0+X^3 A1 and B=B0+X^3 B1, use three quadratic products,
/// then reduce the five coefficients above degree five by X^6=w.
/// This needs 18 base products plus five multiplications by w, versus
/// 36 products plus 15 wraparound multiplications in the generic loop.
#[inline]
fn sextic_mul<F: Field>(a: &[F], b: &[F], w: F) -> [F; 6] {
    let low = quadratic_product([a[0], a[1], a[2]], [b[0], b[1], b[2]]);
    let high = quadratic_product([a[3], a[4], a[5]], [b[3], b[4], b[5]]);
    let middle = quadratic_product(
        [a[0] + a[3], a[1] + a[4], a[2] + a[5]],
        [b[0] + b[3], b[1] + b[4], b[2] + b[5]],
    );
    let cross: [F; 5] = std::array::from_fn(|i| middle[i] - low[i] - high[i]);
    [
        low[0] + w * (cross[3] + high[0]),
        low[1] + w * (cross[4] + high[1]),
        low[2] + w * high[2],
        low[3] + cross[0] + w * high[3],
        low[4] + cross[1] + w * high[4],
        cross[2],
    ]
}

/// 2-level Karatsuba multiplication for quartic binomial extension `F[X]/(X^4 - w)`
/// (9 base multiplications + 3 multiplications by `w`, versus 22 in generic schoolbook).
#[inline]
fn quartic_mul<F: Field>(a: &[F], b: &[F], w: F) -> [F; 4] {
    let l0 = a[0] * b[0];
    let l2 = a[1] * b[1];
    let l1 = (a[0] + a[1]) * (b[0] + b[1]) - l0 - l2;

    let h0 = a[2] * b[2];
    let h2 = a[3] * b[3];
    let h1 = (a[2] + a[3]) * (b[2] + b[3]) - h0 - h2;

    let s0 = a[0] + a[2];
    let s1 = a[1] + a[3];
    let t0 = b[0] + b[2];
    let t1 = b[1] + b[3];
    let m0 = s0 * t0;
    let m2 = s1 * t1;
    let m1 = (s0 + s1) * (t0 + t1) - m0 - m2;

    let c0 = m0 - l0 - h0;
    let c1 = m1 - l1 - h1;
    let c2 = m2 - l2 - h2;

    [l0 + w * (c2 + h0), l1 + w * h1, l2 + c0 + w * h2, c1]
}

/// Fast quartic inversion in `F[X]/(X^4 - w)` via the quadratic subfield `F[Y]/(Y^2 - w)` (`Y = X^2`).
#[inline]
fn quartic_inv<F: Field>(a: &[F], w: F) -> [F; 4] {
    // Write a(X) = (a0 + a2*Y) + X*(a1 + a3*Y).
    // Norm into F[Y]/(Y^2 - w): N(a) = (a0 + a2*Y)^2 - Y*(a1 + a3*Y)^2 = n0 + n1*Y.
    let a00 = a[0] * a[0];
    let a22 = a[2] * a[2];
    let a11 = a[1] * a[1];
    let a33 = a[3] * a[3];
    let a02 = a[0] * a[2];
    let a13 = a[1] * a[3];
    let n0 = a00 + w * (a22 - (a13 + a13));
    let n1 = (a02 + a02) - a11 - w * a33;
    let [i0, i1] = qudratic_inv(&[n0, n1], w);
    // a^{-1} = ((a0 + a2*Y) - X*(a1 + a3*Y)) * (i0 + i1*Y)
    [
        a[0] * i0 + w * a[2] * i1,
        -(a[1] * i0 + w * a[3] * i1),
        a[0] * i1 + a[2] * i0,
        -(a[1] * i1 + a[3] * i0),
    ]
}

/// karatsuba multiplication for cubic extension field
#[inline]
fn cubic_mul<F: Field>(a: &[F], b: &[F], w: F) -> [F; 3] {
    let a0_b0 = a[0] * b[0];
    let a1_b1 = a[1] * b[1];
    let a2_b2 = a[2] * b[2];

    let c0 = a0_b0 + ((a[1] + a[2]) * (b[1] + b[2]) - a1_b1 - a2_b2) * w;
    let c1 = (a[0] + a[1]) * (b[0] + b[1]) - a0_b0 - a1_b1 + a2_b2 * w;
    let c2 = (a[0] + a[2]) * (b[0] + b[2]) - a0_b0 - a2_b2 + a1_b1;

    [c0, c1, c2]
}

/// Section 11.3.6a in Handbook of Elliptic and Hyperelliptic Curve Cryptography.
#[inline]
fn cubic_square<F: Field>(a: &[F], w: F) -> [F; 3] {
    let w_a2 = a[2] * w;

    let c0 = a[0] * a[0] + (a[1] * w_a2) + (a[1] * w_a2);
    let c1 = w_a2 * a[2] + (a[0] * a[1]) + (a[0] * a[1]);
    let c2 = a[1] * a[1] + (a[0] * a[2]) + (a[0] * a[2]);

    [c0, c1, c2]
}

#[cfg(test)]
mod wire_shape_tests {
    use super::*;
    use serde::de::DeserializeOwned;

    fn exact_degree<F, E>()
    where
        F: Field + Serialize + DeserializeOwned,
        E: AbstractExtensionField<F> + Serialize + DeserializeOwned,
    {
        let config = bincode::config::standard();
        let canonical = bincode::serde::encode_to_vec(E::zero(), config).unwrap();
        assert_eq!(
            canonical,
            bincode::serde::encode_to_vec(vec![F::zero(); E::D], config).unwrap()
        );
        let (decoded, used): (E, usize) =
            bincode::serde::decode_from_slice(&canonical, config).unwrap();
        assert_eq!(decoded, E::zero());
        assert_eq!(used, canonical.len());
        for length in [0, E::D - 1, E::D + 1, E::D + 2] {
            let malformed = bincode::serde::encode_to_vec(vec![F::zero(); length], config).unwrap();
            assert!(
                bincode::serde::decode_from_slice::<E, _>(&malformed, config).is_err(),
                "accepted {length} coefficients for degree {}",
                E::D
            );
        }
    }

    #[test]
    fn extension_wire_requires_exact_coefficient_count() {
        exact_degree::<crate::BabyBear, crate::BabyBearExetension>();
        exact_degree::<crate::BabyBear, crate::BabyBearExtension5>();
        exact_degree::<crate::BabyBear, crate::BabyBearExtension6>();
        exact_degree::<crate::BabyBear, crate::BabyBearExtension8>();
        exact_degree::<crate::Goldilocks, crate::GoldilocksExtension>();
        exact_degree::<crate::Goldilocks, crate::GoldilocksExtension3>();
        exact_degree::<crate::Goldilocks, crate::GoldilocksExtension4>();
        exact_degree::<crate::Goldilocks, crate::GoldilocksExtension5>();
        exact_degree::<crate::Goldilocks, crate::GoldilocksExtension6>();
    }

    #[test]
    fn goldilocks_ext6_coordinates_at_word_boundaries() {
        use crate::{Goldilocks, GoldilocksExtension6, modulus::GOLDILOCKS_P as P};

        let edges = [0, 1, P - 1, P, P + 1, u64::MAX];
        let element = |start: usize| GoldilocksExtension6 {
            value: std::array::from_fn(|i| Goldilocks::new(edges[(start + i) % 6])),
        };
        for shift in 0..6 {
            let x = element(0);
            let y = element(shift);
            let plus = x + y;
            let minus = x - y;
            for i in 0..6 {
                assert_eq!(plus.value[i], x.value[i] + y.value[i]);
                assert_eq!(minus.value[i], x.value[i] - y.value[i]);
            }
            assert_eq!(plus - y, x);
            assert_eq!(minus + y, x);
            let mut product = [Goldilocks::zero(); 6];
            for i in 0..6 {
                for j in 0..6 {
                    let w = Goldilocks::new(if i + j >= 6 { 7 } else { 1 });
                    product[(i + j) % 6] += x.value[i] * y.value[j] * w;
                }
            }
            assert_eq!((x * y).value, product);
        }
    }

    #[test]
    fn goldilocks_ext6_mul_inv_and_frobenius() {
        use crate::{Goldilocks, GoldilocksExtension6, HasFrobenius};
        use rand::{RngCore, SeedableRng, rngs::StdRng};

        let mut rng = StdRng::seed_from_u64(666666);
        for _ in 0..32 {
            let a = GoldilocksExtension6 {
                value: std::array::from_fn(|_| Goldilocks::new(rng.next_u64())),
            };
            let b = GoldilocksExtension6 {
                value: std::array::from_fn(|_| Goldilocks::new(rng.next_u64())),
            };
            // Check sextic_mul against schoolbook mod X^6 - 7
            let w = Goldilocks::new(7);
            let mut sb = [Goldilocks::zero(); 6];
            for i in 0..6 {
                for j in 0..6 {
                    if i + j >= 6 {
                        sb[i + j - 6] += a.value[i] * w * b.value[j];
                    } else {
                        sb[i + j] += a.value[i] * b.value[j];
                    }
                }
            }
            assert_eq!(a * b, GoldilocksExtension6 { value: sb });
            if !a.is_zero() {
                assert_eq!(a * a.inv(), GoldilocksExtension6::one());
                assert_eq!(a.repeated_frobenius(6), a);
            }
        }
    }

    #[test]
    fn goldilocks_ext4_fast_mul_and_inv_match_schoolbook() {
        use crate::{Goldilocks, GoldilocksExtension4, modulus::GOLDILOCKS_P};
        use rand::{RngCore, SeedableRng, rngs::StdRng};

        let schoolbook = |a: GoldilocksExtension4, b: GoldilocksExtension4| -> GoldilocksExtension4 {
            let w = Goldilocks::new(7);
            let mut out = [Goldilocks::zero(); 4];
            for i in 0..4 {
                for j in 0..4 {
                    if i + j >= 4 {
                        out[i + j - 4] += a.value[i] * w * b.value[j];
                    } else {
                        out[i + j] += a.value[i] * b.value[j];
                    }
                }
            }
            GoldilocksExtension4 { value: out }
        };

        let mut rng = StdRng::seed_from_u64(424242);
        let edge_vals = [
            0u64,
            1,
            2,
            7,
            GOLDILOCKS_P - 1,
            GOLDILOCKS_P,
            u64::MAX - 1,
            u64::MAX,
        ];
        let mut samples = Vec::new();
        for &v in &edge_vals {
            samples.push(GoldilocksExtension4 {
                value: [Goldilocks::new(v); 4],
            });
        }
        for _ in 0..256 {
            samples.push(GoldilocksExtension4 {
                value: [
                    Goldilocks::new(rng.next_u64()),
                    Goldilocks::new(rng.next_u64()),
                    Goldilocks::new(rng.next_u64()),
                    Goldilocks::new(rng.next_u64()),
                ],
            });
        }

        for a in &samples {
            for b in samples.iter().take(32) {
                let fast = *a * *b;
                let ref_sb = schoolbook(*a, *b);
                let ref_kara = GoldilocksExtension4 {
                    value: quartic_mul(&a.value, &b.value, Goldilocks::new(7)),
                };
                assert_eq!(fast, ref_sb);
                assert_eq!(ref_kara, ref_sb);
            }
            if !a.is_zero() {
                let inv = a.inv();
                assert_eq!(*a * inv, GoldilocksExtension4::one());
            }
        }
    }
}
