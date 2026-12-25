//! This place defines some concrete implement of field of the algebra.

use std::fmt::{Debug, Display};
use std::hash::Hash;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use num_traits::{Inv, One, Pow, Zero};
use rand::{CryptoRng, Rng};
use rand_distr::Distribution;

use crate::{Basis, FieldUniformSampler, UnsignedInteger};

mod ntt_fields;
mod prime_fields;

pub use ntt_fields::NTTField;
pub use prime_fields::PrimeField;

/// Normalize stored field words in place before hashing or serialization.
#[inline]
pub fn canonicalize_chunk<F: Field>(chunk: &mut [F]) {
    let mut i = 0;
    while i < chunk.len() {
        chunk[i] = chunk[i].canonicalized();
        i += 1;
    }
}

/// A trait defining the algebraic structure of a mathematical field.
///
/// Fields are algebraic structures with two operations: addition and multiplication,
/// where every nonzero element has a multiplicative inverse. In a field, division
/// by any non-zero element is possible and every element except zero has an inverse.
///
/// The [`Field`] trait extends various Rust standard library traits to ensure field elements
/// can be copied, cloned, debugged, displayed, compared, and have a sense of 'zero' and 'one'.
/// Additionally, it supports standard arithmetic operations like addition, subtraction,
/// multiplication, division, and exponentiation, as well as assignment versions of these operations.
///
/// Types implementing [`Field`] also provide implementations for scalar multiplication,
/// negation, doubling, and squaring operations, both as returning new instances and
/// mutating the current instance in place.
///
/// Implementing this trait enables types to be used within mathematical constructs and
/// algorithms that require field properties, such as many cryptographic systems, coding theory,
/// and computational number theory.
pub trait Field:
    Sized
    + Copy
    + Send
    + Sync
    + 'static
    + Debug
    + Display
    + Default
    + Eq
    + PartialEq
    + Ord
    + PartialOrd
    + Zero
    + One
    + Hash
    + Add<Self, Output = Self>
    + Sub<Self, Output = Self>
    + Mul<Self, Output = Self>
    + Div<Self, Output = Self>
    + AddAssign<Self>
    + SubAssign<Self>
    + MulAssign<Self>
    + DivAssign<Self>
    + for<'a> Add<&'a Self, Output = Self>
    + for<'a> Sub<&'a Self, Output = Self>
    + for<'a> Mul<&'a Self, Output = Self>
    + for<'a> Div<&'a Self, Output = Self>
    + for<'a> AddAssign<&'a Self>
    + for<'a> SubAssign<&'a Self>
    + for<'a> MulAssign<&'a Self>
    + for<'a> DivAssign<&'a Self>
    + Neg<Output = Self>
    + Inv<Output = Self>
    + Pow<Self::Order, Output = Self>
{
    /// The inner type of this field.
    type Value: UnsignedInteger;

    /// The type of the field's order.
    type Order: Copy;

    /// q
    const MODULUS_VALUE: Self::Value;

    /// Optional zero-copy view of fixed-int little-endian bincode element bytes.
    /// The view excludes the sequence length. It must encode each value in
    /// exactly `size_of::<Self>()` bytes, in slice order, for every input.
    /// Fields without such a view use the serializer.
    const FIXED_LE_BYTES: Option<fn(&[Self]) -> &[u8]> = None;

    /// -1
    fn neg_one() -> Self;

    /// convert values into field element
    fn new(value: Self::Value) -> Self;

    /// generate a random element.
    fn random<R: CryptoRng + Rng>(rng: &mut R) -> Self {
        let sampler = FieldUniformSampler::new();

        sampler.sample(rng)
    }

    /// Gets inner value.
    fn value(self) -> Self::Value;

    /// Return the same mathematical element in its unique wire representation.
    /// Fields with lazy representatives must override this identity default.
    /// Extension implementations must normalize every coordinate, not just value().
    #[inline]
    fn canonicalized(self) -> Self {
        self
    }

    /// Whether this element already uses its unique wire representation.
    /// This default is for fields whose arithmetic/constructors are canonical.
    #[inline]
    fn is_canonical(self) -> bool {
        true
    }

    /// Optional 160-bit lazy product-accumulation hook (`acc[i] += a[i] * b[i]`).
    /// Returns `true` if handled (e.g., Goldilocks); callers fall back to field ops otherwise.
    #[inline]
    fn wide_mul_add_slice(
        _acc_lo: &mut [u128],
        _acc_hi: &mut [u64],
        _a: &[Self],
        _b: &[Self],
    ) -> bool {
        false
    }

    /// Reduce a `(lo, hi)` 160-bit accumulator produced by `wide_mul_add_slice` back to `Self`.
    #[inline]
    fn wide_reduce_acc(_lo: u128, _hi: u64) -> Self {
        Self::zero()
    }

    /// Fused 8-product dot product `sum_{i=0..4} (r0[i]*a[i] + r1[i]*b[i])` with a single
    /// lazy modular reduction on supported fields (e.g., Goldilocks 160-bit accumulator).
    #[inline]
    fn wide_dot_pair_4(r0: &[Self], a: &[Self], r1: &[Self], b: &[Self]) -> Self {
        r0[0] * a[0] + r0[1] * a[1] + r0[2] * a[2] + r0[3] * a[3]
            + r1[0] * b[0] + r1[1] * b[1] + r1[2] * b[2] + r1[3] * b[3]
    }

    /// Fused 16-product dot product `sum_{i=0..8} (r0[i]*a[i] + r1[i]*b[i])` with a single
    /// lazy modular reduction on supported fields (e.g., Goldilocks 160-bit accumulator).
    #[inline]
    fn wide_dot_pair_8(r0: &[Self], a: &[Self], r1: &[Self], b: &[Self]) -> Self {
        r0[0] * a[0] + r0[1] * a[1] + r0[2] * a[2] + r0[3] * a[3]
            + r0[4] * a[4] + r0[5] * a[5] + r0[6] * a[6] + r0[7] * a[7]
            + r1[0] * b[0] + r1[1] * b[1] + r1[2] * b[2] + r1[3] * b[3]
            + r1[4] * b[4] + r1[5] * b[5] + r1[6] * b[6] + r1[7] * b[7]
    }

    /// Optional 8-suffix batched forward-difference extrapolation into SoA buffer `outs[node][lane]`.
    /// Returns `true` when handled by a SIMD fast path (e.g., Goldilocks AVX-512).
    #[inline]
    fn extrapolate_pair_8x_soa(
        _rows0: [&[Self]; 8],
        _rows1: [&[Self]; 8],
        _outs_soa: &mut [[Self; 8]; 64],
        _output_len: usize,
    ) -> bool {
        false
    }

    /// In-place slice subtraction `dst[i] -= src[i]` (uses AVX-512 8-wide subtraction on Goldilocks).
    #[inline]
    fn sub_assign_slice(dst: &mut [Self], src: &[Self]) {
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d -= s;
        }
    }

    /// In-place DIF butterfly `(left[i], right[i]) = (left[i] + right[i], left[i] - right[i])`.
    #[inline]
    fn butterfly_add_sub_slice(left: &mut [Self], right: &mut [Self]) {
        let len = left.len().min(right.len());
        for i in 0..len {
            let a = left[i];
            let b = right[i];
            left[i] = a + b;
            right[i] = a - b;
        }
    }

    /// In-place scaled slice accumulation `dst[i] += scale * src[i]`.
    #[inline]
    fn add_scaled_slice(dst: &mut [Self], src: &[Self], scale: Self) {
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d += scale * s;
        }
    }

    /// In-place geometric scaling `buf[i] *= start * step^i`.
    #[inline]
    fn mul_geom_slice(buf: &mut [Self], start: Self, step: Self) {
        let mut p = start;
        for x in buf.iter_mut() {
            *x *= p;
            p *= step;
        }
    }

    /// Fused coset polynomial folding + geometric twiddle:
    /// computes `out[j] = (sum_{c >= 0, c*m + j < coeffs.len()} coeffs[c*m + j] * s_k^c) * (apply_twiddle ? alpha_k^j : 1)`
    /// in a single streaming pass over `out` (`m = out.len()`, `coeffs.len() >= m`).
    #[inline]
    fn fold_coset_and_twiddle(
        out: &mut [Self],
        coeffs: &[Self],
        s_k: Self,
        alpha_k: Self,
        apply_twiddle: bool,
    ) {
        let m = out.len();
        debug_assert!(m > 0 && coeffs.len() >= m);
        out.copy_from_slice(&coeffs[..m]);
        let mut s_pow = s_k;
        let mut offset = m;
        while offset < coeffs.len() {
            let chunk = &coeffs[offset..(offset + m).min(coeffs.len())];
            Self::add_scaled_slice(&mut out[..chunk.len()], chunk, s_pow);
            s_pow *= s_k;
            offset += m;
        }
        if apply_twiddle {
            Self::mul_geom_slice(out, Self::one(), alpha_k);
        }
    }

    /// Convert signed `i32` coefficients into canonical field elements `dst[i] = src[i] mod p`.
    #[inline]
    fn from_i32_slice(dst: &mut [Self], src: &[i32]) {
        use crate::AsInto;
        let len = dst.len().min(src.len());
        for (d, &v) in dst[..len].iter_mut().zip(&src[..len]) {
            *d = if v >= 0 {
                Self::new((v as u64).as_into())
            } else {
                -Self::new((v.unsigned_abs() as u64).as_into())
            };
        }
    }

    /// Fused coset polynomial folding + geometric twiddle directly from signed `i32` coefficients
    /// (zero intermediate `Vec<Self>` materialization and halved DRAM read bandwidth).
    #[inline]
    fn fold_coset_and_twiddle_i32(
        out: &mut [Self],
        coeffs: &[i32],
        s_k: Self,
        alpha_k: Self,
        apply_twiddle: bool,
    ) {
        use crate::AsInto;
        let m = out.len();
        let n = coeffs.len();
        debug_assert!(m > 0 && n >= m);
        Self::from_i32_slice(out, &coeffs[..m]);
        let mut s_pow = s_k;
        let mut offset = m;
        while offset < n {
            let end = (offset + m).min(n);
            for (d, &v) in out[..end - offset].iter_mut().zip(&coeffs[offset..end]) {
                let fv = if v >= 0 {
                    Self::new((v as u64).as_into())
                } else {
                    -Self::new((v.unsigned_abs() as u64).as_into())
                };
                *d += fv * s_pow;
            }
            s_pow *= s_k;
            offset += m;
        }
        if apply_twiddle {
            Self::mul_geom_slice(out, Self::one(), alpha_k);
        }
    }

    /// Strided twiddle multiply `dst[i] = src[i] * twiddles[i * stride]`.
    #[inline]
    fn mul_slice_twiddle(dst: &mut [Self], src: &[Self], twiddles: &[Self], stride: usize) {
        let len = dst.len().min(src.len());
        for i in 0..len {
            dst[i] = src[i] * twiddles[i * stride];
        }
    }

    /// Strided DIF butterfly multiply `dst[i] = (a[i] - b[i]) * twiddles[i * stride]`.
    #[inline]
    fn sub_mul_slice_twiddle(
        dst: &mut [Self],
        a: &[Self],
        b: &[Self],
        twiddles: &[Self],
        stride: usize,
    ) {
        let len = dst.len().min(a.len()).min(b.len());
        for i in 0..len {
            dst[i] = (a[i] - b[i]) * twiddles[i * stride];
        }
    }

    /// Evaluate a single polynomial `coeffs[0..n]` at `xs.len()` points simultaneously,
    /// writing strictly canonicalized (`< P`) evaluations into `out[0..xs.len()]`.
    #[inline]
    fn eval_poly_multi_horner(coeffs: &[Self], xs: &[Self], out: &mut [Self]) {
        let n = coeffs.len();
        let m = xs.len().min(out.len());
        if n == 0 {
            out[..m].fill(Self::zero());
            return;
        }
        for idx in 0..m {
            let x = xs[idx];
            if n < 16 {
                let mut acc = Self::zero();
                for &c in coeffs.iter().rev() {
                    acc = acc * x + c;
                }
                out[idx] = acc.canonicalized();
            } else {
                let x2 = x * x;
                let x4 = x2 * x2;
                let x8 = x4 * x4;
                let rem = n % 8;
                let chunks = n / 8;
                let (mut a0, mut a1, mut a2, mut a3) =
                    (Self::zero(), Self::zero(), Self::zero(), Self::zero());
                let (mut a4, mut a5, mut a6, mut a7) =
                    (Self::zero(), Self::zero(), Self::zero(), Self::zero());
                if rem > 0 {
                    let base = chunks * 8;
                    if rem > 0 { a0 = coeffs[base]; }
                    if rem > 1 { a1 = coeffs[base + 1]; }
                    if rem > 2 { a2 = coeffs[base + 2]; }
                    if rem > 3 { a3 = coeffs[base + 3]; }
                    if rem > 4 { a4 = coeffs[base + 4]; }
                    if rem > 5 { a5 = coeffs[base + 5]; }
                    if rem > 6 { a6 = coeffs[base + 6]; }
                }
                for ci in (0..chunks).rev() {
                    let b = ci * 8;
                    a0 = a0 * x8 + coeffs[b];
                    a1 = a1 * x8 + coeffs[b + 1];
                    a2 = a2 * x8 + coeffs[b + 2];
                    a3 = a3 * x8 + coeffs[b + 3];
                    a4 = a4 * x8 + coeffs[b + 4];
                    a5 = a5 * x8 + coeffs[b + 5];
                    a6 = a6 * x8 + coeffs[b + 6];
                    a7 = a7 * x8 + coeffs[b + 7];
                }
                let lo = (a0 + x * a1) + x2 * (a2 + x * a3);
                let hi = (a4 + x * a5) + x2 * (a6 + x * a7);
                out[idx] = (lo + x4 * hi).canonicalized();
            }
        }
    }

    /// Base-field inner product `<a, b>` using lazy wide accumulation when available.
    #[inline]
    fn wide_dot_slice(a: &[Self], b: &[Self]) -> Self {
        let mut acc = Self::zero();
        for (&x, &y) in a.iter().zip(b.iter()) {
            acc += x * y;
        }
        acc
    }

    /// Quadratic sumcheck pair accumulation over `(a[2*i], a[2*i+1])` and `(b[2*i], b[2*i+1])`:
    /// returns `(sum_i a[2*i] * b[2*i], sum_i (a[2*i+1] - a[2*i]) * (b[2*i+1] - b[2*i]))`.
    #[inline]
    fn sumcheck_quad_pairs(a: &[Self], b: &[Self]) -> (Self, Self) {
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

    /// LogUp-GKR leaf-layer Round-0 bulk kernel (`p = 1` everywhere):
    /// for `b in 0..tail_eq.len()`, with `qn[4*b..4*b+4] = [q0_0, q1_0, q0_1, q1_1]`,
    /// returns `(sum w*(q0_0+q1_0), sum w*(q0_0*q1_0), sum w*((q0_1-q0_0)*(q1_1-q1_0)))`.
    #[inline]
    fn logup_gkr_leaf_round0_chunk(tail_eq: &[Self], qn: &[Self]) -> (Self, Self, Self) {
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

    /// LogUp-GKR internal-layer Round-0 kernel:
    /// for `b in 0..tail_eq.len()`, returns `(sum w*t0, sum w*tinf)` where
    /// `t0 = p0_0*q1_0 + q0_0*(p1_0 + alpha*q1_0)`, `tinf = dp0*dq1 + dq0*(dp1 + alpha*dq1)`.
    #[inline]
    fn logup_gkr_internal_round0_chunk(
        tail_eq: &[Self],
        pc: &[Self],
        qc: &[Self],
        batch_alpha: Self,
    ) -> (Self, Self) {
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

    /// LogUp-GKR leaf-layer projective `{0, ∞}` bulk kernel (`p = 1` everywhere):
    /// `q0[2*b..2*b+2] = [q0_0, dq0]`, `q1[2*b..2*b+2] = [q1_0, dq1]`.
    #[inline]
    fn logup_gkr_leaf_projective_chunk(
        tail_eq: &[Self],
        q0: &[Self],
        q1: &[Self],
    ) -> (Self, Self, Self) {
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

    /// LogUp-GKR projective `{0, ∞}` general kernel (`rounds 1..layer`).
    #[inline]
    fn logup_gkr_projective_chunk(
        tail_eq: &[Self],
        p0: &[Self],
        p1: &[Self],
        q0: &[Self],
        q1: &[Self],
        batch_alpha: Self,
    ) -> (Self, Self) {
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

    /// Linear pair fold: `dst[i] = src[2*i] + alpha * (src[2*i+1] - src[2*i])`.
    #[inline]
    fn fold_pairs_linear(dst: &mut [Self], src: &[Self], alpha: Self) {
        let n = dst.len().min(src.len() / 2);
        for i in 0..n {
            let a = src[2 * i];
            dst[i] = a + alpha * (src[2 * i + 1] - a);
        }
    }

    /// In-place linear pair fold: `buf[i] = buf[2*i] + alpha * (buf[2*i+1] - buf[2*i])` for `0..len`.
    #[inline]
    fn fold_pairs_linear_inplace(buf: &mut [Self], len: usize, alpha: Self) {
        let n = len.min(buf.len() / 2);
        for i in 0..n {
            let a = buf[2 * i];
            buf[i] = a + alpha * (buf[2 * i + 1] - a);
        }
    }

    /// Linear row fold: `dst[i] = row0[i] + alpha * (row1[i] - row0[i])`.
    #[inline]
    fn fold_rows_linear(dst: &mut [Self], row0: &[Self], row1: &[Self], alpha: Self) {
        let n = dst.len().min(row0.len()).min(row1.len());
        for i in 0..n {
            let a = row0[i];
            dst[i] = a + alpha * (row1[i] - a);
        }
    }

    /// Mult-GKR Round-0->1 strided quad fold:
    /// for `lb in 0..n`, writes `dst[lb * stride + col_off] = [a_scale * (a0 + rho*(a1-a0)), b0 + rho*(b1-b0)]`
    /// where `[a0, b0, a1, b1] = src[4*lb..4*lb+4]`.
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

    /// LogUp-GKR `unit_cols` Round-0 internal kernel with cached parent `(pp_v, pq_v)`:
    /// returns `(sum w*pp_v[2*b], sum w*pq_v[2*b], sum w*(dp0*dq1 + dq0*(dp1 + alpha*dq1)))`.
    #[inline]
    fn logup_gkr_internal_round0_with_parent_chunk(
        tail_eq: &[Self],
        pp_v: &[Self],
        pq_v: &[Self],
        pc: &[Self],
        qc: &[Self],
        batch_alpha: Self,
    ) -> (Self, Self, Self) {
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

    /// LogUp-GKR `unit_cols` `b`-outer scaled leaf tile (`rounds >= 1`):
    /// returns `(sum_b w * sum_ci u0_0, sum_b w * sum_ci (ap + u0_0)*q1_0, sum_b w * sum_ci du0*dq1)`.
    #[inline]
    fn logup_gkr_scaled_leaf_tile(
        tail_eq: &[Self],
        alpha_p: &[Self],
        u0_vecs: &[&[Self]],
        q1_vecs: &[&[Self]],
    ) -> (Self, Self, Self) {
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

    /// LogUp-GKR `unit_cols` `b`-outer scaled interior tile (`rounds >= 1`):
    /// returns `(sum_b w * sum_ci (p0_0*q1_0 + q0_0*p1_0), sum_b w * sum_ci (dp0*dq1 + dq0*dp1))`.
    #[inline]
    fn logup_gkr_scaled_interior_tile(
        tail_eq: &[Self],
        p0_vecs: &[&[Self]],
        p1_vecs: &[&[Self]],
        q0_vecs: &[&[Self]],
        q1_vecs: &[&[Self]],
    ) -> (Self, Self) {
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

/// A trait defined for decomposable field, this is mainly for base field in FHE.
pub trait DecomposableField: Field {
    /// mask, return a number with `bits` 1s.
    fn mask(bits: u32) -> Self::Value;

    /// Get the length of decompose vector.
    fn decompose_len(basis: Self::Value) -> usize;

    /// Decompose `self` according to `basis`,
    /// return the decomposed vector.
    ///
    /// Now we focus on power-of-two basis.
    fn decompose(self, basis: Basis<Self>) -> Vec<Self>;

    /// Decompose `self` according to `basis`,
    /// put the decomposed result into `destination`.
    ///
    /// Now we focus on power-of-two basis.
    fn decompose_at(self, basis: Basis<Self>, destination: &mut [Self]);

    /// Decompose `self` according to `basis`'s `mask` and `bits`,
    /// return the least significant decomposed part.
    ///
    /// Now we focus on power-of-two basis.
    fn decompose_lsb_bits(&mut self, mask: Self::Value, bits: u32) -> Self;

    /// Decompose `self` according to `basis`'s `mask` and `bits`,
    /// put the least significant decomposed part into `destination`.
    ///
    /// Now we focus on power-of-two basis.
    fn decompose_lsb_bits_at(&mut self, destination: &mut Self, mask: Self::Value, bits: u32);
}

/// A trait defined for specific fields used and optimized for FHE.
pub trait FheField: DecomposableField {
    /// Creates a new instance.
    /// Can be overloaded with optimized implementation.
    #[inline]
    fn lazy_new(value: Self::Value) -> Self {
        Self::new(value)
    }

    /// Performs `self + a * b`.
    /// Can be overloaded with optimized implementation.
    #[inline]
    fn add_mul(self, a: Self, b: Self) -> Self {
        self + a * b
    }

    /// Performs `self = self + a * b`.
    #[inline]
    fn add_mul_assign(&mut self, a: Self, b: Self) {
        *self = self.add_mul(a, b);
    }

    /// Performs `self * rhs`.
    ///
    /// The result is in [0, 2*modulus) for some special modulus, such as `BarrettModulus`,
    /// and falling back to [0, modulus) for normal case.
    /// Can be overloaded with optimized implementation.
    #[inline]
    fn mul_fast(self, rhs: Self) -> Self {
        self * rhs
    }

    /// Performs `self *= rhs`.
    ///
    /// The result is in [0, 2*modulus) for some special modulus, such as `BarrettModulus`,
    /// and falling back to [0, modulus) for normal case.
    #[inline]
    fn mul_assign_fast(&mut self, rhs: Self) {
        *self = self.mul_fast(rhs);
    }

    /// Performs `self + a * b`.
    ///
    /// The result is in [0, 2*modulus) for some special modulus, such as `BarrettModulus`,
    /// and falling back to [0, modulus) for normal case.
    #[inline]
    fn add_mul_fast(self, a: Self, b: Self) -> Self {
        self + a * b
    }

    /// Performs `self = self + a * b`.
    ///
    /// The result is in [0, 2*modulus) for some special modulus, such as `BarrettModulus`,
    /// and falling back to [0, modulus) for normal case.
    #[inline]
    fn add_mul_assign_fast(&mut self, a: Self, b: Self) {
        *self = self.add_mul_fast(a, b);
    }
}
