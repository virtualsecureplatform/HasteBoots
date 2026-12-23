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
