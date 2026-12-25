mod extension;
mod goldilocks_ntt;
mod simd_avx512;

pub use extension::{
    GoldilocksExtension, GoldilocksExtension3, GoldilocksExtension4, GoldilocksExtension5,
    GoldilocksExtension6,
};
use serde::{Deserialize, Serialize};

use std::{
    fmt::Display,
    hash::Hash,
    ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

use num_traits::{Inv, One, Pow, Zero};

use crate::{
    DecomposableField, FheField, Field, Packable, PrimeField, TwoAdicField, div_ceil,
    modulus::{self, GoldilocksModulus, to_canonical_u64},
    reduce::{
        AddReduce, AddReduceAssign, DivReduce, DivReduceAssign, InvReduce, MulReduce,
        MulReduceAssign, NegReduce, PowReduce, SubReduce, SubReduceAssign,
    },
};

/// Implementation of Goldilocks field with fixed 8-byte little-endian wire encoding
/// (eliminating `bincode::config::standard()` 9-byte varint bloat on random 64-bit elements).
#[repr(transparent)]
#[derive(Debug, Default, Clone, Copy, bytemuck::TransparentWrapper)]
pub struct Goldilocks(u64);

impl Serialize for Goldilocks {
    #[inline]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.to_le_bytes().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Goldilocks {
    #[inline]
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let bytes: [u8; 8] = Deserialize::deserialize(deserializer)?;
        Ok(Self(u64::from_le_bytes(bytes)))
    }
}

impl Goldilocks {
    #[inline]
    fn as_canonical_u64(&self) -> u64 {
        let mut c = self.0;
        // We only need one condition subtraction, since 2 * ORDER would not fit in a u64.
        if c >= modulus::GOLDILOCKS_P {
            c -= modulus::GOLDILOCKS_P;
        }
        c
    }
}

impl Field for Goldilocks {
    type Value = u64;
    type Order = u64;

    const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;

    #[cfg(target_endian = "little")]
    const FIXED_LE_BYTES: Option<fn(&[Self]) -> &[u8]> = Some(|values| {
        bytemuck::cast_slice(<Self as bytemuck::TransparentWrapper<u64>>::peel_slice(values))
    });

    #[inline]
    fn neg_one() -> Self {
        Self(modulus::GOLDILOCKS_P - 1)
    }

    #[inline]
    fn new(value: Self::Value) -> Self {
        Self(value)
    }

    #[inline]
    fn random<R: rand::CryptoRng + rand::Rng>(rng: &mut R) -> Self {
        Self::new(crate::random::sample_word(
            &mut || rng.next_u64(),
            crate::random::gold_candidate,
        ))
    }

    #[inline]
    fn value(self) -> Self::Value {
        to_canonical_u64(self.0)
    }

    #[inline]
    fn canonicalized(self) -> Self {
        Self(to_canonical_u64(self.0))
    }

    #[inline]
    fn is_canonical(self) -> bool {
        self.0 < modulus::GOLDILOCKS_P
    }

    #[inline]
    fn wide_mul_add_slice(acc_lo: &mut [u128], acc_hi: &mut [u64], a: &[Self], b: &[Self]) -> bool {
        let len = acc_lo.len().min(acc_hi.len()).min(a.len()).min(b.len());
        for i in 0..len {
            let p = (a[i].0 as u128) * (b[i].0 as u128);
            let (s, carry) = acc_lo[i].overflowing_add(p);
            acc_lo[i] = s;
            acc_hi[i] += u64::from(carry);
        }
        true
    }

    #[inline]
    fn wide_reduce_acc(lo: u128, hi: u64) -> Self {
        Self(modulus::reduce160(lo, hi))
    }

    #[inline]
    fn wide_dot_pair_4(r0: &[Self], a: &[Self], r1: &[Self], b: &[Self]) -> Self {
        let mut lo = 0u128;
        let mut hi = 0u64;
        for i in 0..4 {
            let p0 = (r0[i].0 as u128) * (a[i].0 as u128);
            let (s0, c0) = lo.overflowing_add(p0);
            lo = s0;
            hi += u64::from(c0);
            let p1 = (r1[i].0 as u128) * (b[i].0 as u128);
            let (s1, c1) = lo.overflowing_add(p1);
            lo = s1;
            hi += u64::from(c1);
        }
        Self(modulus::reduce160(lo, hi))
    }

    #[inline]
    fn wide_dot_pair_8(r0: &[Self], a: &[Self], r1: &[Self], b: &[Self]) -> Self {
        let mut lo = 0u128;
        let mut hi = 0u64;
        for i in 0..8 {
            let p0 = (r0[i].0 as u128) * (a[i].0 as u128);
            let (s0, c0) = lo.overflowing_add(p0);
            lo = s0;
            hi += u64::from(c0);
            let p1 = (r1[i].0 as u128) * (b[i].0 as u128);
            let (s1, c1) = lo.overflowing_add(p1);
            lo = s1;
            hi += u64::from(c1);
        }
        Self(modulus::reduce160(lo, hi))
    }

    #[inline]
    fn extrapolate_pair_8x_soa(
        rows0: [&[Self]; 8],
        rows1: [&[Self]; 8],
        outs_soa: &mut [[Self; 8]; 64],
        output_len: usize,
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        {
            let k = rows0[0].len();
            if output_len <= 64
                && (k == 4 || k == 8)
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    let raw = &mut *(outs_soa as *mut [[Self; 8]; 64] as *mut [[u64; 8]; 64]);
                    if k == 4 {
                        simd_avx512::extrapolate_k4_8x_soa(rows0, rows1, raw, output_len);
                    } else {
                        simd_avx512::extrapolate_k8_8x_soa(rows0, rows1, raw, output_len);
                    }
                }
                return true;
            }
        }
        false
    }

    #[inline]
    fn sub_assign_slice(dst: &mut [Self], src: &[Self]) {
        #[cfg(target_arch = "x86_64")]
        {
            if dst.len() >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::sub_slice_inplace_avx512(dst, src);
                }
                return;
            }
        }
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d -= s;
        }
    }

    #[inline]
    fn butterfly_add_sub_slice(left: &mut [Self], right: &mut [Self]) {
        #[cfg(target_arch = "x86_64")]
        {
            if left.len().min(right.len()) >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::butterfly_add_sub_inplace_avx512(left, right);
                }
                return;
            }
        }
        let len = left.len().min(right.len());
        for i in 0..len {
            let a = left[i];
            let b = right[i];
            left[i] = a + b;
            right[i] = a - b;
        }
    }

    #[inline]
    fn add_scaled_slice(dst: &mut [Self], src: &[Self], scale: Self) {
        #[cfg(target_arch = "x86_64")]
        {
            if dst.len().min(src.len()) >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::add_scaled_slice_avx512(dst, src, scale);
                }
                return;
            }
        }
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d += scale * s;
        }
    }

    #[inline]
    fn mul_geom_slice(buf: &mut [Self], start: Self, step: Self) {
        #[cfg(target_arch = "x86_64")]
        {
            if buf.len() >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::mul_geom_inplace_avx512(buf, start, step);
                }
                return;
            }
        }
        let mut p = start;
        for x in buf.iter_mut() {
            *x *= p;
            p *= step;
        }
    }

    #[inline]
    fn mul_slice_twiddle(dst: &mut [Self], src: &[Self], twiddles: &[Self], stride: usize) {
        #[cfg(target_arch = "x86_64")]
        {
            if dst.len().min(src.len()) >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::mul_slice_twiddle_avx512(dst, src, twiddles, stride);
                }
                return;
            }
        }
        let len = dst.len().min(src.len());
        for i in 0..len {
            dst[i] = src[i] * twiddles[i * stride];
        }
    }

    #[inline]
    fn sub_mul_slice_twiddle(
        dst: &mut [Self],
        a: &[Self],
        b: &[Self],
        twiddles: &[Self],
        stride: usize,
    ) {
        #[cfg(target_arch = "x86_64")]
        {
            if dst.len().min(a.len()).min(b.len()) >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::sub_mul_slice_twiddle_avx512(dst, a, b, twiddles, stride);
                }
                return;
            }
        }
        let len = dst.len().min(a.len()).min(b.len());
        for i in 0..len {
            dst[i] = (a[i] - b[i]) * twiddles[i * stride];
        }
    }

    #[inline]
    fn fold_coset_and_twiddle(
        out: &mut [Self],
        coeffs: &[Self],
        s_k: Self,
        alpha_k: Self,
        apply_twiddle: bool,
    ) {
        #[cfg(target_arch = "x86_64")]
        {
            if out.len() >= 16
                && coeffs.len() >= out.len()
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::fold_coset_and_twiddle_avx512(
                        out,
                        coeffs,
                        s_k,
                        alpha_k,
                        apply_twiddle,
                    );
                }
                return;
            }
        }
        let m = out.len();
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

    #[inline]
    fn from_i32_slice(dst: &mut [Self], src: &[i32]) {
        #[cfg(target_arch = "x86_64")]
        {
            if dst.len().min(src.len()) >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::from_i32_slice_avx512(dst, src);
                }
                return;
            }
        }
        let len = dst.len().min(src.len());
        for (d, &v) in dst[..len].iter_mut().zip(&src[..len]) {
            let s = v as i64;
            let adj = if s < 0 {
                modulus::GOLDILOCKS_P as i64
            } else {
                0
            };
            *d = Self(s.wrapping_add(adj) as u64);
        }
    }

    #[inline]
    fn fold_coset_and_twiddle_i32(
        out: &mut [Self],
        coeffs: &[i32],
        s_k: Self,
        alpha_k: Self,
        apply_twiddle: bool,
    ) {
        #[cfg(target_arch = "x86_64")]
        {
            if out.len() >= 16
                && coeffs.len() >= out.len()
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::fold_coset_and_twiddle_i32_avx512(
                        out,
                        coeffs,
                        s_k,
                        alpha_k,
                        apply_twiddle,
                    );
                }
                return;
            }
        }
        let m = out.len();
        let n = coeffs.len();
        Self::from_i32_slice(out, &coeffs[..m]);
        let mut s_pow = s_k;
        let mut offset = m;
        while offset < n {
            let end = (offset + m).min(n);
            for (d, &v) in out[..end - offset].iter_mut().zip(&coeffs[offset..end]) {
                let s = v as i64;
                let adj = if s < 0 {
                    modulus::GOLDILOCKS_P as i64
                } else {
                    0
                };
                *d += Self(s.wrapping_add(adj) as u64) * s_pow;
            }
            s_pow *= s_k;
            offset += m;
        }
        if apply_twiddle {
            Self::mul_geom_slice(out, Self::one(), alpha_k);
        }
    }

    #[inline]
    fn eval_poly_multi_horner(coeffs: &[Self], xs: &[Self], out: &mut [Self]) {
        let m = xs.len().min(out.len());
        if m == 0 {
            return;
        }
        if coeffs.is_empty() {
            out[..m].fill(Self::zero());
            return;
        }
        #[cfg(target_arch = "x86_64")]
        {
            if m >= 2
                && coeffs.len() >= 16
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                unsafe {
                    simd_avx512::eval_poly_multi_horner_avx512(coeffs, xs, out);
                }
                return;
            }
        }
        let n = coeffs.len();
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

    #[inline]
    fn wide_dot_slice(a: &[Self], b: &[Self]) -> Self {
        let len = a.len().min(b.len());
        let mut lo0 = 0u128;
        let mut hi0 = 0u64;
        let mut lo1 = 0u128;
        let mut hi1 = 0u64;
        let mut lo2 = 0u128;
        let mut hi2 = 0u64;
        let mut lo3 = 0u128;
        let mut hi3 = 0u64;
        let mut i = 0usize;
        let lim = len & !3;
        while i < lim {
            let p0 = (a[i].0 as u128) * (b[i].0 as u128);
            let (s0, c0) = lo0.overflowing_add(p0);
            lo0 = s0;
            hi0 += u64::from(c0);

            let p1 = (a[i + 1].0 as u128) * (b[i + 1].0 as u128);
            let (s1, c1) = lo1.overflowing_add(p1);
            lo1 = s1;
            hi1 += u64::from(c1);

            let p2 = (a[i + 2].0 as u128) * (b[i + 2].0 as u128);
            let (s2, c2) = lo2.overflowing_add(p2);
            lo2 = s2;
            hi2 += u64::from(c2);

            let p3 = (a[i + 3].0 as u128) * (b[i + 3].0 as u128);
            let (s3, c3) = lo3.overflowing_add(p3);
            lo3 = s3;
            hi3 += u64::from(c3);
            i += 4;
        }
        while i < len {
            let p = (a[i].0 as u128) * (b[i].0 as u128);
            let (s, c) = lo0.overflowing_add(p);
            lo0 = s;
            hi0 += u64::from(c);
            i += 1;
        }
        let (s01, c01) = lo0.overflowing_add(lo1);
        let (s23, c23) = lo2.overflowing_add(lo3);
        let (lo, c0123) = s01.overflowing_add(s23);
        let hi = hi0 + hi1 + hi2 + hi3 + u64::from(c01) + u64::from(c23) + u64::from(c0123);
        Self(modulus::reduce160(lo, hi))
    }
}

impl DecomposableField for Goldilocks {
    #[inline]
    fn mask(bits: u32) -> Self::Value {
        u64::MAX >> (u64::BITS - bits)
    }

    #[inline]
    fn decompose_len(basis: Self::Value) -> usize {
        debug_assert!(basis.is_power_of_two() && basis > 1);
        div_ceil(
            64 - Self::MODULUS_VALUE.leading_zeros(),
            basis.trailing_zeros(),
        ) as usize
    }

    #[inline]
    fn decompose(self, basis: crate::Basis<Self>) -> Vec<Self> {
        let mut temp = self.value();

        let len = basis.decompose_len();
        let mask = basis.mask();
        let bits = basis.bits();

        let mut ret: Vec<Self> = vec![Self::zero(); len];

        for v in ret.iter_mut() {
            if temp == 0 {
                break;
            }
            *v = Self(temp & mask);
            temp >>= bits;
        }

        ret
    }

    #[inline]
    fn decompose_at(self, basis: crate::Basis<Self>, destination: &mut [Self]) {
        let mut temp = self.value();

        let mask = basis.mask();
        let bits = basis.bits();

        for v in destination {
            if temp == 0 {
                break;
            }
            *v = Self(temp & mask);
            temp >>= bits;
        }
    }

    #[inline]
    fn decompose_lsb_bits(&mut self, mask: Self::Value, bits: u32) -> Self {
        let value = self.value();
        let temp = Self(value & mask);
        *self = Self(value >> bits);
        temp
    }

    #[inline]
    fn decompose_lsb_bits_at(&mut self, destination: &mut Self, mask: Self::Value, bits: u32) {
        let value = self.value();
        *destination = Self(value & mask);
        *self = Self(value >> bits);
    }
}

impl FheField for Goldilocks {}

impl Display for Goldilocks {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl Add<Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        Self(self.0.add_reduce(rhs.0, GoldilocksModulus))
    }
}

impl Mul<Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        Self(self.0.mul_reduce(rhs.0, GoldilocksModulus))
    }
}

impl Sub<Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        Self(self.0.sub_reduce(rhs.0, GoldilocksModulus))
    }
}

impl Div<Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn div(self, rhs: Self) -> Self::Output {
        Self(self.0.div_reduce(rhs.0, GoldilocksModulus))
    }
}

impl AddAssign<Self> for Goldilocks {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.0.add_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl SubAssign<Self> for Goldilocks {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        self.0.sub_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl MulAssign<Self> for Goldilocks {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        self.0.mul_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl DivAssign<Self> for Goldilocks {
    #[inline]
    fn div_assign(&mut self, rhs: Self) {
        self.0.div_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl Add<&Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn add(self, rhs: &Self) -> Self::Output {
        Self(self.0.add_reduce(rhs.0, GoldilocksModulus))
    }
}

impl Sub<&Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: &Self) -> Self::Output {
        Self(self.0.sub_reduce(rhs.0, GoldilocksModulus))
    }
}

impl Mul<&Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: &Self) -> Self::Output {
        Self(self.0.mul_reduce(rhs.0, GoldilocksModulus))
    }
}

impl Div<&Self> for Goldilocks {
    type Output = Self;
    #[inline]
    fn div(self, rhs: &Self) -> Self::Output {
        Self(self.0.div_reduce(rhs.0, GoldilocksModulus))
    }
}

impl AddAssign<&Self> for Goldilocks {
    #[inline]
    fn add_assign(&mut self, rhs: &Self) {
        self.0.add_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl SubAssign<&Self> for Goldilocks {
    #[inline]
    fn sub_assign(&mut self, rhs: &Self) {
        self.0.sub_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl MulAssign<&Self> for Goldilocks {
    #[inline]
    fn mul_assign(&mut self, rhs: &Self) {
        self.0.mul_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl DivAssign<&Self> for Goldilocks {
    #[inline]
    fn div_assign(&mut self, rhs: &Self) {
        self.0.div_reduce_assign(rhs.0, GoldilocksModulus);
    }
}

impl PartialEq for Goldilocks {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_canonical_u64() == other.as_canonical_u64()
    }
}

impl Eq for Goldilocks {}

impl PartialOrd for Goldilocks {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Goldilocks {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_canonical_u64().cmp(&other.as_canonical_u64())
    }
}

impl Hash for Goldilocks {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_canonical_u64().hash(state);
    }
}
impl Neg for Goldilocks {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self::Output {
        Self(self.0.neg_reduce(GoldilocksModulus))
    }
}

impl Inv for Goldilocks {
    type Output = Self;
    #[inline]
    fn inv(self) -> Self::Output {
        Self(self.0.inv_reduce(GoldilocksModulus))
    }
}

impl Pow<u64> for Goldilocks {
    type Output = Self;
    #[inline]
    fn pow(self, rhs: u64) -> Self::Output {
        Self(self.0.pow_reduce(rhs, GoldilocksModulus))
    }
}

impl Zero for Goldilocks {
    #[inline]
    fn is_zero(&self) -> bool {
        self.as_canonical_u64() == 0
    }

    #[inline]
    fn set_zero(&mut self) {
        *self = Self(0);
    }

    #[inline]
    fn zero() -> Self {
        Self(0)
    }
}

impl One for Goldilocks {
    #[inline]
    fn is_one(&self) -> bool
    where
        Self: PartialEq,
    {
        *self == Self(1)
    }

    #[inline]
    fn set_one(&mut self) {
        *self = Self(1);
    }

    #[inline]
    fn one() -> Self {
        Self(1)
    }
}

impl PrimeField for Goldilocks {
    #[inline]
    fn is_prime_field() -> bool {
        true
    }
}

impl Packable for Goldilocks {}

impl TwoAdicField for Goldilocks {
    const TWO_ADICITY: usize = 32;

    fn two_adic_generator(bits: usize) -> Self {
        // TODO: Consider a `match` which may speed this up.
        assert!(bits <= Self::TWO_ADICITY);
        let base = Self(1_753_635_133_440_165_772); // generates the whole 2^TWO_ADICITY group
        exp_power_of_2(base, Self::TWO_ADICITY - bits)
    }
}

#[must_use]
fn exp_power_of_2<F: Field>(x: F, power_log: usize) -> F {
    let mut res = x;
    for _ in 0..power_log {
        res = res * res;
    }
    res
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lazy_goldilocks_p_is_zero() {
        let p_raw = Goldilocks(modulus::GOLDILOCKS_P);
        assert!(p_raw.is_zero());
        assert_eq!(p_raw, Goldilocks::zero());
        assert_eq!(p_raw.as_canonical_u64(), 0);
        let one = Goldilocks(modulus::GOLDILOCKS_P + 1);
        assert!(!one.is_zero());
        assert!(one.is_one());
    }
}
