//! AVX-512F/DQ/VL 8-wide Goldilocks (`p = 2^64 - 2^32 + 1`) SIMD kernels
//! for batched sumcheck forward-difference extrapolation and lazy inner products.

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

use crate::Goldilocks;
use crate::modulus::GOLDILOCKS_P;

const EPSILON: u64 = 0xFFFF_FFFF;

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn add_8x(a: __m512i, b: __m512i, v_eps: __m512i) -> __m512i {
    let s1 = _mm512_add_epi64(a, b);
    let c1 = _mm512_cmplt_epu64_mask(s1, a);
    let s2 = _mm512_mask_add_epi64(s1, c1, s1, v_eps);
    let c2 = _mm512_cmplt_epu64_mask(s2, s1);
    _mm512_mask_add_epi64(s2, c2, s2, v_eps)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn sub_8x(a: __m512i, b: __m512i, v_eps: __m512i) -> __m512i {
    let d1 = _mm512_sub_epi64(a, b);
    let u1 = _mm512_cmpgt_epu64_mask(b, a);
    let d2 = _mm512_mask_sub_epi64(d1, u1, d1, v_eps);
    let u2 = _mm512_cmpgt_epu64_mask(d2, d1);
    _mm512_mask_sub_epi64(d2, u2, d2, v_eps)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn canon_8x(a: __m512i, v_p: __m512i, v_eps: __m512i) -> __m512i {
    let ge = _mm512_cmpge_epu64_mask(a, v_p);
    _mm512_mask_add_epi64(a, ge, a, v_eps)
}

/// 8-suffix batched forward-difference extrapolation for `width = 4` (`8` base nodes -> `output_len <= 64`).
/// Outputs are written in SoA layout `outs_soa[node][lane]` (`lane in 0..8`), strictly canonicalized `< P`.
///
/// # Safety
/// Caller must ensure `avx512f`, `avx512dq`, and `avx512vl` are supported.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn extrapolate_k4_8x_soa(
    rows0: [&[Goldilocks]; 8],
    rows1: [&[Goldilocks]; 8],
    outs_soa: &mut [[u64; 8]; 64],
    output_len: usize,
) {
    unsafe {
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut d = [_mm512_setzero_si512(); 8];
        for j in 0..4 {
            let mut l0 = [0u64; 8];
            let mut l1 = [0u64; 8];
            for lane in 0..8 {
                l0[lane] = rows0[lane][j].0;
                l1[lane] = rows1[lane][j].0;
            }
            d[2 * j] = _mm512_loadu_si512(l0.as_ptr() as *const __m512i);
            d[2 * j + 1] = _mm512_loadu_si512(l1.as_ptr() as *const __m512i);
        }
        let init_end = output_len.min(8);
        for n in 0..init_end {
            let c = canon_8x(d[n], v_p, v_eps);
            _mm512_storeu_si512(outs_soa[n].as_mut_ptr() as *mut __m512i, c);
        }
        if output_len <= 8 {
            return;
        }
        let mut diag = [_mm512_setzero_si512(); 8];
        diag[0] = d[7];
        for order in 1..8 {
            let end = 8 - order;
            for i in 0..end {
                d[i] = sub_8x(d[i + 1], d[i], v_eps);
            }
            diag[order] = d[end - 1];
        }
        for n in 8..output_len {
            diag[6] = add_8x(diag[6], diag[7], v_eps);
            diag[5] = add_8x(diag[5], diag[6], v_eps);
            diag[4] = add_8x(diag[4], diag[5], v_eps);
            diag[3] = add_8x(diag[3], diag[4], v_eps);
            diag[2] = add_8x(diag[2], diag[3], v_eps);
            diag[1] = add_8x(diag[1], diag[2], v_eps);
            diag[0] = add_8x(diag[0], diag[1], v_eps);
            let c = canon_8x(diag[0], v_p, v_eps);
            _mm512_storeu_si512(outs_soa[n].as_mut_ptr() as *mut __m512i, c);
        }
    }
}

/// 8-suffix batched forward-difference extrapolation for `width = 8` (`16` base nodes -> `output_len <= 64`).
/// Outputs are written in SoA layout `outs_soa[node][lane]` (`lane in 0..8`), strictly canonicalized `< P`.
///
/// # Safety
/// Caller must ensure `avx512f`, `avx512dq`, and `avx512vl` are supported.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn extrapolate_k8_8x_soa(
    rows0: [&[Goldilocks]; 8],
    rows1: [&[Goldilocks]; 8],
    outs_soa: &mut [[u64; 8]; 64],
    output_len: usize,
) {
    unsafe {
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut d = [_mm512_setzero_si512(); 16];
        for j in 0..8 {
            let mut l0 = [0u64; 8];
            let mut l1 = [0u64; 8];
            for lane in 0..8 {
                l0[lane] = rows0[lane][j].0;
                l1[lane] = rows1[lane][j].0;
            }
            d[2 * j] = _mm512_loadu_si512(l0.as_ptr() as *const __m512i);
            d[2 * j + 1] = _mm512_loadu_si512(l1.as_ptr() as *const __m512i);
        }
        let init_end = output_len.min(16);
        for n in 0..init_end {
            let c = canon_8x(d[n], v_p, v_eps);
            _mm512_storeu_si512(outs_soa[n].as_mut_ptr() as *mut __m512i, c);
        }
        if output_len <= 16 {
            return;
        }
        let mut diag = [_mm512_setzero_si512(); 16];
        diag[0] = d[15];
        for order in 1..16 {
            let end = 16 - order;
            for i in 0..end {
                d[i] = sub_8x(d[i + 1], d[i], v_eps);
            }
            diag[order] = d[end - 1];
        }
        for n in 16..output_len {
            for i in (0..15).rev() {
                diag[i] = add_8x(diag[i], diag[i + 1], v_eps);
            }
            let c = canon_8x(diag[0], v_p, v_eps);
            _mm512_storeu_si512(outs_soa[n].as_mut_ptr() as *mut __m512i, c);
        }
    }
}

/// 8-wide AVX-512 in-place slice subtraction `dst[i] -= src[i]` over Goldilocks
/// (used by fast Möbius transforms in LiftWHIR / WHIR).
///
/// # Safety
/// Caller must ensure `avx512f`, `avx512dq`, and `avx512vl` are supported.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn sub_slice_inplace_avx512(dst: &mut [Goldilocks], src: &[Goldilocks]) {
    unsafe {
        let len = dst.len().min(src.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let chunks = len / 8;
        let dp = dst.as_mut_ptr() as *mut __m512i;
        let sp = src.as_ptr() as *const __m512i;
        for c in 0..chunks {
            let a = _mm512_loadu_si512(dp.add(c));
            let b = _mm512_loadu_si512(sp.add(c));
            let r = sub_8x(a, b, v_eps);
            _mm512_storeu_si512(dp.add(c), r);
        }
        for i in (chunks * 8)..len {
            dst[i] -= src[i];
        }
    }
}
