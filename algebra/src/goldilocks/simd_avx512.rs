//! AVX-512F/DQ/VL 8-wide Goldilocks (`p = 2^64 - 2^32 + 1`) SIMD kernels
//! for batched sumcheck forward-difference extrapolation and lazy inner products.

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

use crate::Field;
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

/// Exact 8-wide 64x64 -> 128-bit unsigned multiplication `(lo, hi)` using `_mm512_mul_epu32`.
/// Valid for ALL arbitrary `u64` inputs in `[0, 2^64 - 1]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn mul_64x64_8x(
    a: __m512i,
    b: __m512i,
    v_eps: __m512i,
    v_2p32: __m512i,
) -> (__m512i, __m512i) {
    let a_hi = _mm512_srli_epi64(a, 32);
    let b_hi = _mm512_srli_epi64(b, 32);
    let p00 = _mm512_mul_epu32(a, b);
    let p01 = _mm512_mul_epu32(a, b_hi);
    let p10 = _mm512_mul_epu32(a_hi, b);
    let p11 = _mm512_mul_epu32(a_hi, b_hi);

    let mid0 = _mm512_add_epi64(p01, _mm512_srli_epi64(p00, 32));
    let mid = _mm512_add_epi64(mid0, p10);
    let c_mid = _mm512_cmplt_epu64_mask(mid, p10);

    let lo = _mm512_or_si512(_mm512_and_si512(p00, v_eps), _mm512_slli_epi64(mid, 32));
    let hi0 = _mm512_add_epi64(p11, _mm512_srli_epi64(mid, 32));
    let hi = _mm512_mask_add_epi64(hi0, c_mid, hi0, v_2p32);
    (lo, hi)
}

/// Exact 8-wide Goldilocks 128-bit reduction `lo + 2^64 * hi mod P` (lazy `< 2^64` output).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn reduce128_8x(lo: __m512i, hi: __m512i, v_eps: __m512i) -> __m512i {
    unsafe {
        let hi_hi = _mm512_srli_epi64(hi, 32);
        let hi_lo = _mm512_and_si512(hi, v_eps);
        let t0_raw = _mm512_sub_epi64(lo, hi_hi);
        let borrow = _mm512_cmpgt_epu64_mask(hi_hi, lo);
        let t0 = _mm512_mask_sub_epi64(t0_raw, borrow, t0_raw, v_eps);
        let t1 = _mm512_mul_epu32(hi_lo, v_eps);
        add_8x(t0, t1, v_eps)
    }
}

/// Exact 8-wide Goldilocks multiplication `(a * b) mod P` (lazy `< 2^64` output).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn mul_8x(a: __m512i, b: __m512i, v_eps: __m512i, v_2p32: __m512i) -> __m512i {
    unsafe {
        let (lo, hi) = mul_64x64_8x(a, b, v_eps, v_2p32);
        reduce128_8x(lo, hi, v_eps)
    }
}

/// 8-wide 192-bit multiply-accumulate `(s0, s1, s2) += a * b` (exact for up to `2^30` terms).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn mac_192_8x(
    s0: &mut __m512i,
    s1: &mut __m512i,
    s2: &mut __m512i,
    a: __m512i,
    b: __m512i,
    v_eps: __m512i,
    v_2p32: __m512i,
    v_one: __m512i,
) {
    unsafe {
        let (lo, hi) = mul_64x64_8x(a, b, v_eps, v_2p32);
        let n0 = _mm512_add_epi64(*s0, lo);
        let c0 = _mm512_cmplt_epu64_mask(n0, *s0);
        let t1 = _mm512_add_epi64(*s1, hi);
        let c1a = _mm512_cmplt_epu64_mask(t1, *s1);
        let n1 = _mm512_mask_add_epi64(t1, c0, t1, v_one);
        let c1b = _mm512_cmplt_epu64_mask(n1, t1);
        *s0 = n0;
        *s1 = n1;
        *s2 = _mm512_mask_add_epi64(*s2, c1a | c1b, *s2, v_one);
    }
}

/// Exact 8-wide 192-bit Goldilocks reduction `s0 + 2^64 * s1 + 2^128 * s2 mod P`
/// (requires `s2 < 2^31`, returns canonical `< P`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn reduce192_8x(
    s0: __m512i,
    s1: __m512i,
    s2: __m512i,
    v_eps: __m512i,
    v_p: __m512i,
) -> __m512i {
    unsafe {
        let r = reduce128_8x(s0, s1, v_eps);
        let sub_hi = _mm512_slli_epi64(s2, 32);
        canon_8x(sub_8x(r, sub_hi, v_eps), v_p, v_eps)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn hsum_8x(v: __m512i) -> Goldilocks {
    unsafe {
        let mut lanes = [0u64; 8];
        _mm512_storeu_si512(lanes.as_mut_ptr() as *mut __m512i, v);
        let mut acc = Goldilocks::new(lanes[0]);
        for &x in &lanes[1..] {
            acc += Goldilocks::new(x);
        }
        acc
    }
}

/// 8-wide AVX-512 in-place DIF butterfly `(left[i], right[i]) = (left[i] + right[i], left[i] - right[i])`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn butterfly_add_sub_inplace_avx512(left: &mut [Goldilocks], right: &mut [Goldilocks]) {
    unsafe {
        let len = left.len().min(right.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let chunks = len / 8;
        let lp = left.as_mut_ptr() as *mut __m512i;
        let rp = right.as_mut_ptr() as *mut __m512i;
        for c in 0..chunks {
            let a = _mm512_loadu_si512(lp.add(c));
            let b = _mm512_loadu_si512(rp.add(c));
            _mm512_storeu_si512(lp.add(c), add_8x(a, b, v_eps));
            _mm512_storeu_si512(rp.add(c), sub_8x(a, b, v_eps));
        }
        for i in (chunks * 8)..len {
            let a = left[i];
            let b = right[i];
            left[i] = a + b;
            right[i] = a - b;
        }
    }
}

/// 8-wide AVX-512 `dst[i] += scale * src[i]` over Goldilocks.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn add_scaled_slice_avx512(
    dst: &mut [Goldilocks],
    src: &[Goldilocks],
    scale: Goldilocks,
) {
    unsafe {
        let len = dst.len().min(src.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_sc = _mm512_set1_epi64(scale.0 as i64);
        let chunks = len / 8;
        let dp = dst.as_mut_ptr() as *mut __m512i;
        let sp = src.as_ptr() as *const __m512i;
        for c in 0..chunks {
            let d = _mm512_loadu_si512(dp.add(c));
            let s = _mm512_loadu_si512(sp.add(c));
            let p = mul_8x(s, v_sc, v_eps, v_2p32);
            _mm512_storeu_si512(dp.add(c), add_8x(d, p, v_eps));
        }
        for i in (chunks * 8)..len {
            dst[i] += scale * src[i];
        }
    }
}

/// 8-wide AVX-512 in-place geometric scaling `buf[i] *= start * step^i` (for RS coset shifts).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn mul_geom_inplace_avx512(
    buf: &mut [Goldilocks],
    start: Goldilocks,
    step: Goldilocks,
) {
    unsafe {
        let len = buf.len();
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let mut pows = [0u64; 8];
        let mut cur = start;
        for slot in &mut pows {
            *slot = cur.0;
            cur *= step;
        }
        let step2 = step * step;
        let step4 = step2 * step2;
        let step8 = step4 * step4;
        let mut v_pow = _mm512_loadu_si512(pows.as_ptr() as *const __m512i);
        let v_step8 = _mm512_set1_epi64(step8.0 as i64);
        let chunks = len / 8;
        let bp = buf.as_mut_ptr() as *mut __m512i;
        for c in 0..chunks {
            let x = _mm512_loadu_si512(bp.add(c));
            _mm512_storeu_si512(bp.add(c), mul_8x(x, v_pow, v_eps, v_2p32));
            v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
        }
        let mut tail_pows = [0u64; 8];
        _mm512_storeu_si512(tail_pows.as_mut_ptr() as *mut __m512i, v_pow);
        for (k, i) in ((chunks * 8)..len).enumerate() {
            buf[i] *= Goldilocks::new(tail_pows[k]);
        }
    }
}

/// Fused 8-wide AVX-512 coset folding + geometric twiddle:
/// computes `out[j] = (sum_{c >= 0, c*m + j < coeffs.len()} coeffs[c*m + j] * s_k^c) * (apply_twiddle ? alpha_k^j : 1)`
/// in a single write pass over `out`, eliminating `k` intermediate read/write sweeps.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn fold_coset_and_twiddle_avx512(
    out: &mut [Goldilocks],
    coeffs: &[Goldilocks],
    s_k: Goldilocks,
    alpha_k: Goldilocks,
    apply_twiddle: bool,
) {
    unsafe {
        let m = out.len();
        let n = coeffs.len();
        debug_assert!(m > 0 && n >= m);
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_s = _mm512_set1_epi64(s_k.0 as i64);

        let mut pows = [0u64; 8];
        let mut cur = Goldilocks::new(1);
        for slot in &mut pows {
            *slot = cur.0;
            cur *= alpha_k;
        }
        let step2 = alpha_k * alpha_k;
        let step4 = step2 * step2;
        let step8 = step4 * step4;
        let mut v_pow = _mm512_loadu_si512(pows.as_ptr() as *const __m512i);
        let v_step8 = _mm512_set1_epi64(step8.0 as i64);

        let k_full = n / m;
        let rem_len = n - k_full * m;
        let vec_chunks = m / 8;
        let op = out.as_mut_ptr() as *mut __m512i;
        let cp = coeffs.as_ptr();

        if rem_len == 0 && k_full == 2 {
            let p0 = cp as *const __m512i;
            let p1 = cp.add(m) as *const __m512i;
            if apply_twiddle {
                for c in 0..vec_chunks {
                    let v0 = _mm512_loadu_si512(p0.add(c));
                    let v1 = _mm512_loadu_si512(p1.add(c));
                    let acc = add_8x(v0, mul_8x(v1, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                }
            } else {
                for c in 0..vec_chunks {
                    let v0 = _mm512_loadu_si512(p0.add(c));
                    let v1 = _mm512_loadu_si512(p1.add(c));
                    let acc = add_8x(v0, mul_8x(v1, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        } else if rem_len == 0 && k_full == 4 {
            let p0 = cp as *const __m512i;
            let p1 = cp.add(m) as *const __m512i;
            let p2 = cp.add(2 * m) as *const __m512i;
            let p3 = cp.add(3 * m) as *const __m512i;
            if apply_twiddle {
                for c in 0..vec_chunks {
                    let mut acc = _mm512_loadu_si512(p3.add(c));
                    acc = add_8x(_mm512_loadu_si512(p2.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p1.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p0.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                }
            } else {
                for c in 0..vec_chunks {
                    let mut acc = _mm512_loadu_si512(p3.add(c));
                    acc = add_8x(_mm512_loadu_si512(p2.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p1.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p0.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        } else if rem_len == 0 && k_full == 8 {
            let p0 = cp as *const __m512i;
            let p1 = cp.add(m) as *const __m512i;
            let p2 = cp.add(2 * m) as *const __m512i;
            let p3 = cp.add(3 * m) as *const __m512i;
            let p4 = cp.add(4 * m) as *const __m512i;
            let p5 = cp.add(5 * m) as *const __m512i;
            let p6 = cp.add(6 * m) as *const __m512i;
            let p7 = cp.add(7 * m) as *const __m512i;
            if apply_twiddle {
                for c in 0..vec_chunks {
                    let mut acc = _mm512_loadu_si512(p7.add(c));
                    acc = add_8x(_mm512_loadu_si512(p6.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p5.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p4.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p3.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p2.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p1.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p0.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                }
            } else {
                for c in 0..vec_chunks {
                    let mut acc = _mm512_loadu_si512(p7.add(c));
                    acc = add_8x(_mm512_loadu_si512(p6.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p5.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p4.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p3.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p2.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p1.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    acc = add_8x(_mm512_loadu_si512(p0.add(c)), mul_8x(acc, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        } else {
            // General `k_full >= 1` + optional partial tail (`rem_len > 0`, e.g. ZK tail `q > 0`).
            let rem_full_vecs = rem_len / 8;
            for c in 0..vec_chunks {
                let off = c * 8;
                let mut acc = if c < rem_full_vecs {
                    _mm512_loadu_si512(cp.add(k_full * m + off) as *const __m512i)
                } else if off < rem_len {
                    let mut tbuf = [0u64; 8];
                    let cnt = rem_len - off;
                    for lane in 0..cnt {
                        tbuf[lane] = (*cp.add(k_full * m + off + lane)).0;
                    }
                    _mm512_loadu_si512(tbuf.as_ptr() as *const __m512i)
                } else {
                    _mm512_setzero_si512()
                };
                if off < rem_len {
                    acc = mul_8x(acc, v_s, v_eps, v_2p32);
                }
                let mut k = k_full;
                while k > 0 {
                    k -= 1;
                    let vk = _mm512_loadu_si512(cp.add(k * m + off) as *const __m512i);
                    acc = if k + 1 == k_full && off >= rem_len {
                        vk
                    } else if k + 1 == k_full {
                        add_8x(vk, acc, v_eps)
                    } else {
                        add_8x(vk, mul_8x(acc, v_s, v_eps, v_2p32), v_eps)
                    };
                }
                if apply_twiddle {
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                } else {
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        }

        // Scalar tail for `m % 8 != 0`.
        let tail_start = vec_chunks * 8;
        if tail_start < m {
            let mut tail_pows = [0u64; 8];
            _mm512_storeu_si512(tail_pows.as_mut_ptr() as *mut __m512i, v_pow);
            for (lane, j) in (tail_start..m).enumerate() {
                let mut acc = if k_full * m + j < n {
                    coeffs[k_full * m + j]
                } else {
                    Goldilocks::new(0)
                };
                let has_top = k_full * m + j < n;
                for k in (0..k_full).rev() {
                    if k + 1 == k_full && !has_top {
                        acc = coeffs[k * m + j];
                    } else {
                        acc = acc * s_k + coeffs[k * m + j];
                    }
                }
                out[j] = if apply_twiddle {
                    acc * Goldilocks::new(tail_pows[lane])
                } else {
                    acc
                };
            }
        }
    }
}

/// Load 8 signed `i32` values and convert branchlessly to 8 canonical Goldilocks `u64` elements:
/// if `v >= 0` -> `v`, if `v < 0` -> `(v as i64).wrapping_add(P as i64) as u64 = P - |v|`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_i32_as_goldilocks_8x(
    ptr: *const i32,
    v_zero: __m512i,
    v_p: __m512i,
) -> __m512i {
    unsafe {
        let s64 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(ptr as *const __m256i));
        let neg = _mm512_cmplt_epi64_mask(s64, v_zero);
        _mm512_mask_add_epi64(s64, neg, s64, v_p)
    }
}

/// Branchless 8-wide AVX-512 conversion `dst[i] = src[i] mod GOLDILOCKS_P` for signed `i32`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn from_i32_slice_avx512(dst: &mut [Goldilocks], src: &[i32]) {
    unsafe {
        let len = dst.len().min(src.len());
        let v_zero = _mm512_setzero_si512();
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let chunks = len / 8;
        let dp = dst.as_mut_ptr() as *mut __m512i;
        let sp = src.as_ptr();
        for c in 0..chunks {
            let v = load_i32_as_goldilocks_8x(sp.add(c * 8), v_zero, v_p);
            _mm512_storeu_si512(dp.add(c), v);
        }
        for i in chunks * 8..len {
            let v = src[i] as i64;
            let adj = if v < 0 { GOLDILOCKS_P as i64 } else { 0 };
            dst[i] = Goldilocks::new(v.wrapping_add(adj) as u64);
        }
    }
}

/// Fused AVX-512 coset folding + geometric twiddle directly from signed `i32` Möbius coefficients:
/// eliminates `i32 -> Goldilocks` scratch buffers, branch mispredictions, and halves DRAM read traffic.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn fold_coset_and_twiddle_i32_avx512(
    out: &mut [Goldilocks],
    coeffs: &[i32],
    s_k: Goldilocks,
    alpha_k: Goldilocks,
    apply_twiddle: bool,
) {
    unsafe {
        let m = out.len();
        let n = coeffs.len();
        debug_assert!(m > 0 && n >= m);
        let v_zero = _mm512_setzero_si512();
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_s = _mm512_set1_epi64(s_k.0 as i64);

        let mut pows = [0u64; 8];
        let mut cur = Goldilocks::new(1);
        for slot in &mut pows {
            *slot = cur.0;
            cur *= alpha_k;
        }
        let step2 = alpha_k * alpha_k;
        let step4 = step2 * step2;
        let step8 = step4 * step4;
        let mut v_pow = _mm512_loadu_si512(pows.as_ptr() as *const __m512i);
        let v_step8 = _mm512_set1_epi64(step8.0 as i64);

        let k_full = n / m;
        let rem_len = n - k_full * m;
        let vec_chunks = m / 8;
        let op = out.as_mut_ptr() as *mut __m512i;
        let cp = coeffs.as_ptr();

        if rem_len == 0 && k_full == 2 {
            let p0 = cp;
            let p1 = cp.add(m);
            if apply_twiddle {
                for c in 0..vec_chunks {
                    let off = c * 8;
                    let v0 = load_i32_as_goldilocks_8x(p0.add(off), v_zero, v_p);
                    let v1 = load_i32_as_goldilocks_8x(p1.add(off), v_zero, v_p);
                    let acc = add_8x(v0, mul_8x(v1, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                }
            } else {
                for c in 0..vec_chunks {
                    let off = c * 8;
                    let v0 = load_i32_as_goldilocks_8x(p0.add(off), v_zero, v_p);
                    let v1 = load_i32_as_goldilocks_8x(p1.add(off), v_zero, v_p);
                    let acc = add_8x(v0, mul_8x(v1, v_s, v_eps, v_2p32), v_eps);
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        } else if rem_len == 0 && k_full == 4 {
            let p0 = cp;
            let p1 = cp.add(m);
            let p2 = cp.add(2 * m);
            let p3 = cp.add(3 * m);
            if apply_twiddle {
                for c in 0..vec_chunks {
                    let off = c * 8;
                    let mut acc = load_i32_as_goldilocks_8x(p3.add(off), v_zero, v_p);
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p2.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p1.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p0.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                }
            } else {
                for c in 0..vec_chunks {
                    let off = c * 8;
                    let mut acc = load_i32_as_goldilocks_8x(p3.add(off), v_zero, v_p);
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p2.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p1.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p0.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        } else if rem_len == 0 && k_full == 8 {
            let p0 = cp;
            let p1 = cp.add(m);
            let p2 = cp.add(2 * m);
            let p3 = cp.add(3 * m);
            let p4 = cp.add(4 * m);
            let p5 = cp.add(5 * m);
            let p6 = cp.add(6 * m);
            let p7 = cp.add(7 * m);
            if apply_twiddle {
                for c in 0..vec_chunks {
                    let off = c * 8;
                    let mut acc = load_i32_as_goldilocks_8x(p7.add(off), v_zero, v_p);
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p6.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p5.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p4.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p3.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p2.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p1.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p0.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                }
            } else {
                for c in 0..vec_chunks {
                    let off = c * 8;
                    let mut acc = load_i32_as_goldilocks_8x(p7.add(off), v_zero, v_p);
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p6.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p5.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p4.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p3.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p2.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p1.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    acc = add_8x(
                        load_i32_as_goldilocks_8x(p0.add(off), v_zero, v_p),
                        mul_8x(acc, v_s, v_eps, v_2p32),
                        v_eps,
                    );
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        } else {
            let rem_full_vecs = rem_len / 8;
            for c in 0..vec_chunks {
                let off = c * 8;
                let mut acc = if c < rem_full_vecs {
                    load_i32_as_goldilocks_8x(cp.add(k_full * m + off), v_zero, v_p)
                } else if off < rem_len {
                    let mut tbuf = [0i32; 8];
                    let cnt = rem_len - off;
                    for lane in 0..cnt {
                        tbuf[lane] = *cp.add(k_full * m + off + lane);
                    }
                    load_i32_as_goldilocks_8x(tbuf.as_ptr(), v_zero, v_p)
                } else {
                    _mm512_setzero_si512()
                };
                if off < rem_len {
                    acc = mul_8x(acc, v_s, v_eps, v_2p32);
                }
                let mut k = k_full;
                while k > 0 {
                    k -= 1;
                    let vk = load_i32_as_goldilocks_8x(cp.add(k * m + off), v_zero, v_p);
                    acc = if k + 1 == k_full && off >= rem_len {
                        vk
                    } else if k + 1 == k_full {
                        add_8x(vk, acc, v_eps)
                    } else {
                        add_8x(vk, mul_8x(acc, v_s, v_eps, v_2p32), v_eps)
                    };
                }
                if apply_twiddle {
                    _mm512_storeu_si512(op.add(c), mul_8x(acc, v_pow, v_eps, v_2p32));
                    v_pow = mul_8x(v_pow, v_step8, v_eps, v_2p32);
                } else {
                    _mm512_storeu_si512(op.add(c), acc);
                }
            }
        }

        let tail_start = vec_chunks * 8;
        if tail_start < m {
            let mut tail_pows = [0u64; 8];
            _mm512_storeu_si512(tail_pows.as_mut_ptr() as *mut __m512i, v_pow);
            let to_g = |v: i32| -> Goldilocks {
                let s = v as i64;
                let adj = if s < 0 { GOLDILOCKS_P as i64 } else { 0 };
                Goldilocks::new(s.wrapping_add(adj) as u64)
            };
            for (lane, j) in (tail_start..m).enumerate() {
                let has_top = k_full * m + j < n;
                let mut acc = if has_top {
                    to_g(coeffs[k_full * m + j])
                } else {
                    Goldilocks::new(0)
                };
                for k in (0..k_full).rev() {
                    let vk = to_g(coeffs[k * m + j]);
                    if k + 1 == k_full && !has_top {
                        acc = vk;
                    } else {
                        acc = acc * s_k + vk;
                    }
                }
                out[j] = if apply_twiddle {
                    acc * Goldilocks::new(tail_pows[lane])
                } else {
                    acc
                };
            }
        }
    }
}

/// 8-wide AVX-512 `dst[i] = src[i] * twiddles[i * stride]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn mul_slice_twiddle_avx512(
    dst: &mut [Goldilocks],
    src: &[Goldilocks],
    twiddles: &[Goldilocks],
    stride: usize,
) {
    unsafe {
        let len = dst.len().min(src.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let chunks = len / 8;
        let dp = dst.as_mut_ptr() as *mut __m512i;
        let sp = src.as_ptr() as *const __m512i;
        if stride == 1 {
            let tp = twiddles.as_ptr() as *const __m512i;
            for c in 0..chunks {
                let s = _mm512_loadu_si512(sp.add(c));
                let t = _mm512_loadu_si512(tp.add(c));
                _mm512_storeu_si512(dp.add(c), mul_8x(s, t, v_eps, v_2p32));
            }
        } else {
            let tp = twiddles.as_ptr() as *const i64;
            let idx = _mm512_set_epi64(
                (7 * stride) as i64,
                (6 * stride) as i64,
                (5 * stride) as i64,
                (4 * stride) as i64,
                (3 * stride) as i64,
                (2 * stride) as i64,
                stride as i64,
                0,
            );
            for c in 0..chunks {
                let s = _mm512_loadu_si512(sp.add(c));
                let t = _mm512_i64gather_epi64::<8>(idx, tp.add(c * 8 * stride));
                _mm512_storeu_si512(dp.add(c), mul_8x(s, t, v_eps, v_2p32));
            }
        }
        for i in (chunks * 8)..len {
            dst[i] = src[i] * twiddles[i * stride];
        }
    }
}

/// 8-wide AVX-512 `dst[i] = (a[i] - b[i]) * twiddles[i * stride]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn sub_mul_slice_twiddle_avx512(
    dst: &mut [Goldilocks],
    a: &[Goldilocks],
    b: &[Goldilocks],
    twiddles: &[Goldilocks],
    stride: usize,
) {
    unsafe {
        let len = dst.len().min(a.len()).min(b.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let chunks = len / 8;
        let dp = dst.as_mut_ptr() as *mut __m512i;
        let ap = a.as_ptr() as *const __m512i;
        let bp = b.as_ptr() as *const __m512i;
        if stride == 1 {
            let tp = twiddles.as_ptr() as *const __m512i;
            for c in 0..chunks {
                let va = _mm512_loadu_si512(ap.add(c));
                let vb = _mm512_loadu_si512(bp.add(c));
                let t = _mm512_loadu_si512(tp.add(c));
                _mm512_storeu_si512(dp.add(c), mul_8x(sub_8x(va, vb, v_eps), t, v_eps, v_2p32));
            }
        } else {
            let tp = twiddles.as_ptr() as *const i64;
            let idx = _mm512_set_epi64(
                (7 * stride) as i64,
                (6 * stride) as i64,
                (5 * stride) as i64,
                (4 * stride) as i64,
                (3 * stride) as i64,
                (2 * stride) as i64,
                stride as i64,
                0,
            );
            for c in 0..chunks {
                let va = _mm512_loadu_si512(ap.add(c));
                let vb = _mm512_loadu_si512(bp.add(c));
                let t = _mm512_i64gather_epi64::<8>(idx, tp.add(c * 8 * stride));
                _mm512_storeu_si512(dp.add(c), mul_8x(sub_8x(va, vb, v_eps), t, v_eps, v_2p32));
            }
        }
        for i in (chunks * 8)..len {
            dst[i] = (a[i] - b[i]) * twiddles[i * stride];
        }
    }
}

/// 8-query simultaneous 4-way unrolled AVX-512 Horner evaluation:
/// evaluates ONE base-field polynomial `coeffs[0..n]` at up to 8 points `vx` in parallel,
/// reading each coefficient ONCE from L1/L2 and returning strictly canonicalized (`< P`) outputs.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn eval_poly_8q_4way_avx512(
    coeffs: &[Goldilocks],
    vx: __m512i,
    v_eps: __m512i,
    v_2p32: __m512i,
    v_p: __m512i,
) -> __m512i {
    unsafe {
        let n = coeffs.len();
        let vx2 = mul_8x(vx, vx, v_eps, v_2p32);
        let vx4 = mul_8x(vx2, vx2, v_eps, v_2p32);
        let chunks = n / 4;
        let rem = n % 4;
        let mut a0 = _mm512_setzero_si512();
        let mut a1 = _mm512_setzero_si512();
        let mut a2 = _mm512_setzero_si512();
        let mut a3 = _mm512_setzero_si512();
        if rem > 0 {
            let base = chunks * 4;
            a0 = _mm512_set1_epi64(coeffs[base].0 as i64);
            if rem > 1 {
                a1 = _mm512_set1_epi64(coeffs[base + 1].0 as i64);
            }
            if rem > 2 {
                a2 = _mm512_set1_epi64(coeffs[base + 2].0 as i64);
            }
        }
        let cp = coeffs.as_ptr() as *const i64;
        for ci in (0..chunks).rev() {
            let b = ci * 4;
            let c0 = _mm512_set1_epi64(*cp.add(b));
            let c1 = _mm512_set1_epi64(*cp.add(b + 1));
            let c2 = _mm512_set1_epi64(*cp.add(b + 2));
            let c3 = _mm512_set1_epi64(*cp.add(b + 3));
            a0 = add_8x(mul_8x(a0, vx4, v_eps, v_2p32), c0, v_eps);
            a1 = add_8x(mul_8x(a1, vx4, v_eps, v_2p32), c1, v_eps);
            a2 = add_8x(mul_8x(a2, vx4, v_eps, v_2p32), c2, v_eps);
            a3 = add_8x(mul_8x(a3, vx4, v_eps, v_2p32), c3, v_eps);
        }
        let lo = add_8x(a0, mul_8x(vx, a1, v_eps, v_2p32), v_eps);
        let hi = add_8x(a2, mul_8x(vx, a3, v_eps, v_2p32), v_eps);
        canon_8x(add_8x(lo, mul_8x(vx2, hi, v_eps, v_2p32), v_eps), v_p, v_eps)
    }
}

/// Evaluate `coeffs[0..n]` at `xs[0..m]` simultaneously in 8-query AVX-512 batches,
/// storing strictly canonicalized (`< P`) outputs into `out[0..m]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn eval_poly_multi_horner_avx512(
    coeffs: &[Goldilocks],
    xs: &[Goldilocks],
    out: &mut [Goldilocks],
) {
    unsafe {
        let m = xs.len().min(out.len());
        if m == 0 {
            return;
        }
        if coeffs.is_empty() {
            out[..m].fill(Goldilocks::new(0));
            return;
        }
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let full = m / 8;
        let xp = xs.as_ptr() as *const __m512i;
        let op = out.as_mut_ptr() as *mut __m512i;
        for b in 0..full {
            let vx = _mm512_loadu_si512(xp.add(b));
            let res = eval_poly_8q_4way_avx512(coeffs, vx, v_eps, v_2p32, v_p);
            _mm512_storeu_si512(op.add(b), res);
        }
        let rem = m % 8;
        if rem > 0 {
            let base = full * 8;
            let mut xbuf = [0u64; 8];
            for i in 0..rem {
                xbuf[i] = xs[base + i].0;
            }
            let vx = _mm512_loadu_si512(xbuf.as_ptr() as *const __m512i);
            let res = eval_poly_8q_4way_avx512(coeffs, vx, v_eps, v_2p32, v_p);
            let mut obuf = [0u64; 8];
            _mm512_storeu_si512(obuf.as_mut_ptr() as *mut __m512i, res);
            for i in 0..rem {
                out[base + i] = Goldilocks::new(obuf[i]);
            }
        }
    }
}

/// Transpose 4 `__m512i` holding 8 AoS `[Goldilocks; 4]` into 4 SoA `__m512i` (`c[d][lane]`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn transpose_ext4_aos_to_soa(
    v0: __m512i,
    v1: __m512i,
    v2: __m512i,
    v3: __m512i,
) -> [__m512i; 4] {
    let idx_02 = _mm512_set_epi64(14, 10, 6, 2, 12, 8, 4, 0);
    let idx_13 = _mm512_set_epi64(15, 11, 7, 3, 13, 9, 5, 1);
    let p0 = _mm512_permutex2var_epi64(v0, idx_02, v1);
    let q0 = _mm512_permutex2var_epi64(v2, idx_02, v3);
    let p1 = _mm512_permutex2var_epi64(v0, idx_13, v1);
    let q1 = _mm512_permutex2var_epi64(v2, idx_13, v3);
    [
        _mm512_shuffle_i64x2::<0x44>(p0, q0),
        _mm512_shuffle_i64x2::<0x44>(p1, q1),
        _mm512_shuffle_i64x2::<0xEE>(p0, q0),
        _mm512_shuffle_i64x2::<0xEE>(p1, q1),
    ]
}

/// Inverse transpose: 4 SoA `__m512i` (`c[d][lane]`) -> 4 AoS `__m512i` holding 8 `[Goldilocks; 4]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn transpose_ext4_soa_to_aos(c: [__m512i; 4]) -> [__m512i; 4] {
    let t0 = _mm512_shuffle_i64x2::<0x44>(c[0], c[2]);
    let t1 = _mm512_shuffle_i64x2::<0x44>(c[1], c[3]);
    let t2 = _mm512_shuffle_i64x2::<0xEE>(c[0], c[2]);
    let t3 = _mm512_shuffle_i64x2::<0xEE>(c[1], c[3]);
    let idx_lo = _mm512_set_epi64(13, 5, 9, 1, 12, 4, 8, 0);
    let idx_hi = _mm512_set_epi64(15, 7, 11, 3, 14, 6, 10, 2);
    [
        _mm512_permutex2var_epi64(t0, idx_lo, t1),
        _mm512_permutex2var_epi64(t0, idx_hi, t1),
        _mm512_permutex2var_epi64(t2, idx_lo, t3),
        _mm512_permutex2var_epi64(t2, idx_hi, t3),
    ]
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext4_8x_soa(ptr: *const [Goldilocks; 4]) -> [__m512i; 4] {
    unsafe {
        let p = ptr as *const __m512i;
        transpose_ext4_aos_to_soa(
            _mm512_loadu_si512(p),
            _mm512_loadu_si512(p.add(1)),
            _mm512_loadu_si512(p.add(2)),
            _mm512_loadu_si512(p.add(3)),
        )
    }
}

/// Load 8 consecutive pairs `[(a[2*k], a[2*k+1]) for k in 0..8]` into `(even_soa, odd_soa)`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext4_8pairs_soa(ptr: *const [Goldilocks; 4]) -> ([__m512i; 4], [__m512i; 4]) {
    unsafe {
        let p = ptr as *const __m512i;
        let v0 = _mm512_loadu_si512(p);
        let v1 = _mm512_loadu_si512(p.add(1));
        let v2 = _mm512_loadu_si512(p.add(2));
        let v3 = _mm512_loadu_si512(p.add(3));
        let v4 = _mm512_loadu_si512(p.add(4));
        let v5 = _mm512_loadu_si512(p.add(5));
        let v6 = _mm512_loadu_si512(p.add(6));
        let v7 = _mm512_loadu_si512(p.add(7));
        let even = transpose_ext4_aos_to_soa(
            _mm512_shuffle_i64x2::<0x44>(v0, v1),
            _mm512_shuffle_i64x2::<0x44>(v2, v3),
            _mm512_shuffle_i64x2::<0x44>(v4, v5),
            _mm512_shuffle_i64x2::<0x44>(v6, v7),
        );
        let odd = transpose_ext4_aos_to_soa(
            _mm512_shuffle_i64x2::<0xEE>(v0, v1),
            _mm512_shuffle_i64x2::<0xEE>(v2, v3),
            _mm512_shuffle_i64x2::<0xEE>(v4, v5),
            _mm512_shuffle_i64x2::<0xEE>(v6, v7),
        );
        (even, odd)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext6_8x_soa(ptr: *const [Goldilocks; 6]) -> [__m512i; 6] {
    unsafe {
        let base = ptr as *const i64;
        let idx = _mm512_set_epi64(42, 36, 30, 24, 18, 12, 6, 0);
        [
            _mm512_i64gather_epi64::<8>(idx, base),
            _mm512_i64gather_epi64::<8>(idx, base.add(1)),
            _mm512_i64gather_epi64::<8>(idx, base.add(2)),
            _mm512_i64gather_epi64::<8>(idx, base.add(3)),
            _mm512_i64gather_epi64::<8>(idx, base.add(4)),
            _mm512_i64gather_epi64::<8>(idx, base.add(5)),
        ]
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext6_8pairs_soa(ptr: *const [Goldilocks; 6]) -> ([__m512i; 6], [__m512i; 6]) {
    unsafe {
        let base = ptr as *const i64;
        let idx = _mm512_set_epi64(84, 72, 60, 48, 36, 24, 12, 0);
        let even = [
            _mm512_i64gather_epi64::<8>(idx, base),
            _mm512_i64gather_epi64::<8>(idx, base.add(1)),
            _mm512_i64gather_epi64::<8>(idx, base.add(2)),
            _mm512_i64gather_epi64::<8>(idx, base.add(3)),
            _mm512_i64gather_epi64::<8>(idx, base.add(4)),
            _mm512_i64gather_epi64::<8>(idx, base.add(5)),
        ];
        let odd = [
            _mm512_i64gather_epi64::<8>(idx, base.add(6)),
            _mm512_i64gather_epi64::<8>(idx, base.add(7)),
            _mm512_i64gather_epi64::<8>(idx, base.add(8)),
            _mm512_i64gather_epi64::<8>(idx, base.add(9)),
            _mm512_i64gather_epi64::<8>(idx, base.add(10)),
            _mm512_i64gather_epi64::<8>(idx, base.add(11)),
        ];
        (even, odd)
    }
}

/// 8-column AVX-512 base-row combination `out[j] += sum_r coeffs[r] * rows[r][j]` for `D = 4` or `6`.
/// Processes 8 contiguous columns per iteration using register-resident 192-bit accumulators.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn combine_base_rows_avx512<const D: usize>(
    out: &mut [[Goldilocks; D]],
    coeffs: &[[Goldilocks; D]],
    rows: &[&[Goldilocks]],
) {
    unsafe {
        let len = out.len();
        let num_rows = rows.len();
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let zero = _mm512_setzero_si512();

        let chunks = len / 8;
        for ch in 0..chunks {
            let col = ch * 8;
            let mut s0 = [zero; D];
            let mut s1 = [zero; D];
            let mut s2 = [zero; D];
            for r in 0..num_rows {
                let x = _mm512_loadu_si512(rows[r].as_ptr().add(col) as *const __m512i);
                let c = &coeffs[r];
                for d in 0..D {
                    let cd = _mm512_set1_epi64(c[d].0 as i64);
                    mac_192_8x(&mut s0[d], &mut s1[d], &mut s2[d], cd, x, v_eps, v_2p32, v_one);
                }
            }
            if D == 4 {
                let red = [
                    reduce192_8x(s0[0], s1[0], s2[0], v_eps, v_p),
                    reduce192_8x(s0[1], s1[1], s2[1], v_eps, v_p),
                    reduce192_8x(s0[2], s1[2], s2[2], v_eps, v_p),
                    reduce192_8x(s0[3], s1[3], s2[3], v_eps, v_p),
                ];
                let aos = transpose_ext4_soa_to_aos(red);
                let op = out.as_mut_ptr().add(col) as *mut __m512i;
                for k in 0..4 {
                    let cur = _mm512_loadu_si512(op.add(k));
                    let sum = canon_8x(add_8x(cur, aos[k], v_eps), v_p, v_eps);
                    _mm512_storeu_si512(op.add(k), sum);
                }
            } else {
                let mut lanes = [[0u64; 8]; D];
                for d in 0..D {
                    let r = reduce192_8x(s0[d], s1[d], s2[d], v_eps, v_p);
                    _mm512_storeu_si512(lanes[d].as_mut_ptr() as *mut __m512i, r);
                }
                for lane in 0..8 {
                    for d in 0..D {
                        out[col + lane][d] += Goldilocks::new(lanes[d][lane]);
                    }
                }
            }
        }
        for col in (chunks * 8)..len {
            for r in 0..num_rows {
                let x = rows[r][col];
                for d in 0..D {
                    out[col][d] += coeffs[r][d] * x;
                }
            }
        }
    }
}

/// 8-wide AVX-512 base inner product `sum_i ws[i] * xs[i]` for `GoldilocksExtension4`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn dot_base_ext4_avx512(ws: &[[Goldilocks; 4]], xs: &[Goldilocks]) -> [Goldilocks; 4] {
    unsafe {
        let n = ws.len().min(xs.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let zero = _mm512_setzero_si512();
        let mut s0 = [zero; 4];
        let mut s1 = [zero; 4];
        let mut s2 = [zero; 4];
        let chunks = n / 8;
        for ch in 0..chunks {
            let i = ch * 8;
            let x = _mm512_loadu_si512(xs.as_ptr().add(i) as *const __m512i);
            let w = load_ext4_8x_soa(ws.as_ptr().add(i));
            for d in 0..4 {
                mac_192_8x(&mut s0[d], &mut s1[d], &mut s2[d], w[d], x, v_eps, v_2p32, v_one);
            }
        }
        let mut out = [
            hsum_8x(reduce192_8x(s0[0], s1[0], s2[0], v_eps, v_p)),
            hsum_8x(reduce192_8x(s0[1], s1[1], s2[1], v_eps, v_p)),
            hsum_8x(reduce192_8x(s0[2], s1[2], s2[2], v_eps, v_p)),
            hsum_8x(reduce192_8x(s0[3], s1[3], s2[3], v_eps, v_p)),
        ];
        for i in (chunks * 8)..n {
            let x = xs[i];
            for d in 0..4 {
                out[d] += ws[i][d] * x;
            }
        }
        out
    }
}

/// 8-wide AVX-512 base inner product `sum_i ws[i] * xs[i]` for `GoldilocksExtension6`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn dot_base_ext6_avx512(ws: &[[Goldilocks; 6]], xs: &[Goldilocks]) -> [Goldilocks; 6] {
    unsafe {
        let n = ws.len().min(xs.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let zero = _mm512_setzero_si512();
        let mut s0 = [zero; 6];
        let mut s1 = [zero; 6];
        let mut s2 = [zero; 6];
        let chunks = n / 8;
        for ch in 0..chunks {
            let i = ch * 8;
            let x = _mm512_loadu_si512(xs.as_ptr().add(i) as *const __m512i);
            let w = load_ext6_8x_soa(ws.as_ptr().add(i));
            for d in 0..6 {
                mac_192_8x(&mut s0[d], &mut s1[d], &mut s2[d], w[d], x, v_eps, v_2p32, v_one);
            }
        }
        let mut out = core::array::from_fn(|d| {
            hsum_8x(reduce192_8x(s0[d], s1[d], s2[d], v_eps, v_p))
        });
        for i in (chunks * 8)..n {
            let x = xs[i];
            for d in 0..6 {
                out[d] += ws[i][d] * x;
            }
        }
        out
    }
}

/// 8-wide AVX-512 lazy 192-bit accumulator for `GoldilocksExtension4` (`F[X]/(X^4 - 7)`).
#[cfg(target_arch = "x86_64")]
struct Ext4Acc192x8 {
    u0: [__m512i; 4],
    u1: [__m512i; 4],
    u2: [__m512i; 4],
    w0: [__m512i; 3],
    w1: [__m512i; 3],
    w2: [__m512i; 3],
}

#[cfg(target_arch = "x86_64")]
impl Ext4Acc192x8 {
    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn zero() -> Self {
        let z = _mm512_setzero_si512();
        Self {
            u0: [z; 4],
            u1: [z; 4],
            u2: [z; 4],
            w0: [z; 3],
            w1: [z; 3],
            w2: [z; 3],
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn mac(
        &mut self,
        a: [__m512i; 4],
        b: [__m512i; 4],
        v_eps: __m512i,
        v_2p32: __m512i,
        v_one: __m512i,
    ) {
        unsafe {
            mac_192_8x(&mut self.u0[0], &mut self.u1[0], &mut self.u2[0], a[0], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[1], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[2], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[3], b[1], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[0], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[1], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[2], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[3], b[2], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[0], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[1], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[2], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[2], &mut self.w1[2], &mut self.w2[2], a[3], b[3], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[0], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[1], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[2], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[3], b[0], v_eps, v_2p32, v_one);
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn finish(self, v_eps: __m512i, v_2p32: __m512i, v_p: __m512i) -> [Goldilocks; 4] {
        unsafe {
            let v7 = _mm512_set1_epi64(7);
            let c0 = add_8x(
                reduce192_8x(self.u0[0], self.u1[0], self.u2[0], v_eps, v_p),
                mul_8x(reduce192_8x(self.w0[0], self.w1[0], self.w2[0], v_eps, v_p), v7, v_eps, v_2p32),
                v_eps,
            );
            let c1 = add_8x(
                reduce192_8x(self.u0[1], self.u1[1], self.u2[1], v_eps, v_p),
                mul_8x(reduce192_8x(self.w0[1], self.w1[1], self.w2[1], v_eps, v_p), v7, v_eps, v_2p32),
                v_eps,
            );
            let c2 = add_8x(
                reduce192_8x(self.u0[2], self.u1[2], self.u2[2], v_eps, v_p),
                mul_8x(reduce192_8x(self.w0[2], self.w1[2], self.w2[2], v_eps, v_p), v7, v_eps, v_2p32),
                v_eps,
            );
            let c3 = reduce192_8x(self.u0[3], self.u1[3], self.u2[3], v_eps, v_p);
            [
                hsum_8x(canon_8x(c0, v_p, v_eps)),
                hsum_8x(canon_8x(c1, v_p, v_eps)),
                hsum_8x(canon_8x(c2, v_p, v_eps)),
                hsum_8x(c3),
            ]
        }
    }
}

/// 8-wide AVX-512 lazy 192-bit accumulator for `GoldilocksExtension6` (`F[X]/(X^6 - 7)`).
#[cfg(target_arch = "x86_64")]
struct Ext6Acc192x8 {
    u0: [__m512i; 6],
    u1: [__m512i; 6],
    u2: [__m512i; 6],
    w0: [__m512i; 5],
    w1: [__m512i; 5],
    w2: [__m512i; 5],
}

#[cfg(target_arch = "x86_64")]
impl Ext6Acc192x8 {
    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn zero() -> Self {
        let z = _mm512_setzero_si512();
        Self {
            u0: [z; 6],
            u1: [z; 6],
            u2: [z; 6],
            w0: [z; 5],
            w1: [z; 5],
            w2: [z; 5],
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn mac(
        &mut self,
        a: [__m512i; 6],
        b: [__m512i; 6],
        v_eps: __m512i,
        v_2p32: __m512i,
        v_one: __m512i,
    ) {
        unsafe {
            mac_192_8x(&mut self.u0[0], &mut self.u1[0], &mut self.u2[0], a[0], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[1], b[5], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[2], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[3], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[4], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[5], b[1], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[0], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[1], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[2], b[5], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[3], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[4], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[5], b[2], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[0], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[1], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[2], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[2], &mut self.w1[2], &mut self.w2[2], a[3], b[5], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[2], &mut self.w1[2], &mut self.w2[2], a[4], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[2], &mut self.w1[2], &mut self.w2[2], a[5], b[3], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[0], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[1], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[2], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[3], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[3], &mut self.w1[3], &mut self.w2[3], a[4], b[5], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[3], &mut self.w1[3], &mut self.w2[3], a[5], b[4], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[0], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[1], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[2], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[3], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[4], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[4], &mut self.w1[4], &mut self.w2[4], a[5], b[5], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[5], &mut self.u1[5], &mut self.u2[5], a[0], b[5], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[5], &mut self.u1[5], &mut self.u2[5], a[1], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[5], &mut self.u1[5], &mut self.u2[5], a[2], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[5], &mut self.u1[5], &mut self.u2[5], a[3], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[5], &mut self.u1[5], &mut self.u2[5], a[4], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[5], &mut self.u1[5], &mut self.u2[5], a[5], b[0], v_eps, v_2p32, v_one);
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn finish(self, v_eps: __m512i, v_2p32: __m512i, v_p: __m512i) -> [Goldilocks; 6] {
        unsafe {
            let v7 = _mm512_set1_epi64(7);
            let mut out = [Goldilocks::new(0); 6];
            for d in 0..5 {
                let c = add_8x(
                    reduce192_8x(self.u0[d], self.u1[d], self.u2[d], v_eps, v_p),
                    mul_8x(reduce192_8x(self.w0[d], self.w1[d], self.w2[d], v_eps, v_p), v7, v_eps, v_2p32),
                    v_eps,
                );
                out[d] = hsum_8x(canon_8x(c, v_p, v_eps));
            }
            out[5] = hsum_8x(reduce192_8x(self.u0[5], self.u1[5], self.u2[5], v_eps, v_p));
            out
        }
    }
}

/// 8-wide AVX-512 `GoldilocksExtension4` dot product `sum_i a[i] * b[i]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext4_dot_avx512(a: &[[Goldilocks; 4]], b: &[[Goldilocks; 4]]) -> [Goldilocks; 4] {
    unsafe {
        let n = a.len().min(b.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut total = [Goldilocks::new(0); 4];
        let mut start = 0usize;
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc = Ext4Acc192x8::zero();
            let mut i = start;
            while i < end {
                let va = load_ext4_8x_soa(a.as_ptr().add(i));
                let vb = load_ext4_8x_soa(b.as_ptr().add(i));
                acc.mac(va, vb, v_eps, v_2p32, v_one);
                i += 8;
            }
            let part = acc.finish(v_eps, v_2p32, v_p);
            for d in 0..4 {
                total[d] += part[d];
            }
            start = end;
        }
        if main_n < n {
            let tail = super::extension::goldilocks_ext4_dot_scalar(&a[main_n..n], &b[main_n..n]);
            for d in 0..4 {
                total[d] += tail[d];
            }
        }
        total
    }
}

/// 8-wide AVX-512 `GoldilocksExtension4` quadratic sumcheck pair accumulator.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext4_sumcheck_quad_pairs_avx512(
    a: &[[Goldilocks; 4]],
    b: &[[Goldilocks; 4]],
) -> ([Goldilocks; 4], [Goldilocks; 4]) {
    unsafe {
        let pairs = a.len().min(b.len()) / 2;
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut s0_tot = [Goldilocks::new(0); 4];
        let mut s2_tot = [Goldilocks::new(0); 4];
        const TILE: usize = 1 << 20;
        let main_p = pairs & !7;
        let mut start = 0usize;
        while start < main_p {
            let end = (start + TILE).min(main_p);
            let mut acc0 = Ext4Acc192x8::zero();
            let mut acc2 = Ext4Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (a0, a1) = load_ext4_8pairs_soa(a.as_ptr().add(2 * i));
                let (b0, b1) = load_ext4_8pairs_soa(b.as_ptr().add(2 * i));
                acc0.mac(a0, b0, v_eps, v_2p32, v_one);
                let da = [
                    sub_8x(a1[0], a0[0], v_eps),
                    sub_8x(a1[1], a0[1], v_eps),
                    sub_8x(a1[2], a0[2], v_eps),
                    sub_8x(a1[3], a0[3], v_eps),
                ];
                let db = [
                    sub_8x(b1[0], b0[0], v_eps),
                    sub_8x(b1[1], b0[1], v_eps),
                    sub_8x(b1[2], b0[2], v_eps),
                    sub_8x(b1[3], b0[3], v_eps),
                ];
                acc2.mac(da, db, v_eps, v_2p32, v_one);
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let f2 = acc2.finish(v_eps, v_2p32, v_p);
            for d in 0..4 {
                s0_tot[d] += f0[d];
                s2_tot[d] += f2[d];
            }
            start = end;
        }
        if main_p < pairs {
            let (t0, t2) = super::extension::goldilocks_ext4_sumcheck_quad_pairs_scalar(
                &a[2 * main_p..2 * pairs],
                &b[2 * main_p..2 * pairs],
            );
            for d in 0..4 {
                s0_tot[d] += t0[d];
                s2_tot[d] += t2[d];
            }
        }
        (s0_tot, s2_tot)
    }
}

/// 8-wide AVX-512 `GoldilocksExtension4` `sum_prod_and_diff_pairs` (`mult_gkr` hot loop).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext4_sum_prod_and_diff_pairs_avx512(
    row0_flat: &[[Goldilocks; 4]],
    row1_flat: &[[Goldilocks; 4]],
    need_g1: bool,
) -> ([Goldilocks; 4], [Goldilocks; 4], [Goldilocks; 4]) {
    unsafe {
        let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut p0_tot = [Goldilocks::new(0); 4];
        let mut p1_tot = [Goldilocks::new(0); 4];
        let mut pinf_tot = [Goldilocks::new(0); 4];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc0 = Ext4Acc192x8::zero();
            let mut acc1 = Ext4Acc192x8::zero();
            let mut acc_inf = Ext4Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (v0_0, v1_0) = load_ext4_8pairs_soa(row0_flat.as_ptr().add(2 * i));
                let (v0_1, v1_1) = load_ext4_8pairs_soa(row1_flat.as_ptr().add(2 * i));
                acc0.mac(v0_0, v1_0, v_eps, v_2p32, v_one);
                let dv0 = [
                    sub_8x(v0_1[0], v0_0[0], v_eps),
                    sub_8x(v0_1[1], v0_0[1], v_eps),
                    sub_8x(v0_1[2], v0_0[2], v_eps),
                    sub_8x(v0_1[3], v0_0[3], v_eps),
                ];
                let dv1 = [
                    sub_8x(v1_1[0], v1_0[0], v_eps),
                    sub_8x(v1_1[1], v1_0[1], v_eps),
                    sub_8x(v1_1[2], v1_0[2], v_eps),
                    sub_8x(v1_1[3], v1_0[3], v_eps),
                ];
                acc_inf.mac(dv0, dv1, v_eps, v_2p32, v_one);
                if need_g1 {
                    acc1.mac(v0_1, v1_1, v_eps, v_2p32, v_one);
                }
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let finf = acc_inf.finish(v_eps, v_2p32, v_p);
            for d in 0..4 {
                p0_tot[d] += f0[d];
                pinf_tot[d] += finf[d];
            }
            if need_g1 {
                let f1 = acc1.finish(v_eps, v_2p32, v_p);
                for d in 0..4 {
                    p1_tot[d] += f1[d];
                }
            }
            start = end;
        }
        if main_n < n {
            let (t0, t1, tinf) = super::extension::goldilocks_ext4_sum_prod_and_diff_pairs_scalar(
                &row0_flat[2 * main_n..2 * n],
                &row1_flat[2 * main_n..2 * n],
                need_g1,
            );
            for d in 0..4 {
                p0_tot[d] += t0[d];
                pinf_tot[d] += tinf[d];
                if need_g1 {
                    p1_tot[d] += t1[d];
                }
            }
        }
        (p0_tot, p1_tot, pinf_tot)
    }
}

/// 8-wide AVX-512 `GoldilocksExtension6` dot product `sum_i a[i] * b[i]`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext6_dot_avx512(a: &[[Goldilocks; 6]], b: &[[Goldilocks; 6]]) -> [Goldilocks; 6] {
    unsafe {
        let n = a.len().min(b.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut total = [Goldilocks::new(0); 6];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc = Ext6Acc192x8::zero();
            let mut i = start;
            while i < end {
                let va = load_ext6_8x_soa(a.as_ptr().add(i));
                let vb = load_ext6_8x_soa(b.as_ptr().add(i));
                acc.mac(va, vb, v_eps, v_2p32, v_one);
                i += 8;
            }
            let part = acc.finish(v_eps, v_2p32, v_p);
            for d in 0..6 {
                total[d] += part[d];
            }
            start = end;
        }
        if main_n < n {
            let tail = super::extension::goldilocks_ext6_dot_scalar(&a[main_n..n], &b[main_n..n]);
            for d in 0..6 {
                total[d] += tail[d];
            }
        }
        total
    }
}

/// 8-wide AVX-512 `GoldilocksExtension6` quadratic sumcheck pair accumulator.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext6_sumcheck_quad_pairs_avx512(
    a: &[[Goldilocks; 6]],
    b: &[[Goldilocks; 6]],
) -> ([Goldilocks; 6], [Goldilocks; 6]) {
    unsafe {
        let pairs = a.len().min(b.len()) / 2;
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut s0_tot = [Goldilocks::new(0); 6];
        let mut s2_tot = [Goldilocks::new(0); 6];
        const TILE: usize = 1 << 20;
        let main_p = pairs & !7;
        let mut start = 0usize;
        while start < main_p {
            let end = (start + TILE).min(main_p);
            let mut acc0 = Ext6Acc192x8::zero();
            let mut acc2 = Ext6Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (a0, a1) = load_ext6_8pairs_soa(a.as_ptr().add(2 * i));
                let (b0, b1) = load_ext6_8pairs_soa(b.as_ptr().add(2 * i));
                acc0.mac(a0, b0, v_eps, v_2p32, v_one);
                let da = [
                    sub_8x(a1[0], a0[0], v_eps),
                    sub_8x(a1[1], a0[1], v_eps),
                    sub_8x(a1[2], a0[2], v_eps),
                    sub_8x(a1[3], a0[3], v_eps),
                    sub_8x(a1[4], a0[4], v_eps),
                    sub_8x(a1[5], a0[5], v_eps),
                ];
                let db = [
                    sub_8x(b1[0], b0[0], v_eps),
                    sub_8x(b1[1], b0[1], v_eps),
                    sub_8x(b1[2], b0[2], v_eps),
                    sub_8x(b1[3], b0[3], v_eps),
                    sub_8x(b1[4], b0[4], v_eps),
                    sub_8x(b1[5], b0[5], v_eps),
                ];
                acc2.mac(da, db, v_eps, v_2p32, v_one);
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let f2 = acc2.finish(v_eps, v_2p32, v_p);
            for d in 0..6 {
                s0_tot[d] += f0[d];
                s2_tot[d] += f2[d];
            }
            start = end;
        }
        if main_p < pairs {
            let (t0, t2) = super::extension::goldilocks_ext6_sumcheck_quad_pairs_scalar(
                &a[2 * main_p..2 * pairs],
                &b[2 * main_p..2 * pairs],
            );
            for d in 0..6 {
                s0_tot[d] += t0[d];
                s2_tot[d] += t2[d];
            }
        }
        (s0_tot, s2_tot)
    }
}

/// 8-wide AVX-512 `GoldilocksExtension6` `sum_prod_and_diff_pairs` (`mult_gkr` PQ-128 hot loop).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext6_sum_prod_and_diff_pairs_avx512(
    row0_flat: &[[Goldilocks; 6]],
    row1_flat: &[[Goldilocks; 6]],
    need_g1: bool,
) -> ([Goldilocks; 6], [Goldilocks; 6], [Goldilocks; 6]) {
    unsafe {
        let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut p0_tot = [Goldilocks::new(0); 6];
        let mut p1_tot = [Goldilocks::new(0); 6];
        let mut pinf_tot = [Goldilocks::new(0); 6];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc0 = Ext6Acc192x8::zero();
            let mut acc1 = Ext6Acc192x8::zero();
            let mut acc_inf = Ext6Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (v0_0, v1_0) = load_ext6_8pairs_soa(row0_flat.as_ptr().add(2 * i));
                let (v0_1, v1_1) = load_ext6_8pairs_soa(row1_flat.as_ptr().add(2 * i));
                acc0.mac(v0_0, v1_0, v_eps, v_2p32, v_one);
                let dv0 = [
                    sub_8x(v0_1[0], v0_0[0], v_eps),
                    sub_8x(v0_1[1], v0_0[1], v_eps),
                    sub_8x(v0_1[2], v0_0[2], v_eps),
                    sub_8x(v0_1[3], v0_0[3], v_eps),
                    sub_8x(v0_1[4], v0_0[4], v_eps),
                    sub_8x(v0_1[5], v0_0[5], v_eps),
                ];
                let dv1 = [
                    sub_8x(v1_1[0], v1_0[0], v_eps),
                    sub_8x(v1_1[1], v1_0[1], v_eps),
                    sub_8x(v1_1[2], v1_0[2], v_eps),
                    sub_8x(v1_1[3], v1_0[3], v_eps),
                    sub_8x(v1_1[4], v1_0[4], v_eps),
                    sub_8x(v1_1[5], v1_0[5], v_eps),
                ];
                acc_inf.mac(dv0, dv1, v_eps, v_2p32, v_one);
                if need_g1 {
                    acc1.mac(v0_1, v1_1, v_eps, v_2p32, v_one);
                }
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let finf = acc_inf.finish(v_eps, v_2p32, v_p);
            for d in 0..6 {
                p0_tot[d] += f0[d];
                pinf_tot[d] += finf[d];
            }
            if need_g1 {
                let f1 = acc1.finish(v_eps, v_2p32, v_p);
                for d in 0..6 {
                    p1_tot[d] += f1[d];
                }
            }
            start = end;
        }
        if main_n < n {
            let (t0, t1, tinf) = super::extension::goldilocks_ext6_sum_prod_and_diff_pairs_scalar(
                &row0_flat[2 * main_n..2 * n],
                &row1_flat[2 * main_n..2 * n],
                need_g1,
            );
            for d in 0..6 {
                p0_tot[d] += t0[d];
                pinf_tot[d] += tinf[d];
                if need_g1 {
                    p1_tot[d] += t1[d];
                }
            }
        }
        (p0_tot, p1_tot, pinf_tot)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext3_8x_soa(ptr: *const [Goldilocks; 3]) -> [__m512i; 3] {
    unsafe {
        let base = ptr as *const i64;
        let idx = _mm512_set_epi64(21, 18, 15, 12, 9, 6, 3, 0);
        [
            _mm512_i64gather_epi64::<8>(idx, base),
            _mm512_i64gather_epi64::<8>(idx, base.add(1)),
            _mm512_i64gather_epi64::<8>(idx, base.add(2)),
        ]
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext3_8pairs_soa(ptr: *const [Goldilocks; 3]) -> ([__m512i; 3], [__m512i; 3]) {
    unsafe {
        let base = ptr as *const i64;
        let idx = _mm512_set_epi64(42, 36, 30, 24, 18, 12, 6, 0);
        let even = [
            _mm512_i64gather_epi64::<8>(idx, base),
            _mm512_i64gather_epi64::<8>(idx, base.add(1)),
            _mm512_i64gather_epi64::<8>(idx, base.add(2)),
        ];
        let odd = [
            _mm512_i64gather_epi64::<8>(idx, base.add(3)),
            _mm512_i64gather_epi64::<8>(idx, base.add(4)),
            _mm512_i64gather_epi64::<8>(idx, base.add(5)),
        ];
        (even, odd)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext5_8x_soa(ptr: *const [Goldilocks; 5]) -> [__m512i; 5] {
    unsafe {
        let base = ptr as *const i64;
        let idx = _mm512_set_epi64(35, 30, 25, 20, 15, 10, 5, 0);
        [
            _mm512_i64gather_epi64::<8>(idx, base),
            _mm512_i64gather_epi64::<8>(idx, base.add(1)),
            _mm512_i64gather_epi64::<8>(idx, base.add(2)),
            _mm512_i64gather_epi64::<8>(idx, base.add(3)),
            _mm512_i64gather_epi64::<8>(idx, base.add(4)),
        ]
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext5_8pairs_soa(ptr: *const [Goldilocks; 5]) -> ([__m512i; 5], [__m512i; 5]) {
    unsafe {
        let base = ptr as *const i64;
        let idx = _mm512_set_epi64(70, 60, 50, 40, 30, 20, 10, 0);
        let even = [
            _mm512_i64gather_epi64::<8>(idx, base),
            _mm512_i64gather_epi64::<8>(idx, base.add(1)),
            _mm512_i64gather_epi64::<8>(idx, base.add(2)),
            _mm512_i64gather_epi64::<8>(idx, base.add(3)),
            _mm512_i64gather_epi64::<8>(idx, base.add(4)),
        ];
        let odd = [
            _mm512_i64gather_epi64::<8>(idx, base.add(5)),
            _mm512_i64gather_epi64::<8>(idx, base.add(6)),
            _mm512_i64gather_epi64::<8>(idx, base.add(7)),
            _mm512_i64gather_epi64::<8>(idx, base.add(8)),
            _mm512_i64gather_epi64::<8>(idx, base.add(9)),
        ];
        (even, odd)
    }
}

/// 8-wide AVX-512 base inner product `sum_i ws[i] * xs[i]` for `GoldilocksExtension3`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn dot_base_ext3_avx512(ws: &[[Goldilocks; 3]], xs: &[Goldilocks]) -> [Goldilocks; 3] {
    unsafe {
        let n = ws.len().min(xs.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let zero = _mm512_setzero_si512();
        let mut s0 = [zero; 3];
        let mut s1 = [zero; 3];
        let mut s2 = [zero; 3];
        let chunks = n / 8;
        for ch in 0..chunks {
            let i = ch * 8;
            let x = _mm512_loadu_si512(xs.as_ptr().add(i) as *const __m512i);
            let w = load_ext3_8x_soa(ws.as_ptr().add(i));
            for d in 0..3 {
                mac_192_8x(&mut s0[d], &mut s1[d], &mut s2[d], w[d], x, v_eps, v_2p32, v_one);
            }
        }
        let mut out = core::array::from_fn(|d| {
            hsum_8x(reduce192_8x(s0[d], s1[d], s2[d], v_eps, v_p))
        });
        for i in (chunks * 8)..n {
            let x = xs[i];
            for d in 0..3 {
                out[d] += ws[i][d] * x;
            }
        }
        out
    }
}

/// 8-wide AVX-512 base inner product `sum_i ws[i] * xs[i]` for `GoldilocksExtension5`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn dot_base_ext5_avx512(ws: &[[Goldilocks; 5]], xs: &[Goldilocks]) -> [Goldilocks; 5] {
    unsafe {
        let n = ws.len().min(xs.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let zero = _mm512_setzero_si512();
        let mut s0 = [zero; 5];
        let mut s1 = [zero; 5];
        let mut s2 = [zero; 5];
        let chunks = n / 8;
        for ch in 0..chunks {
            let i = ch * 8;
            let x = _mm512_loadu_si512(xs.as_ptr().add(i) as *const __m512i);
            let w = load_ext5_8x_soa(ws.as_ptr().add(i));
            for d in 0..5 {
                mac_192_8x(&mut s0[d], &mut s1[d], &mut s2[d], w[d], x, v_eps, v_2p32, v_one);
            }
        }
        let mut out = core::array::from_fn(|d| {
            hsum_8x(reduce192_8x(s0[d], s1[d], s2[d], v_eps, v_p))
        });
        for i in (chunks * 8)..n {
            let x = xs[i];
            for d in 0..5 {
                out[d] += ws[i][d] * x;
            }
        }
        out
    }
}

/// 8-wide AVX-512 lazy 192-bit accumulator for `GoldilocksExtension3` (`F[X]/(X^3 - 7)`).
#[cfg(target_arch = "x86_64")]
struct Ext3Acc192x8 {
    u0: [__m512i; 3],
    u1: [__m512i; 3],
    u2: [__m512i; 3],
    w0: [__m512i; 2],
    w1: [__m512i; 2],
    w2: [__m512i; 2],
}

#[cfg(target_arch = "x86_64")]
impl Ext3Acc192x8 {
    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn zero() -> Self {
        let z = _mm512_setzero_si512();
        Self {
            u0: [z; 3],
            u1: [z; 3],
            u2: [z; 3],
            w0: [z; 2],
            w1: [z; 2],
            w2: [z; 2],
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn mac(
        &mut self,
        a: [__m512i; 3],
        b: [__m512i; 3],
        v_eps: __m512i,
        v_2p32: __m512i,
        v_one: __m512i,
    ) {
        unsafe {
            mac_192_8x(&mut self.u0[0], &mut self.u1[0], &mut self.u2[0], a[0], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[1], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[2], b[1], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[0], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[1], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[2], b[2], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[0], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[1], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[2], b[0], v_eps, v_2p32, v_one);
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn finish(self, v_eps: __m512i, v_2p32: __m512i, v_p: __m512i) -> [Goldilocks; 3] {
        unsafe {
            let v7 = _mm512_set1_epi64(7);
            let c0 = add_8x(
                reduce192_8x(self.u0[0], self.u1[0], self.u2[0], v_eps, v_p),
                mul_8x(reduce192_8x(self.w0[0], self.w1[0], self.w2[0], v_eps, v_p), v7, v_eps, v_2p32),
                v_eps,
            );
            let c1 = add_8x(
                reduce192_8x(self.u0[1], self.u1[1], self.u2[1], v_eps, v_p),
                mul_8x(reduce192_8x(self.w0[1], self.w1[1], self.w2[1], v_eps, v_p), v7, v_eps, v_2p32),
                v_eps,
            );
            let c2 = reduce192_8x(self.u0[2], self.u1[2], self.u2[2], v_eps, v_p);
            [
                hsum_8x(canon_8x(c0, v_p, v_eps)),
                hsum_8x(canon_8x(c1, v_p, v_eps)),
                hsum_8x(c2),
            ]
        }
    }
}

/// 8-wide AVX-512 lazy 192-bit accumulator for `GoldilocksExtension5` (`F[X]/(X^5 - 3)`).
#[cfg(target_arch = "x86_64")]
struct Ext5Acc192x8 {
    u0: [__m512i; 5],
    u1: [__m512i; 5],
    u2: [__m512i; 5],
    w0: [__m512i; 4],
    w1: [__m512i; 4],
    w2: [__m512i; 4],
}

#[cfg(target_arch = "x86_64")]
impl Ext5Acc192x8 {
    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn zero() -> Self {
        let z = _mm512_setzero_si512();
        Self {
            u0: [z; 5],
            u1: [z; 5],
            u2: [z; 5],
            w0: [z; 4],
            w1: [z; 4],
            w2: [z; 4],
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn mac(
        &mut self,
        a: [__m512i; 5],
        b: [__m512i; 5],
        v_eps: __m512i,
        v_2p32: __m512i,
        v_one: __m512i,
    ) {
        unsafe {
            mac_192_8x(&mut self.u0[0], &mut self.u1[0], &mut self.u2[0], a[0], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[1], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[2], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[3], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[0], &mut self.w1[0], &mut self.w2[0], a[4], b[1], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[0], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[1], &mut self.u1[1], &mut self.u2[1], a[1], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[2], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[3], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[1], &mut self.w1[1], &mut self.w2[1], a[4], b[2], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[0], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[1], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[2], &mut self.u1[2], &mut self.u2[2], a[2], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[2], &mut self.w1[2], &mut self.w2[2], a[3], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[2], &mut self.w1[2], &mut self.w2[2], a[4], b[3], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[0], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[1], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[2], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[3], &mut self.u1[3], &mut self.u2[3], a[3], b[0], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.w0[3], &mut self.w1[3], &mut self.w2[3], a[4], b[4], v_eps, v_2p32, v_one);

            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[0], b[4], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[1], b[3], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[2], b[2], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[3], b[1], v_eps, v_2p32, v_one);
            mac_192_8x(&mut self.u0[4], &mut self.u1[4], &mut self.u2[4], a[4], b[0], v_eps, v_2p32, v_one);
        }
    }

    #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
    #[inline]
    unsafe fn finish(self, v_eps: __m512i, v_2p32: __m512i, v_p: __m512i) -> [Goldilocks; 5] {
        unsafe {
            let v3 = _mm512_set1_epi64(3);
            let mut out = [Goldilocks::new(0); 5];
            for d in 0..4 {
                let c = add_8x(
                    reduce192_8x(self.u0[d], self.u1[d], self.u2[d], v_eps, v_p),
                    mul_8x(reduce192_8x(self.w0[d], self.w1[d], self.w2[d], v_eps, v_p), v3, v_eps, v_2p32),
                    v_eps,
                );
                out[d] = hsum_8x(canon_8x(c, v_p, v_eps));
            }
            out[4] = hsum_8x(reduce192_8x(self.u0[4], self.u1[4], self.u2[4], v_eps, v_p));
            out
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext3_dot_avx512(a: &[[Goldilocks; 3]], b: &[[Goldilocks; 3]]) -> [Goldilocks; 3] {
    unsafe {
        let n = a.len().min(b.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut total = [Goldilocks::new(0); 3];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc = Ext3Acc192x8::zero();
            let mut i = start;
            while i < end {
                let va = load_ext3_8x_soa(a.as_ptr().add(i));
                let vb = load_ext3_8x_soa(b.as_ptr().add(i));
                acc.mac(va, vb, v_eps, v_2p32, v_one);
                i += 8;
            }
            let part = acc.finish(v_eps, v_2p32, v_p);
            for d in 0..3 {
                total[d] += part[d];
            }
            start = end;
        }
        if main_n < n {
            let tail = super::extension::goldilocks_ext3_dot_scalar(&a[main_n..n], &b[main_n..n]);
            for d in 0..3 {
                total[d] += tail[d];
            }
        }
        total
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext3_sumcheck_quad_pairs_avx512(
    a: &[[Goldilocks; 3]],
    b: &[[Goldilocks; 3]],
) -> ([Goldilocks; 3], [Goldilocks; 3]) {
    unsafe {
        let pairs = a.len().min(b.len()) / 2;
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut s0_tot = [Goldilocks::new(0); 3];
        let mut s2_tot = [Goldilocks::new(0); 3];
        const TILE: usize = 1 << 20;
        let main_p = pairs & !7;
        let mut start = 0usize;
        while start < main_p {
            let end = (start + TILE).min(main_p);
            let mut acc0 = Ext3Acc192x8::zero();
            let mut acc2 = Ext3Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (a0, a1) = load_ext3_8pairs_soa(a.as_ptr().add(2 * i));
                let (b0, b1) = load_ext3_8pairs_soa(b.as_ptr().add(2 * i));
                acc0.mac(a0, b0, v_eps, v_2p32, v_one);
                let da = [
                    sub_8x(a1[0], a0[0], v_eps),
                    sub_8x(a1[1], a0[1], v_eps),
                    sub_8x(a1[2], a0[2], v_eps),
                ];
                let db = [
                    sub_8x(b1[0], b0[0], v_eps),
                    sub_8x(b1[1], b0[1], v_eps),
                    sub_8x(b1[2], b0[2], v_eps),
                ];
                acc2.mac(da, db, v_eps, v_2p32, v_one);
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let f2 = acc2.finish(v_eps, v_2p32, v_p);
            for d in 0..3 {
                s0_tot[d] += f0[d];
                s2_tot[d] += f2[d];
            }
            start = end;
        }
        if main_p < pairs {
            let (t0, t2) = super::extension::goldilocks_ext3_sumcheck_quad_pairs_scalar(
                &a[2 * main_p..2 * pairs],
                &b[2 * main_p..2 * pairs],
            );
            for d in 0..3 {
                s0_tot[d] += t0[d];
                s2_tot[d] += t2[d];
            }
        }
        (s0_tot, s2_tot)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext3_sum_prod_and_diff_pairs_avx512(
    row0_flat: &[[Goldilocks; 3]],
    row1_flat: &[[Goldilocks; 3]],
    need_g1: bool,
) -> ([Goldilocks; 3], [Goldilocks; 3], [Goldilocks; 3]) {
    unsafe {
        let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut p0_tot = [Goldilocks::new(0); 3];
        let mut p1_tot = [Goldilocks::new(0); 3];
        let mut pinf_tot = [Goldilocks::new(0); 3];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc0 = Ext3Acc192x8::zero();
            let mut acc1 = Ext3Acc192x8::zero();
            let mut acc_inf = Ext3Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (v0_0, v1_0) = load_ext3_8pairs_soa(row0_flat.as_ptr().add(2 * i));
                let (v0_1, v1_1) = load_ext3_8pairs_soa(row1_flat.as_ptr().add(2 * i));
                acc0.mac(v0_0, v1_0, v_eps, v_2p32, v_one);
                let dv0 = [
                    sub_8x(v0_1[0], v0_0[0], v_eps),
                    sub_8x(v0_1[1], v0_0[1], v_eps),
                    sub_8x(v0_1[2], v0_0[2], v_eps),
                ];
                let dv1 = [
                    sub_8x(v1_1[0], v1_0[0], v_eps),
                    sub_8x(v1_1[1], v1_0[1], v_eps),
                    sub_8x(v1_1[2], v1_0[2], v_eps),
                ];
                acc_inf.mac(dv0, dv1, v_eps, v_2p32, v_one);
                if need_g1 {
                    acc1.mac(v0_1, v1_1, v_eps, v_2p32, v_one);
                }
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let finf = acc_inf.finish(v_eps, v_2p32, v_p);
            for d in 0..3 {
                p0_tot[d] += f0[d];
                pinf_tot[d] += finf[d];
            }
            if need_g1 {
                let f1 = acc1.finish(v_eps, v_2p32, v_p);
                for d in 0..3 {
                    p1_tot[d] += f1[d];
                }
            }
            start = end;
        }
        if main_n < n {
            let (t0, t1, tinf) = super::extension::goldilocks_ext3_sum_prod_and_diff_pairs_scalar(
                &row0_flat[2 * main_n..2 * n],
                &row1_flat[2 * main_n..2 * n],
                need_g1,
            );
            for d in 0..3 {
                p0_tot[d] += t0[d];
                pinf_tot[d] += tinf[d];
                if need_g1 {
                    p1_tot[d] += t1[d];
                }
            }
        }
        (p0_tot, p1_tot, pinf_tot)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext5_dot_avx512(a: &[[Goldilocks; 5]], b: &[[Goldilocks; 5]]) -> [Goldilocks; 5] {
    unsafe {
        let n = a.len().min(b.len());
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut total = [Goldilocks::new(0); 5];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc = Ext5Acc192x8::zero();
            let mut i = start;
            while i < end {
                let va = load_ext5_8x_soa(a.as_ptr().add(i));
                let vb = load_ext5_8x_soa(b.as_ptr().add(i));
                acc.mac(va, vb, v_eps, v_2p32, v_one);
                i += 8;
            }
            let part = acc.finish(v_eps, v_2p32, v_p);
            for d in 0..5 {
                total[d] += part[d];
            }
            start = end;
        }
        if main_n < n {
            let tail = super::extension::goldilocks_ext5_dot_scalar(&a[main_n..n], &b[main_n..n]);
            for d in 0..5 {
                total[d] += tail[d];
            }
        }
        total
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext5_sumcheck_quad_pairs_avx512(
    a: &[[Goldilocks; 5]],
    b: &[[Goldilocks; 5]],
) -> ([Goldilocks; 5], [Goldilocks; 5]) {
    unsafe {
        let pairs = a.len().min(b.len()) / 2;
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut s0_tot = [Goldilocks::new(0); 5];
        let mut s2_tot = [Goldilocks::new(0); 5];
        const TILE: usize = 1 << 20;
        let main_p = pairs & !7;
        let mut start = 0usize;
        while start < main_p {
            let end = (start + TILE).min(main_p);
            let mut acc0 = Ext5Acc192x8::zero();
            let mut acc2 = Ext5Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (a0, a1) = load_ext5_8pairs_soa(a.as_ptr().add(2 * i));
                let (b0, b1) = load_ext5_8pairs_soa(b.as_ptr().add(2 * i));
                acc0.mac(a0, b0, v_eps, v_2p32, v_one);
                let da = [
                    sub_8x(a1[0], a0[0], v_eps),
                    sub_8x(a1[1], a0[1], v_eps),
                    sub_8x(a1[2], a0[2], v_eps),
                    sub_8x(a1[3], a0[3], v_eps),
                    sub_8x(a1[4], a0[4], v_eps),
                ];
                let db = [
                    sub_8x(b1[0], b0[0], v_eps),
                    sub_8x(b1[1], b0[1], v_eps),
                    sub_8x(b1[2], b0[2], v_eps),
                    sub_8x(b1[3], b0[3], v_eps),
                    sub_8x(b1[4], b0[4], v_eps),
                ];
                acc2.mac(da, db, v_eps, v_2p32, v_one);
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let f2 = acc2.finish(v_eps, v_2p32, v_p);
            for d in 0..5 {
                s0_tot[d] += f0[d];
                s2_tot[d] += f2[d];
            }
            start = end;
        }
        if main_p < pairs {
            let (t0, t2) = super::extension::goldilocks_ext5_sumcheck_quad_pairs_scalar(
                &a[2 * main_p..2 * pairs],
                &b[2 * main_p..2 * pairs],
            );
            for d in 0..5 {
                s0_tot[d] += t0[d];
                s2_tot[d] += t2[d];
            }
        }
        (s0_tot, s2_tot)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
pub unsafe fn ext5_sum_prod_and_diff_pairs_avx512(
    row0_flat: &[[Goldilocks; 5]],
    row1_flat: &[[Goldilocks; 5]],
    need_g1: bool,
) -> ([Goldilocks; 5], [Goldilocks; 5], [Goldilocks; 5]) {
    unsafe {
        let n = (row0_flat.len() / 2).min(row1_flat.len() / 2);
        let v_eps = _mm512_set1_epi64(EPSILON as i64);
        let v_2p32 = _mm512_set1_epi64(1i64 << 32);
        let v_one = _mm512_set1_epi64(1);
        let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
        let mut p0_tot = [Goldilocks::new(0); 5];
        let mut p1_tot = [Goldilocks::new(0); 5];
        let mut pinf_tot = [Goldilocks::new(0); 5];
        const TILE: usize = 1 << 20;
        let main_n = n & !7;
        let mut start = 0usize;
        while start < main_n {
            let end = (start + TILE).min(main_n);
            let mut acc0 = Ext5Acc192x8::zero();
            let mut acc1 = Ext5Acc192x8::zero();
            let mut acc_inf = Ext5Acc192x8::zero();
            let mut i = start;
            while i < end {
                let (v0_0, v1_0) = load_ext5_8pairs_soa(row0_flat.as_ptr().add(2 * i));
                let (v0_1, v1_1) = load_ext5_8pairs_soa(row1_flat.as_ptr().add(2 * i));
                acc0.mac(v0_0, v1_0, v_eps, v_2p32, v_one);
                let dv0 = [
                    sub_8x(v0_1[0], v0_0[0], v_eps),
                    sub_8x(v0_1[1], v0_0[1], v_eps),
                    sub_8x(v0_1[2], v0_0[2], v_eps),
                    sub_8x(v0_1[3], v0_0[3], v_eps),
                    sub_8x(v0_1[4], v0_0[4], v_eps),
                ];
                let dv1 = [
                    sub_8x(v1_1[0], v1_0[0], v_eps),
                    sub_8x(v1_1[1], v1_0[1], v_eps),
                    sub_8x(v1_1[2], v1_0[2], v_eps),
                    sub_8x(v1_1[3], v1_0[3], v_eps),
                    sub_8x(v1_1[4], v1_0[4], v_eps),
                ];
                acc_inf.mac(dv0, dv1, v_eps, v_2p32, v_one);
                if need_g1 {
                    acc1.mac(v0_1, v1_1, v_eps, v_2p32, v_one);
                }
                i += 8;
            }
            let f0 = acc0.finish(v_eps, v_2p32, v_p);
            let finf = acc_inf.finish(v_eps, v_2p32, v_p);
            for d in 0..5 {
                p0_tot[d] += f0[d];
                pinf_tot[d] += finf[d];
            }
            if need_g1 {
                let f1 = acc1.finish(v_eps, v_2p32, v_p);
                for d in 0..5 {
                    p1_tot[d] += f1[d];
                }
            }
            start = end;
        }
        if main_n < n {
            let (t0, t1, tinf) = super::extension::goldilocks_ext5_sum_prod_and_diff_pairs_scalar(
                &row0_flat[2 * main_n..2 * n],
                &row1_flat[2 * main_n..2 * n],
                need_g1,
            );
            for d in 0..5 {
                p0_tot[d] += t0[d];
                pinf_tot[d] += tinf[d];
                if need_g1 {
                    p1_tot[d] += t1[d];
                }
            }
        }
        (p0_tot, p1_tot, pinf_tot)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn load_ext_8quads_soa<const D: usize>(
    ptr: *const [Goldilocks; D],
) -> ([__m512i; D], [__m512i; D], [__m512i; D], [__m512i; D]) {
    unsafe {
        let mut b0 = [[0u64; 8]; D];
        let mut b1 = [[0u64; 8]; D];
        let mut b2 = [[0u64; 8]; D];
        let mut b3 = [[0u64; 8]; D];
        for lane in 0..8 {
            let e0 = *ptr.add(4 * lane);
            let e1 = *ptr.add(4 * lane + 1);
            let e2 = *ptr.add(4 * lane + 2);
            let e3 = *ptr.add(4 * lane + 3);
            for d in 0..D {
                b0[d][lane] = e0[d].0;
                b1[d][lane] = e1[d].0;
                b2[d][lane] = e2[d].0;
                b3[d][lane] = e3[d].0;
            }
        }
        (
            core::array::from_fn(|d| _mm512_loadu_si512(b0[d].as_ptr() as *const __m512i)),
            core::array::from_fn(|d| _mm512_loadu_si512(b1[d].as_ptr() as *const __m512i)),
            core::array::from_fn(|d| _mm512_loadu_si512(b2[d].as_ptr() as *const __m512i)),
            core::array::from_fn(|d| _mm512_loadu_si512(b3[d].as_ptr() as *const __m512i)),
        )
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn store_ext_8x_soa<const D: usize>(ptr: *mut [Goldilocks; D], v: [__m512i; D]) {
    unsafe {
        let mut buf = [[0u64; 8]; D];
        for d in 0..D {
            _mm512_storeu_si512(buf[d].as_mut_ptr() as *mut __m512i, v[d]);
        }
        for lane in 0..8 {
            let out = &mut *ptr.add(lane);
            for d in 0..D {
                out[d] = Goldilocks::new(buf[d][lane]);
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn ext_add_8x<const D: usize>(
    a: [__m512i; D],
    b: [__m512i; D],
    v_eps: __m512i,
) -> [__m512i; D] {
    unsafe { core::array::from_fn(|d| add_8x(a[d], b[d], v_eps)) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn ext_sub_8x<const D: usize>(
    a: [__m512i; D],
    b: [__m512i; D],
    v_eps: __m512i,
) -> [__m512i; D] {
    unsafe { core::array::from_fn(|d| sub_8x(a[d], b[d], v_eps)) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512dq,avx512vl")]
#[inline]
unsafe fn ext_mul_8x<const D: usize, const W: i64>(
    a: [__m512i; D],
    b: [__m512i; D],
    v_eps: __m512i,
    v_2p32: __m512i,
    v_one: __m512i,
    v_p: __m512i,
) -> [__m512i; D] {
    unsafe {
        let z = _mm512_setzero_si512();
        let mut u0 = [z; D];
        let mut u1 = [z; D];
        let mut u2 = [z; D];
        let mut w0 = [z; D];
        let mut w1 = [z; D];
        let mut w2 = [z; D];
        for i in 0..D {
            for j in 0..D {
                let s = i + j;
                if s < D {
                    mac_192_8x(&mut u0[s], &mut u1[s], &mut u2[s], a[i], b[j], v_eps, v_2p32, v_one);
                } else {
                    let k = s - D;
                    mac_192_8x(&mut w0[k], &mut w1[k], &mut w2[k], a[i], b[j], v_eps, v_2p32, v_one);
                }
            }
        }
        let v_w = _mm512_set1_epi64(W);
        core::array::from_fn(|d| {
            let lo = reduce192_8x(u0[d], u1[d], u2[d], v_eps, v_p);
            if d + 1 < D {
                let hi = reduce192_8x(w0[d], w1[d], w2[d], v_eps, v_p);
                let hi_w = mul_8x(hi, v_w, v_eps, v_2p32);
                add_8x(lo, hi_w, v_eps)
            } else {
                lo
            }
        })
    }
}

#[cfg(target_arch = "x86_64")]
macro_rules! define_ext_logup_and_fold_avx512 {
    (
        $d:expr, $w:expr, $acc_ty:ident, $load_8x:ident, $load_8pairs:ident,
        $leaf_r0:ident, $int_r0:ident, $leaf_proj:ident, $proj:ident, $fold_lin:ident,
        $fold_lin_ip:ident, $int_r0_parent:ident, $scaled_leaf:ident, $scaled_int:ident,
        $dot_s2:ident, $dot_qd:ident, $fold_rows:ident, $fold_quads_strided:ident, $tile_pairs:ident
    ) => {
        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $leaf_r0(
            tail_eq: &[[Goldilocks; $d]],
            qn: &[[Goldilocks; $d]],
        ) -> ([Goldilocks; $d], [Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let n = tail_eq.len().min(qn.len() / 4);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let mut acc_sp0 = $acc_ty::zero();
                let mut acc_sq0 = $acc_ty::zero();
                let mut acc_sqinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    let (q0_0, q1_0, q0_1, q1_1) = load_ext_8quads_soa::<$d>(qn.as_ptr().add(4 * i));
                    let qsum = ext_add_8x(q0_0, q1_0, v_eps);
                    acc_sp0.mac(w, qsum, v_eps, v_2p32, v_one);
                    let qprod = ext_mul_8x::<$d, $w>(q0_0, q1_0, v_eps, v_2p32, v_one, v_p);
                    acc_sq0.mac(w, qprod, v_eps, v_2p32, v_one);
                    let dq0 = ext_sub_8x(q0_1, q0_0, v_eps);
                    let dq1 = ext_sub_8x(q1_1, q1_0, v_eps);
                    let dqprod = ext_mul_8x::<$d, $w>(dq0, dq1, v_eps, v_2p32, v_one, v_p);
                    acc_sqinf.mac(w, dqprod, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut sp0 = acc_sp0.finish(v_eps, v_2p32, v_p);
                let mut sq0 = acc_sq0.finish(v_eps, v_2p32, v_p);
                let mut sqinf = acc_sqinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1, t2) = super::extension::goldilocks_ext_logup_leaf_r0_scalar::<$d, $w>(
                        &tail_eq[main_n..n],
                        &qn[4 * main_n..4 * n],
                    );
                    for d in 0..$d {
                        sp0[d] += t0[d];
                        sq0[d] += t1[d];
                        sqinf[d] += t2[d];
                    }
                }
                (sp0, sq0, sqinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $int_r0(
            tail_eq: &[[Goldilocks; $d]],
            pc: &[[Goldilocks; $d]],
            qc: &[[Goldilocks; $d]],
            batch_alpha: &[Goldilocks; $d],
        ) -> ([Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let n = tail_eq.len().min(pc.len() / 4).min(qc.len() / 4);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_alpha: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(batch_alpha[d].0 as i64));
                let mut acc_s0 = $acc_ty::zero();
                let mut acc_sinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    let (p0_0, p1_0, p0_1, p1_1) = load_ext_8quads_soa::<$d>(pc.as_ptr().add(4 * i));
                    let (q0_0, q1_0, q0_1, q1_1) = load_ext_8quads_soa::<$d>(qc.as_ptr().add(4 * i));
                    let aq1 = ext_mul_8x::<$d, $w>(v_alpha, q1_0, v_eps, v_2p32, v_one, v_p);
                    let p1_aq1 = ext_add_8x(p1_0, aq1, v_eps);
                    let term_a = ext_mul_8x::<$d, $w>(p0_0, q1_0, v_eps, v_2p32, v_one, v_p);
                    let term_b = ext_mul_8x::<$d, $w>(q0_0, p1_aq1, v_eps, v_2p32, v_one, v_p);
                    let t0 = ext_add_8x(term_a, term_b, v_eps);
                    acc_s0.mac(w, t0, v_eps, v_2p32, v_one);

                    let dp0 = ext_sub_8x(p0_1, p0_0, v_eps);
                    let dp1 = ext_sub_8x(p1_1, p1_0, v_eps);
                    let dq0 = ext_sub_8x(q0_1, q0_0, v_eps);
                    let dq1 = ext_sub_8x(q1_1, q1_0, v_eps);
                    let adq1 = ext_mul_8x::<$d, $w>(v_alpha, dq1, v_eps, v_2p32, v_one, v_p);
                    let dp1_adq1 = ext_add_8x(dp1, adq1, v_eps);
                    let it_a = ext_mul_8x::<$d, $w>(dp0, dq1, v_eps, v_2p32, v_one, v_p);
                    let it_b = ext_mul_8x::<$d, $w>(dq0, dp1_adq1, v_eps, v_2p32, v_one, v_p);
                    let tinf = ext_add_8x(it_a, it_b, v_eps);
                    acc_sinf.mac(w, tinf, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut s0 = acc_s0.finish(v_eps, v_2p32, v_p);
                let mut sinf = acc_sinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1) = super::extension::goldilocks_ext_logup_int_r0_scalar::<$d, $w>(
                        &tail_eq[main_n..n],
                        &pc[4 * main_n..4 * n],
                        &qc[4 * main_n..4 * n],
                        batch_alpha,
                    );
                    for d in 0..$d {
                        s0[d] += t0[d];
                        sinf[d] += t1[d];
                    }
                }
                (s0, sinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $leaf_proj(
            tail_eq: &[[Goldilocks; $d]],
            q0: &[[Goldilocks; $d]],
            q1: &[[Goldilocks; $d]],
        ) -> ([Goldilocks; $d], [Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let n = tail_eq.len().min(q0.len() / 2).min(q1.len() / 2);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let mut acc_sp0 = $acc_ty::zero();
                let mut acc_sq0 = $acc_ty::zero();
                let mut acc_sqinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    let (q0_0, dq0) = $load_8pairs(q0.as_ptr().add(2 * i));
                    let (q1_0, dq1) = $load_8pairs(q1.as_ptr().add(2 * i));
                    let qsum = ext_add_8x(q0_0, q1_0, v_eps);
                    acc_sp0.mac(w, qsum, v_eps, v_2p32, v_one);
                    let qprod = ext_mul_8x::<$d, $w>(q0_0, q1_0, v_eps, v_2p32, v_one, v_p);
                    acc_sq0.mac(w, qprod, v_eps, v_2p32, v_one);
                    let dqprod = ext_mul_8x::<$d, $w>(dq0, dq1, v_eps, v_2p32, v_one, v_p);
                    acc_sqinf.mac(w, dqprod, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut sp0 = acc_sp0.finish(v_eps, v_2p32, v_p);
                let mut sq0 = acc_sq0.finish(v_eps, v_2p32, v_p);
                let mut sqinf = acc_sqinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1, t2) =
                        super::extension::goldilocks_ext_logup_leaf_proj_scalar::<$d, $w>(
                            &tail_eq[main_n..n],
                            &q0[2 * main_n..2 * n],
                            &q1[2 * main_n..2 * n],
                        );
                    for d in 0..$d {
                        sp0[d] += t0[d];
                        sq0[d] += t1[d];
                        sqinf[d] += t2[d];
                    }
                }
                (sp0, sq0, sqinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $proj(
            tail_eq: &[[Goldilocks; $d]],
            p0: &[[Goldilocks; $d]],
            p1: &[[Goldilocks; $d]],
            q0: &[[Goldilocks; $d]],
            q1: &[[Goldilocks; $d]],
            batch_alpha: &[Goldilocks; $d],
        ) -> ([Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let n = tail_eq
                    .len()
                    .min(p0.len() / 2)
                    .min(p1.len() / 2)
                    .min(q0.len() / 2)
                    .min(q1.len() / 2);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_alpha: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(batch_alpha[d].0 as i64));
                let mut acc_s0 = $acc_ty::zero();
                let mut acc_sinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    let (p0_0, dp0) = $load_8pairs(p0.as_ptr().add(2 * i));
                    let (p1_0, dp1) = $load_8pairs(p1.as_ptr().add(2 * i));
                    let (q0_0, dq0) = $load_8pairs(q0.as_ptr().add(2 * i));
                    let (q1_0, dq1) = $load_8pairs(q1.as_ptr().add(2 * i));

                    let aq1 = ext_mul_8x::<$d, $w>(v_alpha, q1_0, v_eps, v_2p32, v_one, v_p);
                    let p1_aq1 = ext_add_8x(p1_0, aq1, v_eps);
                    let term_a = ext_mul_8x::<$d, $w>(p0_0, q1_0, v_eps, v_2p32, v_one, v_p);
                    let term_b = ext_mul_8x::<$d, $w>(q0_0, p1_aq1, v_eps, v_2p32, v_one, v_p);
                    let t0 = ext_add_8x(term_a, term_b, v_eps);
                    acc_s0.mac(w, t0, v_eps, v_2p32, v_one);

                    let adq1 = ext_mul_8x::<$d, $w>(v_alpha, dq1, v_eps, v_2p32, v_one, v_p);
                    let dp1_adq1 = ext_add_8x(dp1, adq1, v_eps);
                    let it_a = ext_mul_8x::<$d, $w>(dp0, dq1, v_eps, v_2p32, v_one, v_p);
                    let it_b = ext_mul_8x::<$d, $w>(dq0, dp1_adq1, v_eps, v_2p32, v_one, v_p);
                    let tinf = ext_add_8x(it_a, it_b, v_eps);
                    acc_sinf.mac(w, tinf, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut s0 = acc_s0.finish(v_eps, v_2p32, v_p);
                let mut sinf = acc_sinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1) = super::extension::goldilocks_ext_logup_proj_scalar::<$d, $w>(
                        &tail_eq[main_n..n],
                        &p0[2 * main_n..2 * n],
                        &p1[2 * main_n..2 * n],
                        &q0[2 * main_n..2 * n],
                        &q1[2 * main_n..2 * n],
                        batch_alpha,
                    );
                    for d in 0..$d {
                        s0[d] += t0[d];
                        sinf[d] += t1[d];
                    }
                }
                (s0, sinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $fold_lin(
            dst: &mut [[Goldilocks; $d]],
            src: &[[Goldilocks; $d]],
            alpha: &[Goldilocks; $d],
        ) {
            unsafe {
                let n = dst.len().min(src.len() / 2);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_alpha: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(alpha[d].0 as i64));
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let (a0, a1) = $load_8pairs(src.as_ptr().add(2 * i));
                    let diff = ext_sub_8x(a1, a0, v_eps);
                    let prod = ext_mul_8x::<$d, $w>(v_alpha, diff, v_eps, v_2p32, v_one, v_p);
                    let out = ext_add_8x(a0, prod, v_eps);
                    let out_canon: [__m512i; $d] =
                        core::array::from_fn(|d| canon_8x(out[d], v_p, v_eps));
                    store_ext_8x_soa::<$d>(dst.as_mut_ptr().add(i), out_canon);
                    i += 8;
                }
                if main_n < n {
                    super::extension::goldilocks_ext_fold_pairs_linear_scalar::<$d, $w>(
                        &mut dst[main_n..n],
                        &src[2 * main_n..2 * n],
                        alpha,
                    );
                }
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $fold_lin_ip(
            buf: &mut [[Goldilocks; $d]],
            len: usize,
            alpha: &[Goldilocks; $d],
        ) {
            unsafe {
                let n = len.min(buf.len() / 2);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_alpha: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(alpha[d].0 as i64));
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let (a0, a1) = $load_8pairs(buf.as_ptr().add(2 * i));
                    let diff = ext_sub_8x(a1, a0, v_eps);
                    let prod = ext_mul_8x::<$d, $w>(v_alpha, diff, v_eps, v_2p32, v_one, v_p);
                    let out = ext_add_8x(a0, prod, v_eps);
                    let out_canon: [__m512i; $d] =
                        core::array::from_fn(|d| canon_8x(out[d], v_p, v_eps));
                    store_ext_8x_soa::<$d>(buf.as_mut_ptr().add(i), out_canon);
                    i += 8;
                }
                if main_n < n {
                    super::extension::goldilocks_ext_fold_pairs_linear_inplace_scalar::<$d, $w>(
                        buf,
                        main_n,
                        n,
                        alpha,
                    );
                }
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $int_r0_parent(
            tail_eq: &[[Goldilocks; $d]],
            pp_v: &[[Goldilocks; $d]],
            pq_v: &[[Goldilocks; $d]],
            pc: &[[Goldilocks; $d]],
            qc: &[[Goldilocks; $d]],
            batch_alpha: &[Goldilocks; $d],
        ) -> ([Goldilocks; $d], [Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let n = tail_eq
                    .len()
                    .min(pp_v.len() / 2)
                    .min(pq_v.len() / 2)
                    .min(pc.len() / 4)
                    .min(qc.len() / 4);
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_alpha: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(batch_alpha[d].0 as i64));
                let mut acc_sp0 = $acc_ty::zero();
                let mut acc_sq0 = $acc_ty::zero();
                let mut acc_sinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    let (pp_even, _) = $load_8pairs(pp_v.as_ptr().add(2 * i));
                    let (pq_even, _) = $load_8pairs(pq_v.as_ptr().add(2 * i));
                    acc_sp0.mac(w, pp_even, v_eps, v_2p32, v_one);
                    acc_sq0.mac(w, pq_even, v_eps, v_2p32, v_one);

                    let (p0_0, p1_0, p0_1, p1_1) = load_ext_8quads_soa::<$d>(pc.as_ptr().add(4 * i));
                    let (q0_0, q1_0, q0_1, q1_1) = load_ext_8quads_soa::<$d>(qc.as_ptr().add(4 * i));
                    let dp0 = ext_sub_8x(p0_1, p0_0, v_eps);
                    let dp1 = ext_sub_8x(p1_1, p1_0, v_eps);
                    let dq0 = ext_sub_8x(q0_1, q0_0, v_eps);
                    let dq1 = ext_sub_8x(q1_1, q1_0, v_eps);
                    let adq1 = ext_mul_8x::<$d, $w>(v_alpha, dq1, v_eps, v_2p32, v_one, v_p);
                    let dp1_adq1 = ext_add_8x(dp1, adq1, v_eps);
                    let it_a = ext_mul_8x::<$d, $w>(dp0, dq1, v_eps, v_2p32, v_one, v_p);
                    let it_b = ext_mul_8x::<$d, $w>(dq0, dp1_adq1, v_eps, v_2p32, v_one, v_p);
                    let tinf = ext_add_8x(it_a, it_b, v_eps);
                    acc_sinf.mac(w, tinf, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut sp0 = acc_sp0.finish(v_eps, v_2p32, v_p);
                let mut sq0 = acc_sq0.finish(v_eps, v_2p32, v_p);
                let mut sinf = acc_sinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1, t2) =
                        super::extension::goldilocks_ext_logup_int_r0_parent_scalar::<$d, $w>(
                            &tail_eq[main_n..n],
                            &pp_v[2 * main_n..2 * n],
                            &pq_v[2 * main_n..2 * n],
                            &pc[4 * main_n..4 * n],
                            &qc[4 * main_n..4 * n],
                            batch_alpha,
                        );
                    for d in 0..$d {
                        sp0[d] += t0[d];
                        sq0[d] += t1[d];
                        sinf[d] += t2[d];
                    }
                }
                (sp0, sq0, sinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $scaled_leaf(
            tail_eq: &[[Goldilocks; $d]],
            alpha_p: &[[Goldilocks; $d]],
            u0_vecs: &[&[[Goldilocks; $d]]],
            q1_vecs: &[&[[Goldilocks; $d]]],
        ) -> ([Goldilocks; $d], [Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let count = alpha_p.len().min(u0_vecs.len()).min(q1_vecs.len());
                let mut n = tail_eq.len();
                for ci in 0..count {
                    n = n.min(u0_vecs[ci].len() / 2).min(q1_vecs[ci].len() / 2);
                }
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_zero = _mm512_setzero_si512();
                let mut acc_s0_u = $acc_ty::zero();
                let mut acc_s0 = $acc_ty::zero();
                let mut acc_sinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let mut sum_u0 = [v_zero; $d];
                    let mut sum0 = [v_zero; $d];
                    let mut suminf = [v_zero; $d];
                    for ci in 0..count {
                        let ap: [__m512i; $d] =
                            core::array::from_fn(|d| _mm512_set1_epi64(alpha_p[ci][d].0 as i64));
                        let (u0_0, u0_1) = $load_8pairs(u0_vecs[ci].as_ptr().add(2 * i));
                        let (q1_0, q1_1) = $load_8pairs(q1_vecs[ci].as_ptr().add(2 * i));
                        let du0 = ext_sub_8x(u0_1, u0_0, v_eps);
                        let dq1 = ext_sub_8x(q1_1, q1_0, v_eps);
                        let ap_u0 = ext_add_8x(ap, u0_0, v_eps);
                        let t0 = ext_mul_8x::<$d, $w>(ap_u0, q1_0, v_eps, v_2p32, v_one, v_p);
                        let tinf = ext_mul_8x::<$d, $w>(du0, dq1, v_eps, v_2p32, v_one, v_p);
                        sum_u0 = ext_add_8x(sum_u0, u0_0, v_eps);
                        sum0 = ext_add_8x(sum0, t0, v_eps);
                        suminf = ext_add_8x(suminf, tinf, v_eps);
                    }
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    acc_s0_u.mac(w, sum_u0, v_eps, v_2p32, v_one);
                    acc_s0.mac(w, sum0, v_eps, v_2p32, v_one);
                    acc_sinf.mac(w, suminf, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut s0_u = acc_s0_u.finish(v_eps, v_2p32, v_p);
                let mut s0 = acc_s0.finish(v_eps, v_2p32, v_p);
                let mut sinf = acc_sinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1, t2) =
                        super::extension::goldilocks_ext_logup_scaled_leaf_scalar::<$d, $w>(
                            tail_eq,
                            alpha_p,
                            u0_vecs,
                            q1_vecs,
                            main_n,
                            n,
                        );
                    for d in 0..$d {
                        s0_u[d] += t0[d];
                        s0[d] += t1[d];
                        sinf[d] += t2[d];
                    }
                }
                (s0_u, s0, sinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $scaled_int(
            tail_eq: &[[Goldilocks; $d]],
            p0_vecs: &[&[[Goldilocks; $d]]],
            p1_vecs: &[&[[Goldilocks; $d]]],
            q0_vecs: &[&[[Goldilocks; $d]]],
            q1_vecs: &[&[[Goldilocks; $d]]],
        ) -> ([Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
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
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_zero = _mm512_setzero_si512();
                let mut acc_s0 = $acc_ty::zero();
                let mut acc_sinf = $acc_ty::zero();
                let main_n = n & !7;
                let mut i = 0usize;
                while i < main_n {
                    let mut sum0 = [v_zero; $d];
                    let mut suminf = [v_zero; $d];
                    for ci in 0..count {
                        let (p0_0, p0_1) = $load_8pairs(p0_vecs[ci].as_ptr().add(2 * i));
                        let (p1_0, p1_1) = $load_8pairs(p1_vecs[ci].as_ptr().add(2 * i));
                        let (q0_0, q0_1) = $load_8pairs(q0_vecs[ci].as_ptr().add(2 * i));
                        let (q1_0, q1_1) = $load_8pairs(q1_vecs[ci].as_ptr().add(2 * i));
                        let dp0 = ext_sub_8x(p0_1, p0_0, v_eps);
                        let dp1 = ext_sub_8x(p1_1, p1_0, v_eps);
                        let dq0 = ext_sub_8x(q0_1, q0_0, v_eps);
                        let dq1 = ext_sub_8x(q1_1, q1_0, v_eps);
                        let t0_a = ext_mul_8x::<$d, $w>(p0_0, q1_0, v_eps, v_2p32, v_one, v_p);
                        let t0_b = ext_mul_8x::<$d, $w>(q0_0, p1_0, v_eps, v_2p32, v_one, v_p);
                        let t0 = ext_add_8x(t0_a, t0_b, v_eps);
                        let ti_a = ext_mul_8x::<$d, $w>(dp0, dq1, v_eps, v_2p32, v_one, v_p);
                        let ti_b = ext_mul_8x::<$d, $w>(dq0, dp1, v_eps, v_2p32, v_one, v_p);
                        let tinf = ext_add_8x(ti_a, ti_b, v_eps);
                        sum0 = ext_add_8x(sum0, t0, v_eps);
                        suminf = ext_add_8x(suminf, tinf, v_eps);
                    }
                    let w = $load_8x(tail_eq.as_ptr().add(i));
                    acc_s0.mac(w, sum0, v_eps, v_2p32, v_one);
                    acc_sinf.mac(w, suminf, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut s0 = acc_s0.finish(v_eps, v_2p32, v_p);
                let mut sinf = acc_sinf.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let (t0, t1) =
                        super::extension::goldilocks_ext_logup_scaled_interior_scalar::<$d, $w>(
                            tail_eq,
                            p0_vecs,
                            p1_vecs,
                            q0_vecs,
                            q1_vecs,
                            main_n,
                            n,
                        );
                    for d in 0..$d {
                        s0[d] += t0[d];
                        sinf[d] += t1[d];
                    }
                }
                (s0, sinf)
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $dot_s2(
            a: &[[Goldilocks; $d]],
            b: &[[Goldilocks; $d]],
        ) -> [Goldilocks; $d] {
            unsafe {
                let n_total = a.len().min(b.len().div_ceil(2));
                let n_pairs = a.len().min(b.len() / 2);
                let main_n = n_pairs & !7;
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let mut acc = $acc_ty::zero();
                let mut i = 0usize;
                while i < main_n {
                    let va = $load_8x(a.as_ptr().add(i));
                    let (vb_even, _) = $load_8pairs(b.as_ptr().add(2 * i));
                    acc.mac(va, vb_even, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut total = acc.finish(v_eps, v_2p32, v_p);
                if main_n < n_total {
                    let tail = super::extension::goldilocks_ext_dot_stride2_scalar::<$d, $w>(
                        &a[main_n..n_total],
                        &b[2 * main_n..],
                    );
                    for d in 0..$d {
                        total[d] += tail[d];
                    }
                }
                total
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $dot_qd(
            w: &[[Goldilocks; $d]],
            cv: &[[Goldilocks; $d]],
        ) -> [Goldilocks; $d] {
            unsafe {
                let n = w.len().min(cv.len() / 4);
                let main_n = n & !7;
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let mut acc = $acc_ty::zero();
                let mut i = 0usize;
                while i < main_n {
                    let vw = $load_8x(w.as_ptr().add(i));
                    let (c0, c1, c2, c3) = load_ext_8quads_soa::<$d>(cv.as_ptr().add(4 * i));
                    let dv0 = ext_sub_8x(c2, c0, v_eps);
                    let dv1 = ext_sub_8x(c3, c1, v_eps);
                    let prod = ext_mul_8x::<$d, $w>(dv0, dv1, v_eps, v_2p32, v_one, v_p);
                    acc.mac(vw, prod, v_eps, v_2p32, v_one);
                    i += 8;
                }
                let mut total = acc.finish(v_eps, v_2p32, v_p);
                if main_n < n {
                    let tail = super::extension::goldilocks_ext_dot_quad_diff_scalar::<$d, $w>(
                        &w[main_n..n],
                        &cv[4 * main_n..4 * n],
                    );
                    for d in 0..$d {
                        total[d] += tail[d];
                    }
                }
                total
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $fold_rows(
            dst: &mut [[Goldilocks; $d]],
            row0: &[[Goldilocks; $d]],
            row1: &[[Goldilocks; $d]],
            alpha: &[Goldilocks; $d],
        ) {
            unsafe {
                let n = dst.len().min(row0.len()).min(row1.len());
                let main_n = n & !7;
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_alpha: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(alpha[d].0 as i64));
                let mut i = 0usize;
                while i < main_n {
                    let a0 = $load_8x(row0.as_ptr().add(i));
                    let a1 = $load_8x(row1.as_ptr().add(i));
                    let diff = ext_sub_8x(a1, a0, v_eps);
                    let prod = ext_mul_8x::<$d, $w>(v_alpha, diff, v_eps, v_2p32, v_one, v_p);
                    let out = ext_add_8x(a0, prod, v_eps);
                    let out_canon: [__m512i; $d] =
                        core::array::from_fn(|d| canon_8x(out[d], v_p, v_eps));
                    store_ext_8x_soa::<$d>(dst.as_mut_ptr().add(i), out_canon);
                    i += 8;
                }
                if main_n < n {
                    super::extension::goldilocks_ext_fold_rows_linear_scalar::<$d, $w>(
                        &mut dst[main_n..n],
                        &row0[main_n..n],
                        &row1[main_n..n],
                        alpha,
                    );
                }
            }
        }

        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $fold_quads_strided(
            dst_flat: &mut [[Goldilocks; $d]],
            src: &[[Goldilocks; $d]],
            stride: usize,
            col_off: usize,
            a_scale: &[Goldilocks; $d],
            rho: &[Goldilocks; $d],
        ) {
            unsafe {
                let dst_pairs = dst_flat.len() / 2;
                if stride == 0 || col_off >= stride {
                    return;
                }
                let n = (src.len() / 4).min((dst_pairs - col_off).div_ceil(stride));
                let main_n = n & !7;
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_scale: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(a_scale[d].0 as i64));
                let v_rho: [__m512i; $d] =
                    core::array::from_fn(|d| _mm512_set1_epi64(rho[d].0 as i64));
                let mut i = 0usize;
                while i < main_n {
                    let (a0, b0, a1, b1) = load_ext_8quads_soa::<$d>(src.as_ptr().add(4 * i));
                    let da = ext_sub_8x(a1, a0, v_eps);
                    let fa = ext_add_8x(
                        a0,
                        ext_mul_8x::<$d, $w>(v_rho, da, v_eps, v_2p32, v_one, v_p),
                        v_eps,
                    );
                    let out_a = ext_mul_8x::<$d, $w>(v_scale, fa, v_eps, v_2p32, v_one, v_p);
                    let db = ext_sub_8x(b1, b0, v_eps);
                    let out_b = ext_add_8x(
                        b0,
                        ext_mul_8x::<$d, $w>(v_rho, db, v_eps, v_2p32, v_one, v_p),
                        v_eps,
                    );
                    let mut tmp_a = [[0u64; 8]; $d];
                    let mut tmp_b = [[0u64; 8]; $d];
                    for d in 0..$d {
                        _mm512_storeu_si512(
                            tmp_a[d].as_mut_ptr() as *mut __m512i,
                            canon_8x(out_a[d], v_p, v_eps),
                        );
                        _mm512_storeu_si512(
                            tmp_b[d].as_mut_ptr() as *mut __m512i,
                            canon_8x(out_b[d], v_p, v_eps),
                        );
                    }
                    for lane in 0..8 {
                        let pair_idx = (i + lane) * stride + col_off;
                        let dst_a = dst_flat.as_mut_ptr().add(2 * pair_idx);
                        let dst_b = dst_flat.as_mut_ptr().add(2 * pair_idx + 1);
                        for d in 0..$d {
                            (*dst_a)[d] = Goldilocks::new(tmp_a[d][lane]);
                            (*dst_b)[d] = Goldilocks::new(tmp_b[d][lane]);
                        }
                    }
                    i += 8;
                }
                if main_n < n {
                    super::extension::goldilocks_ext_mult_gkr_fold_quads_strided_scalar::<$d, $w>(
                        dst_flat,
                        src,
                        stride,
                        col_off,
                        a_scale,
                        rho,
                        main_n,
                        n,
                    );
                }
            }
        }

        /// 8-wide `b`-vectorized Mult-GKR `sumcheck_tile_pairs` (`!need_g1`):
        /// processes 8 `b` rows simultaneously across all `ci in 0..count` with ZERO `count` tail
        /// and only ONE `ExtAcc192x8::finish()` per tile instead of `2 * num_b`!
        #[target_feature(enable = "avx512f,avx512dq,avx512vl")]
        pub unsafe fn $tile_pairs(
            weights: &[[Goldilocks; $d]],
            pairs_flat: &[[Goldilocks; $d]],
            count: usize,
        ) -> ([Goldilocks; $d], [Goldilocks; $d]) {
            unsafe {
                let row_stride = 2 * count;
                if row_stride == 0 {
                    return ([Goldilocks::new(0); $d], [Goldilocks::new(0); $d]);
                }
                let num_b = weights.len().min(pairs_flat.len() / (2 * row_stride));
                let main_b = num_b & !7;
                let v_eps = _mm512_set1_epi64(EPSILON as i64);
                let v_2p32 = _mm512_set1_epi64(1i64 << 32);
                let v_one = _mm512_set1_epi64(1);
                let v_p = _mm512_set1_epi64(GOLDILOCKS_P as i64);
                let v_zero = _mm512_setzero_si512();
                let b_u64_stride = (2 * row_stride * $d) as i64;
                let idx = _mm512_set_epi64(
                    7 * b_u64_stride,
                    6 * b_u64_stride,
                    5 * b_u64_stride,
                    4 * b_u64_stride,
                    3 * b_u64_stride,
                    2 * b_u64_stride,
                    b_u64_stride,
                    0,
                );
                let mut s0_acc = $acc_ty::zero();
                let mut sinf_acc = $acc_ty::zero();
                let mut b = 0usize;
                while b < main_b {
                    let base = pairs_flat.as_ptr().add(2 * b * row_stride) as *const i64;
                    let mut p0_sum = [v_zero; $d];
                    let mut pinf_sum = [v_zero; $d];
                    for ci in 0..count {
                        let off0 = (2 * ci * $d) as usize;
                        let off1 = ((row_stride + 2 * ci) * $d) as usize;
                        let p_v0_0 = base.add(off0);
                        let p_v1_0 = base.add(off0 + $d);
                        let p_v0_1 = base.add(off1);
                        let p_v1_1 = base.add(off1 + $d);
                        let v0_0: [__m512i; $d] =
                            core::array::from_fn(|d| _mm512_i64gather_epi64::<8>(idx, p_v0_0.add(d)));
                        let v1_0: [__m512i; $d] =
                            core::array::from_fn(|d| _mm512_i64gather_epi64::<8>(idx, p_v1_0.add(d)));
                        let v0_1: [__m512i; $d] =
                            core::array::from_fn(|d| _mm512_i64gather_epi64::<8>(idx, p_v0_1.add(d)));
                        let v1_1: [__m512i; $d] =
                            core::array::from_fn(|d| _mm512_i64gather_epi64::<8>(idx, p_v1_1.add(d)));
                        let dv0 = ext_sub_8x(v0_1, v0_0, v_eps);
                        let dv1 = ext_sub_8x(v1_1, v1_0, v_eps);
                        let prod0 = ext_mul_8x::<$d, $w>(v0_0, v1_0, v_eps, v_2p32, v_one, v_p);
                        let prodinf = ext_mul_8x::<$d, $w>(dv0, dv1, v_eps, v_2p32, v_one, v_p);
                        p0_sum = ext_add_8x(p0_sum, prod0, v_eps);
                        pinf_sum = ext_add_8x(pinf_sum, prodinf, v_eps);
                    }
                    let w = $load_8x(weights.as_ptr().add(b));
                    s0_acc.mac(w, p0_sum, v_eps, v_2p32, v_one);
                    sinf_acc.mac(w, pinf_sum, v_eps, v_2p32, v_one);
                    b += 8;
                }
                let mut s0 = s0_acc.finish(v_eps, v_2p32, v_p);
                let mut sinf = sinf_acc.finish(v_eps, v_2p32, v_p);
                if main_b < num_b {
                    let (t0, _, tinf) = super::extension::goldilocks_ext_sumcheck_tile_pairs_scalar::<$d, $w>(
                        &weights[main_b..num_b],
                        &pairs_flat[2 * main_b * row_stride..2 * num_b * row_stride],
                        count,
                    );
                    for d in 0..$d {
                        s0[d] += t0[d];
                        sinf[d] += tinf[d];
                    }
                }
                (s0, sinf)
            }
        }
    };
}

#[cfg(target_arch = "x86_64")]
define_ext_logup_and_fold_avx512!(
    3,
    7,
    Ext3Acc192x8,
    load_ext3_8x_soa,
    load_ext3_8pairs_soa,
    ext3_logup_gkr_leaf_round0_avx512,
    ext3_logup_gkr_internal_round0_avx512,
    ext3_logup_gkr_leaf_projective_avx512,
    ext3_logup_gkr_projective_avx512,
    ext3_fold_pairs_linear_avx512,
    ext3_fold_pairs_linear_inplace_avx512,
    ext3_logup_gkr_int_r0_parent_avx512,
    ext3_logup_gkr_scaled_leaf_avx512,
    ext3_logup_gkr_scaled_interior_avx512,
    ext3_dot_stride2_avx512,
    ext3_dot_quad_diff_avx512,
    ext3_fold_rows_linear_avx512,
    ext3_mult_gkr_fold_quads_strided_avx512,
    ext3_sumcheck_tile_pairs_avx512
);

#[cfg(target_arch = "x86_64")]
define_ext_logup_and_fold_avx512!(
    4,
    7,
    Ext4Acc192x8,
    load_ext4_8x_soa,
    load_ext4_8pairs_soa,
    ext4_logup_gkr_leaf_round0_avx512,
    ext4_logup_gkr_internal_round0_avx512,
    ext4_logup_gkr_leaf_projective_avx512,
    ext4_logup_gkr_projective_avx512,
    ext4_fold_pairs_linear_avx512,
    ext4_fold_pairs_linear_inplace_avx512,
    ext4_logup_gkr_int_r0_parent_avx512,
    ext4_logup_gkr_scaled_leaf_avx512,
    ext4_logup_gkr_scaled_interior_avx512,
    ext4_dot_stride2_avx512,
    ext4_dot_quad_diff_avx512,
    ext4_fold_rows_linear_avx512,
    ext4_mult_gkr_fold_quads_strided_avx512,
    ext4_sumcheck_tile_pairs_avx512
);

#[cfg(target_arch = "x86_64")]
define_ext_logup_and_fold_avx512!(
    5,
    3,
    Ext5Acc192x8,
    load_ext5_8x_soa,
    load_ext5_8pairs_soa,
    ext5_logup_gkr_leaf_round0_avx512,
    ext5_logup_gkr_internal_round0_avx512,
    ext5_logup_gkr_leaf_projective_avx512,
    ext5_logup_gkr_projective_avx512,
    ext5_fold_pairs_linear_avx512,
    ext5_fold_pairs_linear_inplace_avx512,
    ext5_logup_gkr_int_r0_parent_avx512,
    ext5_logup_gkr_scaled_leaf_avx512,
    ext5_logup_gkr_scaled_interior_avx512,
    ext5_dot_stride2_avx512,
    ext5_dot_quad_diff_avx512,
    ext5_fold_rows_linear_avx512,
    ext5_mult_gkr_fold_quads_strided_avx512,
    ext5_sumcheck_tile_pairs_avx512
);

#[cfg(target_arch = "x86_64")]
define_ext_logup_and_fold_avx512!(
    6,
    7,
    Ext6Acc192x8,
    load_ext6_8x_soa,
    load_ext6_8pairs_soa,
    ext6_logup_gkr_leaf_round0_avx512,
    ext6_logup_gkr_internal_round0_avx512,
    ext6_logup_gkr_leaf_projective_avx512,
    ext6_logup_gkr_projective_avx512,
    ext6_fold_pairs_linear_avx512,
    ext6_fold_pairs_linear_inplace_avx512,
    ext6_logup_gkr_int_r0_parent_avx512,
    ext6_logup_gkr_scaled_leaf_avx512,
    ext6_logup_gkr_scaled_interior_avx512,
    ext6_dot_stride2_avx512,
    ext6_dot_quad_diff_avx512,
    ext6_fold_rows_linear_avx512,
    ext6_mult_gkr_fold_quads_strided_avx512,
    ext6_sumcheck_tile_pairs_avx512
);

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::Field;

    #[test]
    fn avx512_goldilocks_slice_kernels_exact() {
        if !(std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512vl"))
        {
            return;
        }
        let edge_vals = [
            0u64,
            1,
            2,
            0xFFFF_FFFF,
            1u64 << 32,
            GOLDILOCKS_P - 2,
            GOLDILOCKS_P - 1,
            GOLDILOCKS_P,
            GOLDILOCKS_P + 1,
            u64::MAX - 1,
            u64::MAX,
        ];
        let mut seed = 0xdead_beef_cafe_babeu64;
        let mut next = |i: usize| -> Goldilocks {
            if i < edge_vals.len() {
                Goldilocks::new(edge_vals[i])
            } else {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                Goldilocks::new(seed)
            }
        };
        for len in [0usize, 1, 7, 8, 9, 15, 16, 33, 129] {
            let a: Vec<Goldilocks> = (0..len).map(|i| next(i)).collect();
            let b: Vec<Goldilocks> = (0..len).map(|i| next(i + 3)).collect();
            let scale = next(5);

            // 1. butterfly_add_sub
            let (mut l_simd, mut r_simd) = (a.clone(), b.clone());
            unsafe { butterfly_add_sub_inplace_avx512(&mut l_simd, &mut r_simd) };
            for i in 0..len {
                assert_eq!(l_simd[i], a[i] + b[i]);
                assert_eq!(r_simd[i], a[i] - b[i]);
            }

            // 2. add_scaled_slice
            let mut dst_simd = a.clone();
            unsafe { add_scaled_slice_avx512(&mut dst_simd, &b, scale) };
            for i in 0..len {
                assert_eq!(dst_simd[i], a[i] + scale * b[i]);
            }

            // 3. mul_geom_inplace
            let start = next(2);
            let step = next(6);
            let mut g_simd = a.clone();
            unsafe { mul_geom_inplace_avx512(&mut g_simd, start, step) };
            let mut p = start;
            for i in 0..len {
                assert_eq!(g_simd[i], a[i] * p);
                p *= step;
            }

            // 4. mul_slice_twiddle & sub_mul_slice_twiddle (stride 1 and stride 4)
            for stride in [1usize, 4] {
                let tw: Vec<Goldilocks> = (0..(len * stride + 1)).map(|i| next(i + 1)).collect();
                let mut m_simd = vec![Goldilocks::new(0); len];
                let mut sm_simd = vec![Goldilocks::new(0); len];
                unsafe {
                    mul_slice_twiddle_avx512(&mut m_simd, &a, &tw, stride);
                    sub_mul_slice_twiddle_avx512(&mut sm_simd, &a, &b, &tw, stride);
                }
                for i in 0..len {
                    assert_eq!(m_simd[i], a[i] * tw[i * stride]);
                    assert_eq!(sm_simd[i], (a[i] - b[i]) * tw[i * stride]);
                }
            }
        }
    }
}
