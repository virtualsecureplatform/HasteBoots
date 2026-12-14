//! 8-way AVX-512 multi-buffer BLAKE3-512 XOF for Merkle nodes and short messages.
//!
//! Computes 8 independent BLAKE3-512 (64-byte XOF) hashes simultaneously using
//! 256-bit YMM registers (8 × u32 lanes, AVX2/AVX-512VL) for single-chunk inputs (`<= 1024` bytes)
//! and 128-byte Merkle internal nodes (`left || right`, 2 compression calls total for 8 nodes!).
//! Bit-for-bit identical to `blake3::Hasher::finalize_xof()` with 64-byte output.

#![allow(unsafe_op_in_unsafe_fn)]

use std::arch::x86_64::*;

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const ROOT: u32 = 1 << 3;

const MSG_SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

#[inline(always)]
unsafe fn rotr32<const N: i32>(x: __m256i) -> __m256i {
    _mm256_ror_epi32::<N>(x)
}

#[inline(always)]
unsafe fn g_8x(
    v: &mut [__m256i; 16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    mx: __m256i,
    my: __m256i,
) {
    v[a] = _mm256_add_epi32(_mm256_add_epi32(v[a], v[b]), mx);
    v[d] = rotr32::<16>(_mm256_xor_si256(v[d], v[a]));
    v[c] = _mm256_add_epi32(v[c], v[d]);
    v[b] = rotr32::<12>(_mm256_xor_si256(v[b], v[c]));
    v[a] = _mm256_add_epi32(_mm256_add_epi32(v[a], v[b]), my);
    v[d] = rotr32::<8>(_mm256_xor_si256(v[d], v[a]));
    v[c] = _mm256_add_epi32(v[c], v[d]);
    v[b] = rotr32::<7>(_mm256_xor_si256(v[b], v[c]));
}

/// 8-way BLAKE3 compression function returning all 16 output words (for full 64-byte root XOF
/// or taking `out[0..8]` as the 8-word chaining value).
#[target_feature(enable = "avx512f,avx512vl,avx2")]
unsafe fn compress_8x(
    cv: &[__m256i; 8],
    block_words: &[__m256i; 16],
    block_len: u32,
    flags: u32,
) -> [__m256i; 16] {
    let mut v = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        _mm256_set1_epi32(IV[0] as i32),
        _mm256_set1_epi32(IV[1] as i32),
        _mm256_set1_epi32(IV[2] as i32),
        _mm256_set1_epi32(IV[3] as i32),
        _mm256_setzero_si256(), // counter_low = 0
        _mm256_setzero_si256(), // counter_high = 0
        _mm256_set1_epi32(block_len as i32),
        _mm256_set1_epi32(flags as i32),
    ];

    for sched in &MSG_SCHEDULE {
        g_8x(&mut v, 0, 4, 8, 12, block_words[sched[0]], block_words[sched[1]]);
        g_8x(&mut v, 1, 5, 9, 13, block_words[sched[2]], block_words[sched[3]]);
        g_8x(&mut v, 2, 6, 10, 14, block_words[sched[4]], block_words[sched[5]]);
        g_8x(&mut v, 3, 7, 11, 15, block_words[sched[6]], block_words[sched[7]]);

        g_8x(&mut v, 0, 5, 10, 15, block_words[sched[8]], block_words[sched[9]]);
        g_8x(&mut v, 1, 6, 11, 12, block_words[sched[10]], block_words[sched[11]]);
        g_8x(&mut v, 2, 7, 8, 13, block_words[sched[12]], block_words[sched[13]]);
        g_8x(&mut v, 3, 4, 9, 14, block_words[sched[14]], block_words[sched[15]]);
    }

    for i in 0..8 {
        v[i] = _mm256_xor_si256(v[i], v[i + 8]);
        v[i + 8] = _mm256_xor_si256(v[i + 8], cv[i]);
    }
    v
}

#[target_feature(enable = "avx512f,avx512vl,avx2")]
unsafe fn extract_8x64(out_words: &[__m256i; 16]) -> [[u8; 64]; 8] {
    let mut words = [[0u32; 16]; 8];
    for w in 0..16 {
        let mut tmp = [0u32; 8];
        _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, out_words[w]);
        for lane in 0..8 {
            words[lane][w] = tmp[lane];
        }
    }
    let mut out = [[0u8; 64]; 8];
    for lane in 0..8 {
        for w in 0..16 {
            out[lane][w * 4..(w + 1) * 4].copy_from_slice(&words[lane][w].to_le_bytes());
        }
    }
    out
}

/// Compute 8 independent BLAKE3-512 XOF hashes of 8 equal-length single-chunk messages (`len <= 1024`).
///
/// # Safety
/// Caller must ensure `avx512f`, `avx512vl`, and `avx2` are supported and `len <= 1024`.
#[target_feature(enable = "avx512f,avx512vl,avx2")]
pub unsafe fn blake3_512_single_chunk_8x(msgs: [&[u8]; 8]) -> [[u8; 64]; 8] {
    let len = msgs[0].len();
    debug_assert!(len <= 1024 && msgs.iter().all(|m| m.len() == len));

    let mut cv: [__m256i; 8] = std::array::from_fn(|i| _mm256_set1_epi32(IV[i] as i32));
    let mut offset = 0usize;
    let mut first = true;

    loop {
        let rem = len - offset;
        let is_last = rem <= 64;
        let block_len = rem.min(64);

        let mut block_words = [_mm256_setzero_si256(); 16];
        if block_len == 64 {
            for w in 0..16 {
                let mut lanes = [0u32; 8];
                let b_off = offset + w * 4;
                for lane in 0..8 {
                    lanes[lane] = u32::from_le_bytes(
                        msgs[lane][b_off..b_off + 4].try_into().unwrap_unchecked(),
                    );
                }
                block_words[w] = _mm256_loadu_si256(lanes.as_ptr() as *const __m256i);
            }
        } else {
            let mut blocks = [[0u8; 64]; 8];
            for lane in 0..8 {
                blocks[lane][..block_len].copy_from_slice(&msgs[lane][offset..offset + block_len]);
            }
            for w in 0..16 {
                let mut lanes = [0u32; 8];
                for lane in 0..8 {
                    lanes[lane] = u32::from_le_bytes(
                        blocks[lane][w * 4..(w + 1) * 4].try_into().unwrap_unchecked(),
                    );
                }
                block_words[w] = _mm256_loadu_si256(lanes.as_ptr() as *const __m256i);
            }
        }

        let mut flags = 0u32;
        if first {
            flags |= CHUNK_START;
            first = false;
        }
        if is_last {
            flags |= CHUNK_END | ROOT;
            let out = compress_8x(&cv, &block_words, block_len as u32, flags);
            return extract_8x64(&out);
        } else {
            let out = compress_8x(&cv, &block_words, 64, flags);
            for i in 0..8 {
                cv[i] = out[i];
            }
            offset += 64;
        }
    }
}

/// Fast path for 8 BLAKE3-512 Merkle internal nodes (`128` bytes = `left || right`).
///
/// # Safety
/// Caller must ensure `avx512f`, `avx512vl`, and `avx2` are supported.
#[target_feature(enable = "avx512f,avx512vl,avx2")]
pub unsafe fn blake3_512_merkle_node_8x(pairs: &[([u8; 64], [u8; 64]); 8]) -> [[u8; 64]; 8] {
    let iv: [__m256i; 8] = std::array::from_fn(|i| _mm256_set1_epi32(IV[i] as i32));

    let mut b0 = [_mm256_setzero_si256(); 16];
    let mut b1 = [_mm256_setzero_si256(); 16];
    for w in 0..16 {
        let mut l0 = [0u32; 8];
        let mut l1 = [0u32; 8];
        for lane in 0..8 {
            l0[lane] = u32::from_le_bytes(
                pairs[lane].0[w * 4..(w + 1) * 4].try_into().unwrap_unchecked(),
            );
            l1[lane] = u32::from_le_bytes(
                pairs[lane].1[w * 4..(w + 1) * 4].try_into().unwrap_unchecked(),
            );
        }
        b0[w] = _mm256_loadu_si256(l0.as_ptr() as *const __m256i);
        b1[w] = _mm256_loadu_si256(l1.as_ptr() as *const __m256i);
    }

    let mid = compress_8x(&iv, &b0, 64, CHUNK_START);
    let cv: [__m256i; 8] = std::array::from_fn(|i| mid[i]);
    let out = compress_8x(&cv, &b1, 64, CHUNK_END | ROOT);
    extract_8x64(&out)
}

/// Fast path for 8 domain-separated, position-tagged BLAKE3-512 Merkle internal nodes:
/// `left (64B) || right (64B) || 0x01 || level (1B) || node_idx (4B LE)` = 134 bytes
/// (3 single-chunk blocks in parallel across 8 lanes).
///
/// # Safety
/// Caller must ensure `avx512f`, `avx512vl`, and `avx2` are supported on the current CPU.
#[target_feature(enable = "avx512f,avx512vl,avx2")]
pub unsafe fn blake3_512_merkle_node_tagged_8x(
    level: u8,
    base_node_idx: u32,
    pairs: &[([u8; 64], [u8; 64]); 8],
) -> [[u8; 64]; 8] {
    let iv: [__m256i; 8] = std::array::from_fn(|i| _mm256_set1_epi32(IV[i] as i32));
    let mut bufs = [[0u8; 192]; 8];
    for lane in 0..8 {
        let idx = base_node_idx.wrapping_add(lane as u32);
        bufs[lane][0] = 0x01u8;
        bufs[lane][1] = level;
        bufs[lane][2..6].copy_from_slice(&idx.to_le_bytes());
        bufs[lane][6..70].copy_from_slice(&pairs[lane].0);
        bufs[lane][70..134].copy_from_slice(&pairs[lane].1);
    }
    let mut b0 = [_mm256_setzero_si256(); 16];
    let mut b1 = [_mm256_setzero_si256(); 16];
    let mut b2 = [_mm256_setzero_si256(); 16];
    for w in 0..16 {
        let mut l0 = [0u32; 8];
        let mut l1 = [0u32; 8];
        for lane in 0..8 {
            l0[lane] = u32::from_le_bytes(
                bufs[lane][w * 4..(w + 1) * 4].try_into().unwrap_unchecked(),
            );
            l1[lane] = u32::from_le_bytes(
                bufs[lane][64 + w * 4..64 + (w + 1) * 4].try_into().unwrap_unchecked(),
            );
        }
        b0[w] = _mm256_loadu_si256(l0.as_ptr() as *const __m256i);
        b1[w] = _mm256_loadu_si256(l1.as_ptr() as *const __m256i);
    }
    for w in 0..2 {
        let mut l2 = [0u32; 8];
        for lane in 0..8 {
            l2[lane] = u32::from_le_bytes(
                bufs[lane][128 + w * 4..128 + (w + 1) * 4].try_into().unwrap_unchecked(),
            );
        }
        b2[w] = _mm256_loadu_si256(l2.as_ptr() as *const __m256i);
    }

    let m0 = compress_8x(&iv, &b0, 64, CHUNK_START);
    let cv0: [__m256i; 8] = std::array::from_fn(|i| m0[i]);
    let m1 = compress_8x(&cv0, &b1, 64, 0);
    let cv1: [__m256i; 8] = std::array::from_fn(|i| m1[i]);
    let out = compress_8x(&cv1, &b2, 6, CHUNK_END | ROOT);
    extract_8x64(&out)
}
