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
const PARENT: u32 = 1 << 2;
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

/// 8-way BLAKE3 compression function with explicit 64-bit chunk counter.
#[target_feature(enable = "avx512f,avx512vl,avx2")]
unsafe fn compress_8x_counter(
    cv: &[__m256i; 8],
    block_words: &[__m256i; 16],
    counter: u64,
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
        _mm256_set1_epi32((counter as u32) as i32),
        _mm256_set1_epi32(((counter >> 32) as u32) as i32),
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

/// 8-way BLAKE3 compression function returning all 16 output words (counter = 0).
#[target_feature(enable = "avx512f,avx512vl,avx2")]
unsafe fn compress_8x(
    cv: &[__m256i; 8],
    block_words: &[__m256i; 16],
    block_len: u32,
    flags: u32,
) -> [__m256i; 16] {
    compress_8x_counter(cv, block_words, 0, block_len, flags)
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

/// Compact-stack 8-way incremental BLAKE3 streaming state (`290 bytes/leaf` at `STACK = 6`,
/// `546 bytes/leaf` at `STACK = 14` vs `1912 bytes/leaf` for `blake3::Hasher`), supporting
/// equal-length streaming updates across 8 independent leaves up to `2^STACK KiB` per leaf,
/// bit-for-bit identical to `blake3::Hasher` for both BLAKE3-256 and BLAKE3-512 XOF.
const DEFAULT_CV_STACK_CAP: usize = 14;

#[derive(Clone)]
pub struct Blake3Stream8x<const STACK: usize = DEFAULT_CV_STACK_CAP> {
    buf: [[u8; 64]; 8],
    chunk_cv: [[u32; 8]; 8],
    cv_stack: [[[u32; 8]; 8]; STACK],
    chunk_counter: u64,
    buf_len: u8,
    chunk_blocks: u8,
    cv_stack_len: u8,
}

impl<const STACK: usize> Blake3Stream8x<STACK> {
    #[inline]
    pub fn new() -> Self {
        Self {
            buf: [[0u8; 64]; 8],
            chunk_cv: [IV; 8],
            cv_stack: [[[0u32; 8]; 8]; STACK],
            chunk_counter: 0,
            buf_len: 0,
            chunk_blocks: 0,
            cv_stack_len: 0,
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    #[inline]
    unsafe fn load_cv_8x(src: &[[u32; 8]; 8]) -> [__m256i; 8] {
        let mut out = [_mm256_setzero_si256(); 8];
        for w in 0..8 {
            let mut lanes = [0u32; 8];
            for lane in 0..8 {
                lanes[lane] = src[lane][w];
            }
            out[w] = _mm256_loadu_si256(lanes.as_ptr() as *const __m256i);
        }
        out
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    #[inline]
    unsafe fn store_cv_8x(v: &[__m256i; 8], dst: &mut [[u32; 8]; 8]) {
        for w in 0..8 {
            let mut lanes = [0u32; 8];
            _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, v[w]);
            for lane in 0..8 {
                dst[lane][w] = lanes[lane];
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    #[inline]
    unsafe fn load_block_8x(buf: &[[u8; 64]; 8]) -> [__m256i; 16] {
        let mut bw = [_mm256_setzero_si256(); 16];
        for w in 0..16 {
            let mut lanes = [0u32; 8];
            let b_off = w * 4;
            for lane in 0..8 {
                lanes[lane] = u32::from_le_bytes(
                    buf[lane][b_off..b_off + 4].try_into().unwrap_unchecked(),
                );
            }
            bw[w] = _mm256_loadu_si256(lanes.as_ptr() as *const __m256i);
        }
        bw
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    #[inline]
    unsafe fn load_parent_block_8x(
        left: &[__m256i; 8],
        right: &[__m256i; 8],
    ) -> [__m256i; 16] {
        [
            left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
            right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
        ]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    unsafe fn flush_full_block(&mut self) {
        let cv_in = Self::load_cv_8x(&self.chunk_cv);
        let bw = Self::load_block_8x(&self.buf);
        if self.chunk_blocks == 15 {
            // Complete a full 1024-byte chunk (not root since more input bytes follow).
            let out = compress_8x_counter(&cv_in, &bw, self.chunk_counter, 64, CHUNK_END);
            let mut new_cv: [__m256i; 8] = std::array::from_fn(|i| out[i]);
            let iv: [__m256i; 8] = std::array::from_fn(|i| _mm256_set1_epi32(IV[i] as i32));
            let mut total_chunks = self.chunk_counter + 1;
            while (total_chunks & 1) == 0 {
                self.cv_stack_len -= 1;
                let left_cv = Self::load_cv_8x(&self.cv_stack[self.cv_stack_len as usize]);
                let pb = Self::load_parent_block_8x(&left_cv, &new_cv);
                let merged = compress_8x_counter(&iv, &pb, 0, 64, PARENT);
                new_cv = std::array::from_fn(|i| merged[i]);
                total_chunks >>= 1;
            }
            debug_assert!((self.cv_stack_len as usize) < STACK);
            Self::store_cv_8x(&new_cv, &mut self.cv_stack[self.cv_stack_len as usize]);
            self.cv_stack_len += 1;
            self.chunk_cv = [IV; 8];
            self.chunk_blocks = 0;
            self.chunk_counter += 1;
            self.buf_len = 0;
        } else {
            let flags = if self.chunk_blocks == 0 {
                CHUNK_START
            } else {
                0
            };
            let out = compress_8x_counter(&cv_in, &bw, self.chunk_counter, 64, flags);
            let next_cv: [__m256i; 8] = std::array::from_fn(|i| out[i]);
            Self::store_cv_8x(&next_cv, &mut self.chunk_cv);
            self.chunk_blocks += 1;
            self.buf_len = 0;
        }
    }

    /// Feed 8 equal-length byte slices into the 8 parallel BLAKE3 streams.
    ///
    /// # Safety
    /// Caller must ensure `avx512f`, `avx512vl`, and `avx2` are supported and all 8 slices
    /// have the same length.
    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    pub unsafe fn update_8x(&mut self, inputs: [&[u8]; 8]) {
        let len = inputs[0].len();
        debug_assert!(inputs.iter().all(|s| s.len() == len));
        let mut pos = 0usize;
        while pos < len {
            if self.buf_len == 64 {
                self.flush_full_block();
            }
            let space = 64 - (self.buf_len as usize);
            let take = space.min(len - pos);
            let dst_off = self.buf_len as usize;
            for lane in 0..8 {
                self.buf[lane][dst_off..dst_off + take]
                    .copy_from_slice(&inputs[lane][pos..pos + take]);
            }
            self.buf_len += take as u8;
            pos += take;
        }
    }

    /// Finalize all 8 parallel BLAKE3 streams into 64-byte XOF outputs (the first 32 bytes are
    /// exact BLAKE3-256 digests; all 64 bytes are exact BLAKE3-512 XOF digests).
    ///
    /// # Safety
    /// Caller must ensure `avx512f`, `avx512vl`, and `avx2` are supported.
    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    pub unsafe fn finalize_8x(mut self) -> [[u8; 64]; 8] {
        let blen = self.buf_len as usize;
        if blen < 64 {
            for lane in 0..8 {
                self.buf[lane][blen..64].fill(0);
            }
        }
        let mut flags = CHUNK_END;
        if self.chunk_blocks == 0 {
            flags |= CHUNK_START;
        }
        let cv_in = Self::load_cv_8x(&self.chunk_cv);
        let bw = Self::load_block_8x(&self.buf);
        if self.cv_stack_len == 0 {
            let out = compress_8x_counter(&cv_in, &bw, self.chunk_counter, blen as u32, flags | ROOT);
            return extract_8x64(&out);
        }
        let out_chunk = compress_8x_counter(&cv_in, &bw, self.chunk_counter, blen as u32, flags);
        let mut cur_cv: [__m256i; 8] = std::array::from_fn(|i| out_chunk[i]);
        let iv: [__m256i; 8] = std::array::from_fn(|i| _mm256_set1_epi32(IV[i] as i32));
        while self.cv_stack_len > 1 {
            self.cv_stack_len -= 1;
            let left_cv = Self::load_cv_8x(&self.cv_stack[self.cv_stack_len as usize]);
            let pb = Self::load_parent_block_8x(&left_cv, &cur_cv);
            let merged = compress_8x_counter(&iv, &pb, 0, 64, PARENT);
            cur_cv = std::array::from_fn(|i| merged[i]);
        }
        let left_cv = Self::load_cv_8x(&self.cv_stack[0]);
        let pb = Self::load_parent_block_8x(&left_cv, &cur_cv);
        let root_out = compress_8x_counter(&iv, &pb, 0, 64, PARENT | ROOT);
        extract_8x64(&root_out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blake3_stream_8x_matches_reference() {
        if !(std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx2"))
        {
            return;
        }
        for &msg_len in &[0usize, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 4096, 10000, 32768, 65536] {
            let msgs: Vec<Vec<u8>> = (0..8)
                .map(|lane| {
                    (0..msg_len)
                        .map(|i| ((i * 31 + lane * 17 + 5) & 0xFF) as u8)
                        .collect()
                })
                .collect();
            let mut st = Blake3Stream8x::<14>::new();
            let mut st6 = (msg_len <= 32768).then(Blake3Stream8x::<6>::new);
            // Feed in irregular chunk sizes (e.g. 19, 64, 137, rest) to exercise partial-block paths!
            let mut off = 0usize;
            for step in [19usize, 64, 137, 512, 1024, msg_len] {
                if off >= msg_len {
                    break;
                }
                let end = (off + step).min(msg_len);
                let refs: [&[u8]; 8] = std::array::from_fn(|l| &msgs[l][off..end]);
                unsafe { st.update_8x(refs) };
                if let Some(s) = st6.as_mut() {
                    unsafe { s.update_8x(refs) };
                }
                off = end;
            }
            let got = unsafe { st.finalize_8x() };
            let got6 = st6.map(|s| unsafe { s.finalize_8x() });
            for lane in 0..8 {
                let mut ref_h = blake3::Hasher::new();
                ref_h.update(&msgs[lane]);
                let mut exp64 = [0u8; 64];
                ref_h.finalize_xof().fill(&mut exp64);
                assert_eq!(got[lane], exp64, "BLAKE3-512 mismatch at len={msg_len}, lane={lane}");
                if let Some(g6) = &got6 {
                    assert_eq!(g6[lane], exp64, "BLAKE3-512 STACK=6 mismatch at len={msg_len}, lane={lane}");
                }
                let exp32: [u8; 32] = ref_h.finalize().into();
                assert_eq!(
                    &got[lane][..32],
                    &exp32[..],
                    "BLAKE3-256 mismatch at len={msg_len}, lane={lane}"
                );
            }
        }
    }
}
