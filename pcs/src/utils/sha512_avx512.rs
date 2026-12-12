#![allow(unsafe_op_in_unsafe_fn)]
//! 8-way multi-buffer FIPS 180-4 SHA-512 using AVX-512F (`__m512i`, `vprorq`, `vpternlogq`).
//!
//! Produces bit-for-bit identical digests to standard `sha2::Sha512` while hashing
//! 8 equal-length messages simultaneously in 64-bit SIMD lanes.

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
#[inline]
unsafe fn compress_block_8x(state: &mut [__m512i; 8], w: &mut [__m512i; 16]) {
    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    for r in 0..80 {
        let wt = if r < 16 {
            w[r]
        } else {
            let wm2 = w[(r - 2) & 15];
            let wm7 = w[(r - 7) & 15];
            let wm15 = w[(r - 15) & 15];
            let wm16 = w[r & 15];

            let s0 = _mm512_ternarylogic_epi64(
                _mm512_ror_epi64(wm15, 1),
                _mm512_ror_epi64(wm15, 8),
                _mm512_srli_epi64(wm15, 7),
                0x96,
            );
            let s1 = _mm512_ternarylogic_epi64(
                _mm512_ror_epi64(wm2, 19),
                _mm512_ror_epi64(wm2, 61),
                _mm512_srli_epi64(wm2, 6),
                0x96,
            );
            let next = _mm512_add_epi64(
                _mm512_add_epi64(wm16, s0),
                _mm512_add_epi64(wm7, s1),
            );
            w[r & 15] = next;
            next
        };

        let big_s1 = _mm512_ternarylogic_epi64(
            _mm512_ror_epi64(e, 14),
            _mm512_ror_epi64(e, 18),
            _mm512_ror_epi64(e, 41),
            0x96,
        );
        let ch = _mm512_ternarylogic_epi64(e, f, g, 0xca);
        let kt = _mm512_set1_epi64(K[r] as i64);
        let temp1 = _mm512_add_epi64(
            _mm512_add_epi64(_mm512_add_epi64(h, big_s1), ch),
            _mm512_add_epi64(kt, wt),
        );

        let big_s0 = _mm512_ternarylogic_epi64(
            _mm512_ror_epi64(a, 28),
            _mm512_ror_epi64(a, 34),
            _mm512_ror_epi64(a, 39),
            0x96,
        );
        let maj = _mm512_ternarylogic_epi64(a, b, c, 0xe8);
        let temp2 = _mm512_add_epi64(big_s0, maj);

        h = g;
        g = f;
        f = e;
        e = _mm512_add_epi64(d, temp1);
        d = c;
        c = b;
        b = a;
        a = _mm512_add_epi64(temp1, temp2);
    }

    state[0] = _mm512_add_epi64(state[0], a);
    state[1] = _mm512_add_epi64(state[1], b);
    state[2] = _mm512_add_epi64(state[2], c);
    state[3] = _mm512_add_epi64(state[3], d);
    state[4] = _mm512_add_epi64(state[4], e);
    state[5] = _mm512_add_epi64(state[5], f);
    state[6] = _mm512_add_epi64(state[6], g);
    state[7] = _mm512_add_epi64(state[7], h);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
#[inline]
unsafe fn bswap64_mask() -> __m512i {
    _mm512_set_epi8(
        56, 57, 58, 59, 60, 61, 62, 63, 48, 49, 50, 51, 52, 53, 54, 55,
        40, 41, 42, 43, 44, 45, 46, 47, 32, 33, 34, 35, 36, 37, 38, 39,
        24, 25, 26, 27, 28, 29, 30, 31, 16, 17, 18, 19, 20, 21, 22, 23,
        8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7,
    )
}

/// In-register 8x8 transpose of 64-bit words across 8 AVX-512 vectors (24 register instructions, zero stack traffic).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
#[inline]
unsafe fn transpose_8x8_u64(r: [__m512i; 8]) -> [__m512i; 8] {
    let t0 = _mm512_unpacklo_epi64(r[0], r[1]);
    let t1 = _mm512_unpackhi_epi64(r[0], r[1]);
    let t2 = _mm512_unpacklo_epi64(r[2], r[3]);
    let t3 = _mm512_unpackhi_epi64(r[2], r[3]);
    let t4 = _mm512_unpacklo_epi64(r[4], r[5]);
    let t5 = _mm512_unpackhi_epi64(r[4], r[5]);
    let t6 = _mm512_unpacklo_epi64(r[6], r[7]);
    let t7 = _mm512_unpackhi_epi64(r[6], r[7]);

    let u0 = _mm512_shuffle_i64x2(t0, t2, 0x44);
    let u2 = _mm512_shuffle_i64x2(t0, t2, 0xEE);
    let u4 = _mm512_shuffle_i64x2(t4, t6, 0x44);
    let u6 = _mm512_shuffle_i64x2(t4, t6, 0xEE);

    let u1 = _mm512_shuffle_i64x2(t1, t3, 0x44);
    let u3 = _mm512_shuffle_i64x2(t1, t3, 0xEE);
    let u5 = _mm512_shuffle_i64x2(t5, t7, 0x44);
    let u7 = _mm512_shuffle_i64x2(t5, t7, 0xEE);

    [
        _mm512_shuffle_i64x2(u0, u4, 0x88),
        _mm512_shuffle_i64x2(u1, u5, 0x88),
        _mm512_shuffle_i64x2(u0, u4, 0xDD),
        _mm512_shuffle_i64x2(u1, u5, 0xDD),
        _mm512_shuffle_i64x2(u2, u6, 0x88),
        _mm512_shuffle_i64x2(u3, u7, 0x88),
        _mm512_shuffle_i64x2(u2, u6, 0xDD),
        _mm512_shuffle_i64x2(u3, u7, 0xDD),
    ]
}

/// Compute 8 standard SHA-512 digests in parallel on AVX-512F+BW hardware using
/// register-only 8x8 SIMD transpose and byte-swap.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
pub unsafe fn sha512_8x_bw(inputs: [&[u8]; 8]) -> [[u8; 64]; 8] {
    let len = inputs[0].len();
    debug_assert!(inputs.iter().all(|s| s.len() == len));
    let bswap = bswap64_mask();

    let mut state = [
        _mm512_set1_epi64(IV[0] as i64),
        _mm512_set1_epi64(IV[1] as i64),
        _mm512_set1_epi64(IV[2] as i64),
        _mm512_set1_epi64(IV[3] as i64),
        _mm512_set1_epi64(IV[4] as i64),
        _mm512_set1_epi64(IV[5] as i64),
        _mm512_set1_epi64(IV[6] as i64),
        _mm512_set1_epi64(IV[7] as i64),
    ];

    let full_blocks = len / 128;
    let mut w = [_mm512_setzero_si512(); 16];

    for blk in 0..full_blocks {
        let off = blk * 128;
        let lo_raw: [__m512i; 8] = std::array::from_fn(|lane| {
            _mm512_shuffle_epi8(
                _mm512_loadu_si512(inputs[lane].as_ptr().add(off) as *const __m512i),
                bswap,
            )
        });
        let hi_raw: [__m512i; 8] = std::array::from_fn(|lane| {
            _mm512_shuffle_epi8(
                _mm512_loadu_si512(inputs[lane].as_ptr().add(off + 64) as *const __m512i),
                bswap,
            )
        });
        let lo_t = transpose_8x8_u64(lo_raw);
        let hi_t = transpose_8x8_u64(hi_raw);
        w[..8].copy_from_slice(&lo_t);
        w[8..16].copy_from_slice(&hi_t);
        compress_block_8x(&mut state, &mut w);
    }

    let rem = len - full_blocks * 128;
    let tail_off = full_blocks * 128;
    let bit_len = (len as u128) * 8;
    let bit_len_bytes = bit_len.to_be_bytes();
    let two_tail_blocks = rem >= 112;

    let mut pad0 = [[0u8; 128]; 8];
    for lane in 0..8 {
        if rem > 0 {
            pad0[lane][..rem].copy_from_slice(&inputs[lane][tail_off..]);
        }
        pad0[lane][rem] = 0x80;
        if !two_tail_blocks {
            pad0[lane][112..128].copy_from_slice(&bit_len_bytes);
        }
    }
    let lo_raw: [__m512i; 8] = std::array::from_fn(|lane| {
        _mm512_shuffle_epi8(
            _mm512_loadu_si512(pad0[lane].as_ptr() as *const __m512i),
            bswap,
        )
    });
    let hi_raw: [__m512i; 8] = std::array::from_fn(|lane| {
        _mm512_shuffle_epi8(
            _mm512_loadu_si512(pad0[lane].as_ptr().add(64) as *const __m512i),
            bswap,
        )
    });
    let lo_t = transpose_8x8_u64(lo_raw);
    let hi_t = transpose_8x8_u64(hi_raw);
    w[..8].copy_from_slice(&lo_t);
    w[8..16].copy_from_slice(&hi_t);
    compress_block_8x(&mut state, &mut w);

    if two_tail_blocks {
        for word_idx in 0..14 {
            w[word_idx] = _mm512_setzero_si512();
        }
        let hi_len = (bit_len >> 64) as u64;
        let lo_len = bit_len as u64;
        w[14] = _mm512_set1_epi64(hi_len as i64);
        w[15] = _mm512_set1_epi64(lo_len as i64);
        compress_block_8x(&mut state, &mut w);
    }

    let out_vecs = transpose_8x8_u64(state);
    let mut out = [[0u8; 64]; 8];
    for lane in 0..8 {
        let swapped = _mm512_shuffle_epi8(out_vecs[lane], bswap);
        _mm512_storeu_si512(out[lane].as_mut_ptr() as *mut __m512i, swapped);
    }
    out
}

/// Fast specialized 8-way SHA-512 for 128-byte Merkle internal nodes (`left || right`)
/// using register-only AVX-512F+BW transpose and byte-swap.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
pub unsafe fn sha512_merkle_node_8x_bw(pairs: &[([u8; 64], [u8; 64]); 8]) -> [[u8; 64]; 8] {
    let bswap = bswap64_mask();
    let mut state = [
        _mm512_set1_epi64(IV[0] as i64),
        _mm512_set1_epi64(IV[1] as i64),
        _mm512_set1_epi64(IV[2] as i64),
        _mm512_set1_epi64(IV[3] as i64),
        _mm512_set1_epi64(IV[4] as i64),
        _mm512_set1_epi64(IV[5] as i64),
        _mm512_set1_epi64(IV[6] as i64),
        _mm512_set1_epi64(IV[7] as i64),
    ];

    let lo_raw: [__m512i; 8] = std::array::from_fn(|lane| {
        _mm512_shuffle_epi8(
            _mm512_loadu_si512(pairs[lane].0.as_ptr() as *const __m512i),
            bswap,
        )
    });
    let hi_raw: [__m512i; 8] = std::array::from_fn(|lane| {
        _mm512_shuffle_epi8(
            _mm512_loadu_si512(pairs[lane].1.as_ptr() as *const __m512i),
            bswap,
        )
    });
    let lo_t = transpose_8x8_u64(lo_raw);
    let hi_t = transpose_8x8_u64(hi_raw);
    let mut w = [_mm512_setzero_si512(); 16];
    w[..8].copy_from_slice(&lo_t);
    w[8..16].copy_from_slice(&hi_t);
    compress_block_8x(&mut state, &mut w);

    w[0] = _mm512_set1_epi64(0x8000_0000_0000_0000u64 as i64);
    for word_idx in 1..15 {
        w[word_idx] = _mm512_setzero_si512();
    }
    w[15] = _mm512_set1_epi64(1024i64);
    compress_block_8x(&mut state, &mut w);

    let out_vecs = transpose_8x8_u64(state);
    let mut out = [[0u8; 64]; 8];
    for lane in 0..8 {
        let swapped = _mm512_shuffle_epi8(out_vecs[lane], bswap);
        _mm512_storeu_si512(out[lane].as_mut_ptr() as *mut __m512i, swapped);
    }
    out
}

/// Compute 8 standard SHA-512 digests in parallel on AVX-512F hardware.
/// All 8 inputs MUST have the exact same byte length.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
pub unsafe fn sha512_8x(inputs: [&[u8]; 8]) -> [[u8; 64]; 8] {
    if std::arch::is_x86_feature_detected!("avx512bw") {
        return sha512_8x_bw(inputs);
    }
    let len = inputs[0].len();
    debug_assert!(inputs.iter().all(|s| s.len() == len));

    let mut state = [
        _mm512_set1_epi64(IV[0] as i64),
        _mm512_set1_epi64(IV[1] as i64),
        _mm512_set1_epi64(IV[2] as i64),
        _mm512_set1_epi64(IV[3] as i64),
        _mm512_set1_epi64(IV[4] as i64),
        _mm512_set1_epi64(IV[5] as i64),
        _mm512_set1_epi64(IV[6] as i64),
        _mm512_set1_epi64(IV[7] as i64),
    ];

    let full_blocks = len / 128;
    let mut w = [_mm512_setzero_si512(); 16];

    for blk in 0..full_blocks {
        let off = blk * 128;
        for word_idx in 0..16 {
            let wo = off + word_idx * 8;
            let mut lanes = [0u64; 8];
            for lane in 0..8 {
                let ptr = inputs[lane].as_ptr().add(wo);
                lanes[lane] = u64::from_be(std::ptr::read_unaligned(ptr as *const u64));
            }
            w[word_idx] = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
        }
        compress_block_8x(&mut state, &mut w);
    }

    // Pad remaining `rem = len % 128` bytes into 1 or 2 final 128-byte blocks.
    let rem = len - full_blocks * 128;
    let tail_off = full_blocks * 128;
    let bit_len = (len as u128) * 8;
    let bit_len_bytes = bit_len.to_be_bytes();
    let two_tail_blocks = rem >= 112;

    let mut pad0 = [[0u8; 128]; 8];
    for lane in 0..8 {
        if rem > 0 {
            pad0[lane][..rem].copy_from_slice(&inputs[lane][tail_off..]);
        }
        pad0[lane][rem] = 0x80;
        if !two_tail_blocks {
            pad0[lane][112..128].copy_from_slice(&bit_len_bytes);
        }
    }
    for word_idx in 0..16 {
        let wo = word_idx * 8;
        let mut lanes = [0u64; 8];
        for lane in 0..8 {
            lanes[lane] = u64::from_be_bytes(pad0[lane][wo..wo + 8].try_into().unwrap());
        }
        w[word_idx] = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
    }
    compress_block_8x(&mut state, &mut w);

    if two_tail_blocks {
        for word_idx in 0..14 {
            w[word_idx] = _mm512_setzero_si512();
        }
        let hi_len = (bit_len >> 64) as u64;
        let lo_len = bit_len as u64;
        w[14] = _mm512_set1_epi64(hi_len as i64);
        w[15] = _mm512_set1_epi64(lo_len as i64);
        compress_block_8x(&mut state, &mut w);
    }

    let mut out = [[0u8; 64]; 8];
    for word_idx in 0..8 {
        let mut lanes = [0u64; 8];
        _mm512_storeu_si512(lanes.as_mut_ptr() as *mut __m512i, state[word_idx]);
        for lane in 0..8 {
            out[lane][word_idx * 8..word_idx * 8 + 8].copy_from_slice(&lanes[lane].to_be_bytes());
        }
    }
    out
}

/// Fast specialized 8-way SHA-512 for 128-byte Merkle internal nodes (`left || right`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
pub unsafe fn sha512_merkle_node_8x(pairs: &[([u8; 64], [u8; 64]); 8]) -> [[u8; 64]; 8] {
    if std::arch::is_x86_feature_detected!("avx512bw") {
        return sha512_merkle_node_8x_bw(pairs);
    }
    let mut state = [
        _mm512_set1_epi64(IV[0] as i64),
        _mm512_set1_epi64(IV[1] as i64),
        _mm512_set1_epi64(IV[2] as i64),
        _mm512_set1_epi64(IV[3] as i64),
        _mm512_set1_epi64(IV[4] as i64),
        _mm512_set1_epi64(IV[5] as i64),
        _mm512_set1_epi64(IV[6] as i64),
        _mm512_set1_epi64(IV[7] as i64),
    ];

    let mut w = [_mm512_setzero_si512(); 16];
    for word_idx in 0..8 {
        let wo = word_idx * 8;
        let mut lanes = [0u64; 8];
        for lane in 0..8 {
            let ptr = pairs[lane].0.as_ptr().add(wo);
            lanes[lane] = u64::from_be(std::ptr::read_unaligned(ptr as *const u64));
        }
        w[word_idx] = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
    }
    for word_idx in 0..8 {
        let wo = word_idx * 8;
        let mut lanes = [0u64; 8];
        for lane in 0..8 {
            let ptr = pairs[lane].1.as_ptr().add(wo);
            lanes[lane] = u64::from_be(std::ptr::read_unaligned(ptr as *const u64));
        }
        w[8 + word_idx] = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
    }
    compress_block_8x(&mut state, &mut w);

    // Block 1: 0x80 at byte 0, bit length = 1024 at word 15.
    w[0] = _mm512_set1_epi64(0x8000_0000_0000_0000u64 as i64);
    for word_idx in 1..15 {
        w[word_idx] = _mm512_setzero_si512();
    }
    w[15] = _mm512_set1_epi64(1024i64);
    compress_block_8x(&mut state, &mut w);

    let mut out = [[0u8; 64]; 8];
    for word_idx in 0..8 {
        let mut lanes = [0u64; 8];
        _mm512_storeu_si512(lanes.as_mut_ptr() as *mut __m512i, state[word_idx]);
        for lane in 0..8 {
            out[lane][word_idx * 8..word_idx * 8 + 8].copy_from_slice(&lanes[lane].to_be_bytes());
        }
    }
    out
}
