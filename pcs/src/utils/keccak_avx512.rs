//! 8-way AVX-512 multi-buffer Keccak-f[1600] SHAKE256-512.
//!
//! Computes 8 independent FIPS 202 SHAKE256-512 (64-byte XOF) digests simultaneously
//! in 512-bit ZMM registers (8 × u64 lanes). Bit-for-bit identical to `sha3::Shake256`.
//!
//! Uses `_mm512_ternarylogic_epi64` (`0x96` for 3-way XOR, `0xD2` for `a ^ (~b & c)`)
//! and `_mm512_rol_epi64` for single-instruction 64-bit rotations.

#![allow(unsafe_op_in_unsafe_fn)]

use std::arch::x86_64::*;

const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// SHAKE256 rate in bytes (`(1600 - 512) / 8 = 136`, i.e., 17 `u64` words).
const RATE_BYTES: usize = 136;
const RATE_WORDS: usize = 17;

#[inline(always)]
unsafe fn xor3(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}

#[inline(always)]
unsafe fn chi_lane(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
    // a ^ (~b & c): truth table for (a,b,c) -> 0xD2
    _mm512_ternarylogic_epi64::<0xD2>(a, b, c)
}

#[inline(always)]
unsafe fn rol64<const N: i32>(x: __m512i) -> __m512i {
    _mm512_rol_epi64::<N>(x)
}

/// 8-way Keccak-f[1600] permutation on 25 ZMM registers.
#[target_feature(enable = "avx512f")]
unsafe fn keccak_f1600_8x(a: &mut [__m512i; 25]) {
    for &rc in &RC {
        // Theta
        let c0 = xor3(xor3(a[0], a[5], a[10]), a[15], a[20]);
        let c1 = xor3(xor3(a[1], a[6], a[11]), a[16], a[21]);
        let c2 = xor3(xor3(a[2], a[7], a[12]), a[17], a[22]);
        let c3 = xor3(xor3(a[3], a[8], a[13]), a[18], a[23]);
        let c4 = xor3(xor3(a[4], a[9], a[14]), a[19], a[24]);

        let d0 = _mm512_xor_si512(c4, rol64::<1>(c1));
        let d1 = _mm512_xor_si512(c0, rol64::<1>(c2));
        let d2 = _mm512_xor_si512(c1, rol64::<1>(c3));
        let d3 = _mm512_xor_si512(c2, rol64::<1>(c4));
        let d4 = _mm512_xor_si512(c3, rol64::<1>(c0));

        // Rho + Pi fused
        let b0 = _mm512_xor_si512(a[0], d0);
        let b10 = rol64::<1>(_mm512_xor_si512(a[1], d1));
        let b20 = rol64::<62>(_mm512_xor_si512(a[2], d2));
        let b5 = rol64::<28>(_mm512_xor_si512(a[3], d3));
        let b15 = rol64::<27>(_mm512_xor_si512(a[4], d4));

        let b16 = rol64::<36>(_mm512_xor_si512(a[5], d0));
        let b1 = rol64::<44>(_mm512_xor_si512(a[6], d1));
        let b11 = rol64::<6>(_mm512_xor_si512(a[7], d2));
        let b21 = rol64::<55>(_mm512_xor_si512(a[8], d3));
        let b6 = rol64::<20>(_mm512_xor_si512(a[9], d4));

        let b7 = rol64::<3>(_mm512_xor_si512(a[10], d0));
        let b17 = rol64::<10>(_mm512_xor_si512(a[11], d1));
        let b2 = rol64::<43>(_mm512_xor_si512(a[12], d2));
        let b12 = rol64::<25>(_mm512_xor_si512(a[13], d3));
        let b22 = rol64::<39>(_mm512_xor_si512(a[14], d4));

        let b23 = rol64::<41>(_mm512_xor_si512(a[15], d0));
        let b8 = rol64::<45>(_mm512_xor_si512(a[16], d1));
        let b18 = rol64::<15>(_mm512_xor_si512(a[17], d2));
        let b3 = rol64::<21>(_mm512_xor_si512(a[18], d3));
        let b13 = rol64::<8>(_mm512_xor_si512(a[19], d4));

        let b14 = rol64::<18>(_mm512_xor_si512(a[20], d0));
        let b24 = rol64::<2>(_mm512_xor_si512(a[21], d1));
        let b9 = rol64::<61>(_mm512_xor_si512(a[22], d2));
        let b19 = rol64::<56>(_mm512_xor_si512(a[23], d3));
        let b4 = rol64::<14>(_mm512_xor_si512(a[24], d4));

        // Chi + Iota
        a[0] = _mm512_xor_si512(chi_lane(b0, b1, b2), _mm512_set1_epi64(rc as i64));
        a[1] = chi_lane(b1, b2, b3);
        a[2] = chi_lane(b2, b3, b4);
        a[3] = chi_lane(b3, b4, b0);
        a[4] = chi_lane(b4, b0, b1);

        a[5] = chi_lane(b5, b6, b7);
        a[6] = chi_lane(b6, b7, b8);
        a[7] = chi_lane(b7, b8, b9);
        a[8] = chi_lane(b8, b9, b5);
        a[9] = chi_lane(b9, b5, b6);

        a[10] = chi_lane(b10, b11, b12);
        a[11] = chi_lane(b11, b12, b13);
        a[12] = chi_lane(b12, b13, b14);
        a[13] = chi_lane(b13, b14, b10);
        a[14] = chi_lane(b14, b10, b11);

        a[15] = chi_lane(b15, b16, b17);
        a[16] = chi_lane(b16, b17, b18);
        a[17] = chi_lane(b17, b18, b19);
        a[18] = chi_lane(b18, b19, b15);
        a[19] = chi_lane(b19, b15, b16);

        a[20] = chi_lane(b20, b21, b22);
        a[21] = chi_lane(b21, b22, b23);
        a[22] = chi_lane(b22, b23, b24);
        a[23] = chi_lane(b23, b24, b20);
        a[24] = chi_lane(b24, b20, b21);
    }
}

/// Extract 64-byte (8 × u64) little-endian SHAKE256-512 outputs from the first 8 lanes of `state`.
#[target_feature(enable = "avx512f")]
unsafe fn extract_8x64(state: &[__m512i; 25]) -> [[u8; 64]; 8] {
    let mut words = [[0u64; 8]; 8];
    for w in 0..8 {
        let mut tmp = [0u64; 8];
        _mm512_storeu_si512(tmp.as_mut_ptr() as *mut __m512i, state[w]);
        for lane in 0..8 {
            words[lane][w] = tmp[lane];
        }
    }
    let mut out = [[0u8; 64]; 8];
    for lane in 0..8 {
        for w in 0..8 {
            out[lane][w * 8..(w + 1) * 8].copy_from_slice(&words[lane][w].to_le_bytes());
        }
    }
    out
}

/// Compute 8 independent SHAKE256-512 hashes of 8 equal-length messages in parallel.
///
/// # Safety
/// Caller must ensure `avx512f` is supported on the current CPU and all 8 slices have equal length.
#[target_feature(enable = "avx512f")]
pub unsafe fn shake256_8x(msgs: [&[u8]; 8]) -> [[u8; 64]; 8] {
    let len = msgs[0].len();
    debug_assert!(msgs.iter().all(|m| m.len() == len));

    let mut state = [_mm512_setzero_si512(); 25];
    let mut offset = 0usize;

    // Absorb full 136-byte rate blocks.
    while offset + RATE_BYTES <= len {
        for w in 0..RATE_WORDS {
            let b_off = offset + w * 8;
            let mut lanes = [0u64; 8];
            for lane in 0..8 {
                lanes[lane] = u64::from_le_bytes(
                    msgs[lane][b_off..b_off + 8].try_into().unwrap_unchecked(),
                );
            }
            let v = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
            state[w] = _mm512_xor_si512(state[w], v);
        }
        keccak_f1600_8x(&mut state);
        offset += RATE_BYTES;
    }

    // Final partial block with SHAKE256 domain separation `0x1F` and `0x80` pad bit.
    let rem = len - offset;
    let mut blocks = [[0u8; RATE_BYTES]; 8];
    for lane in 0..8 {
        blocks[lane][..rem].copy_from_slice(&msgs[lane][offset..]);
        blocks[lane][rem] ^= 0x1F;
        blocks[lane][RATE_BYTES - 1] ^= 0x80;
    }
    for w in 0..RATE_WORDS {
        let mut lanes = [0u64; 8];
        for lane in 0..8 {
            lanes[lane] = u64::from_le_bytes(
                blocks[lane][w * 8..(w + 1) * 8].try_into().unwrap_unchecked(),
            );
        }
        let v = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
        state[w] = _mm512_xor_si512(state[w], v);
    }
    keccak_f1600_8x(&mut state);

    extract_8x64(&state)
}

/// Fast path for 8 Merkle internal nodes: each input is 128 bytes (`left || right`),
/// which fits inside a SINGLE 136-byte SHAKE256 rate block (1 permutation total for 8 nodes!).
///
/// # Safety
/// Caller must ensure `avx512f` is supported on the current CPU.
#[target_feature(enable = "avx512f")]
pub unsafe fn shake256_merkle_node_8x(pairs: &[([u8; 64], [u8; 64]); 8]) -> [[u8; 64]; 8] {
    let mut state = [_mm512_setzero_si512(); 25];

    // Words 0..8 come from `left`, words 8..16 come from `right`.
    for w in 0..8 {
        let mut l_lanes = [0u64; 8];
        let mut r_lanes = [0u64; 8];
        for lane in 0..8 {
            l_lanes[lane] = u64::from_le_bytes(
                pairs[lane].0[w * 8..(w + 1) * 8].try_into().unwrap_unchecked(),
            );
            r_lanes[lane] = u64::from_le_bytes(
                pairs[lane].1[w * 8..(w + 1) * 8].try_into().unwrap_unchecked(),
            );
        }
        state[w] = _mm512_loadu_si512(l_lanes.as_ptr() as *const __m512i);
        state[w + 8] = _mm512_loadu_si512(r_lanes.as_ptr() as *const __m512i);
    }
    // Word 16 (bytes 128..136): byte 128 = 0x1F, byte 135 = 0x80 -> 0x8000_0000_0000_001F.
    state[16] = _mm512_set1_epi64(0x8000_0000_0000_001Fu64 as i64);

    keccak_f1600_8x(&mut state);
    extract_8x64(&state)
}

/// Fast path for 8 domain-separated, position-tagged Merkle internal nodes (`refs/2025-2166.pdf`
/// Thm 8.3): each input is 134 bytes with prefix tag (`0x01 || level || node_idx_u32_le || left || right`),
/// which fits inside a SINGLE 136-byte SHAKE256 rate block (1 permutation total for 8 nodes!)
/// and is strictly prefix-disjoint from all leaf encodings (`0x00` / ASCII tag-prefixed leaves).
///
/// # Safety
/// Caller must ensure `avx512f` is supported on the current CPU.
#[target_feature(enable = "avx512f")]
pub unsafe fn shake256_merkle_node_tagged_8x(
    level: u8,
    base_node_idx: u32,
    pairs: &[([u8; 64], [u8; 64]); 8],
) -> [[u8; 64]; 8] {
    let mut state = [_mm512_setzero_si512(); 25];
    let mut blocks = [[0u8; RATE_BYTES]; 8];
    for lane in 0..8 {
        let idx = base_node_idx.wrapping_add(lane as u32);
        blocks[lane][0] = 0x01u8;
        blocks[lane][1] = level;
        blocks[lane][2..6].copy_from_slice(&idx.to_le_bytes());
        blocks[lane][6..70].copy_from_slice(&pairs[lane].0);
        blocks[lane][70..134].copy_from_slice(&pairs[lane].1);
        blocks[lane][134] = 0x1Fu8;
        blocks[lane][135] = 0x80u8;
    }
    for w in 0..RATE_WORDS {
        let mut lanes = [0u64; 8];
        for lane in 0..8 {
            lanes[lane] = u64::from_le_bytes(
                blocks[lane][w * 8..(w + 1) * 8].try_into().unwrap_unchecked(),
            );
        }
        state[w] = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
    }

    keccak_f1600_8x(&mut state);
    extract_8x64(&state)
}

/// Compact 8-way AVX-512 streaming SHAKE256-512 state (~2.7 KiB per 8 parallel leaves = ~84 MiB
/// for 262,144 leaves), enabling row-batched LiftWHIR commits without materializing all 96 full
/// RS codewords (~768 MiB) in RAM simultaneously.
#[derive(Clone)]
pub struct Shake256Stream8x {
    state: [[u64; 8]; 25],
    rem: [[u8; RATE_BYTES]; 8],
    rem_len: usize,
}

impl Shake256Stream8x {
    /// Create a zero-initialized 8-way streaming SHAKE256-512 state.
    #[inline]
    pub fn new() -> Self {
        Self {
            state: [[0u64; 8]; 25],
            rem: [[0u8; RATE_BYTES]; 8],
            rem_len: 0,
        }
    }

    /// Absorb 8 equal-length byte chunks into the 8 parallel sponge states using AVX-512.
    ///
    /// # Safety
    /// Caller must ensure `avx512f` is supported and all 8 slices have equal length.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn update_8x(&mut self, chunks: [&[u8]; 8]) {
        let len = chunks[0].len();
        if len == 0 {
            return;
        }
        debug_assert!(chunks.iter().all(|c| c.len() == len));
        let mut offset = 0usize;
        let mut st = [_mm512_setzero_si512(); 25];
        let mut loaded = false;

        if self.rem_len > 0 {
            let need = RATE_BYTES - self.rem_len;
            if len < need {
                for lane in 0..8 {
                    self.rem[lane][self.rem_len..self.rem_len + len]
                        .copy_from_slice(chunks[lane]);
                }
                self.rem_len += len;
                return;
            }
            for lane in 0..8 {
                self.rem[lane][self.rem_len..RATE_BYTES]
                    .copy_from_slice(&chunks[lane][..need]);
            }
            for w in 0..25 {
                st[w] = _mm512_loadu_si512(self.state[w].as_ptr() as *const __m512i);
            }
            loaded = true;
            for w in 0..RATE_WORDS {
                let mut lanes = [0u64; 8];
                for lane in 0..8 {
                    lanes[lane] = u64::from_le_bytes(
                        self.rem[lane][w * 8..(w + 1) * 8]
                            .try_into()
                            .unwrap_unchecked(),
                    );
                }
                let v = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
                st[w] = _mm512_xor_si512(st[w], v);
            }
            keccak_f1600_8x(&mut st);
            self.rem_len = 0;
            offset = need;
        }

        if offset + RATE_BYTES <= len {
            if !loaded {
                for w in 0..25 {
                    st[w] = _mm512_loadu_si512(self.state[w].as_ptr() as *const __m512i);
                }
                loaded = true;
            }
            while offset + RATE_BYTES <= len {
                for w in 0..RATE_WORDS {
                    let b_off = offset + w * 8;
                    let mut lanes = [0u64; 8];
                    for lane in 0..8 {
                        lanes[lane] = u64::from_le_bytes(
                            chunks[lane][b_off..b_off + 8]
                                .try_into()
                                .unwrap_unchecked(),
                        );
                    }
                    let v = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
                    st[w] = _mm512_xor_si512(st[w], v);
                }
                keccak_f1600_8x(&mut st);
                offset += RATE_BYTES;
            }
        }

        if loaded {
            for w in 0..25 {
                _mm512_storeu_si512(self.state[w].as_mut_ptr() as *mut __m512i, st[w]);
            }
        }
        let tail = len - offset;
        if tail > 0 {
            for lane in 0..8 {
                self.rem[lane][..tail].copy_from_slice(&chunks[lane][offset..]);
            }
            self.rem_len = tail;
        }
    }

    /// Finalize all 8 parallel SHAKE256-512 lanes using AVX-512.
    ///
    /// # Safety
    /// Caller must ensure `avx512f` is supported.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn finalize_8x(mut self) -> [[u8; 64]; 8] {
        let mut st = [_mm512_setzero_si512(); 25];
        for w in 0..25 {
            st[w] = _mm512_loadu_si512(self.state[w].as_ptr() as *const __m512i);
        }
        for lane in 0..8 {
            self.rem[lane][self.rem_len..RATE_BYTES].fill(0);
            self.rem[lane][self.rem_len] ^= 0x1F;
            self.rem[lane][RATE_BYTES - 1] ^= 0x80;
        }
        for w in 0..RATE_WORDS {
            let mut lanes = [0u64; 8];
            for lane in 0..8 {
                lanes[lane] = u64::from_le_bytes(
                    self.rem[lane][w * 8..(w + 1) * 8]
                        .try_into()
                        .unwrap_unchecked(),
                );
            }
            let v = _mm512_loadu_si512(lanes.as_ptr() as *const __m512i);
            st[w] = _mm512_xor_si512(st[w], v);
        }
        keccak_f1600_8x(&mut st);
        extract_8x64(&st)
    }
}
