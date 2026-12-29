use std::fmt::Debug;

/// Optional scoped 64-byte hash observer, excluded from default builds.
#[cfg(feature = "hash-audit")]
pub mod audit;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256, Sha512};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, XofReader},
};

/// Fixed-width 32-byte (256-bit) classical-ROM digest (`[u8; 32]`, wire-serialized directly as 32 bytes).
pub type Digest256 = [u8; 32];

/// Fixed-width SHA-512 output. Its wire spelling is exactly 64 bytes, with no
/// vector length prefix; legacy SHA-256 outputs retain their original spelling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Digest512(pub [u8; 64]);

impl Default for Digest512 {
    fn default() -> Self {
        Self([0; 64])
    }
}
impl AsRef<[u8]> for Digest512 {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}
impl Serialize for Digest512 {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let first: &[u8; 32] = self.0[..32].try_into().expect("fixed digest half");
        let last: &[u8; 32] = self.0[32..].try_into().expect("fixed digest half");
        (first, last).serialize(serializer)
    }
}
impl<'de> Deserialize<'de> for Digest512 {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (first, last): ([u8; 32], [u8; 32]) = Deserialize::deserialize(deserializer)?;
        let mut bytes = [0; 64];
        bytes[..32].copy_from_slice(&first);
        bytes[32..].copy_from_slice(&last);
        Ok(Self(bytes))
    }
}

/// Define the Hash trait
pub trait Hash: Debug + Clone + Default + Sized {
    /// output
    type Output: Clone
        + Copy
        + PartialEq
        + Default
        + Debug
        + Sized
        + AsRef<[u8]>
        + Serialize
        + for<'de> Deserialize<'de>
        + Sync
        + Send;

    /// Stable cryptographic hash suite identifier bound into transcripts/profiles.
    const SUITE_ID: &'static str = "custom-hash-v1";

    /// Create a new instance.
    fn new() -> Self {
        Self::default()
    }

    /// Update with input
    fn update_hash_value(&mut self, input: &[u8]);

    /// Output a hash value and reset
    fn output_reset(&mut self) -> Self::Output;

    /// Hash 8 equal-length messages in parallel using SIMD multi-buffer when supported.
    fn hash_8x(inputs: [&[u8]; 8]) -> [Self::Output; 8] {
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(inputs[i]);
            h.output_reset()
        })
    }

    /// Hash 8 pairs of child digests `(left, right)` in parallel for Merkle tree internal nodes.
    fn hash_pairs_8x(pairs: [(Self::Output, Self::Output); 8]) -> [Self::Output; 8] {
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(pairs[i].0.as_ref());
            h.update_hash_value(pairs[i].1.as_ref());
            h.output_reset()
        })
    }

    /// Hash one prefix-domain-separated, position-tagged Merkle internal node (`refs/2025-2166.pdf` Thm 8.3):
    /// `H(0x01 || level || node_idx_u32_le || left || right)` (134 bytes, strictly prefix-disjoint from leaves).
    #[inline]
    fn hash_internal_node(
        level: u8,
        node_idx: u32,
        left: &Self::Output,
        right: &Self::Output,
    ) -> Self::Output {
        let mut h = <Self as Hash>::new();
        let idx = node_idx.to_le_bytes();
        h.update_hash_value(&[0x01u8, level, idx[0], idx[1], idx[2], idx[3]]);
        h.update_hash_value(left.as_ref());
        h.update_hash_value(right.as_ref());
        h.output_reset()
    }

    /// Hash 8 consecutive domain-separated, position-tagged Merkle internal nodes at
    /// `(level, base_node_idx + lane)` in parallel.
    fn hash_internal_nodes_8x(
        level: u8,
        base_node_idx: u32,
        pairs: [(Self::Output, Self::Output); 8],
    ) -> [Self::Output; 8] {
        std::array::from_fn(|i| {
            Self::hash_internal_node(
                level,
                base_node_idx.wrapping_add(i as u32),
                &pairs[i].0,
                &pairs[i].1,
            )
        })
    }

    /// Compact row-batched streaming 8-way leaf hashing across `num_groups` groups of 8 leaves.
    /// Returns `Some(leaves)` when supported by a compact streaming backend (avoiding holding
    /// all LiftWHIR row codewords in RAM simultaneously).
    fn stream_hash_8x_batched<Batch, P, I, F>(
        _num_groups: usize,
        _num_batches: usize,
        _max_leaf_bytes: usize,
        _prepare_batch: P,
        _init_group: I,
        _feed_batch: F,
    ) -> Option<Vec<Self::Output>>
    where
        Batch: Sync,
        P: FnMut(usize) -> Batch,
        I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
        F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    {
        None
    }
}

impl Hash for Sha256 {
    type Output = [u8; 32];
    const SUITE_ID: &'static str = "sha256-v1";

    #[inline]
    fn update_hash_value(&mut self, input: &[u8]) {
        self.update(input);
    }

    #[inline]
    fn output_reset(&mut self) -> Self::Output {
        self.finalize_reset().into()
    }
}

impl Hash for Sha512 {
    type Output = Digest512;
    const SUITE_ID: &'static str = "sha512-v1";
    fn update_hash_value(&mut self, input: &[u8]) {
        self.update(input);
    }
    fn output_reset(&mut self) -> Self::Output {
        let output = Digest512(self.finalize_reset().into());
        #[cfg(feature = "hash-audit")]
        audit::record(output);
        output
    }

    fn hash_8x(inputs: [&[u8]; 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let raw = unsafe { crate::utils::sha512_avx512::sha512_8x(inputs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(inputs[i]);
            h.output_reset()
        })
    }

    fn hash_pairs_8x(pairs: [(Self::Output, Self::Output); 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let raw_pairs: [([u8; 64], [u8; 64]); 8] =
                    std::array::from_fn(|i| (pairs[i].0.0, pairs[i].1.0));
                let raw = unsafe { crate::utils::sha512_avx512::sha512_merkle_node_8x(&raw_pairs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(pairs[i].0.as_ref());
            h.update_hash_value(pairs[i].1.as_ref());
            h.output_reset()
        })
    }

    fn hash_internal_nodes_8x(
        level: u8,
        base_node_idx: u32,
        pairs: [(Self::Output, Self::Output); 8],
    ) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let mut bufs = [[0u8; 134]; 8];
                for i in 0..8 {
                    bufs[i][0] = 0x01u8;
                    bufs[i][1] = level;
                    bufs[i][2..6]
                        .copy_from_slice(&base_node_idx.wrapping_add(i as u32).to_le_bytes());
                    bufs[i][6..70].copy_from_slice(&pairs[i].0.0);
                    bufs[i][70..134].copy_from_slice(&pairs[i].1.0);
                }
                let refs: [&[u8]; 8] = std::array::from_fn(|i| bufs[i].as_slice());
                let raw = unsafe { crate::utils::sha512_avx512::sha512_8x(refs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            Self::hash_internal_node(
                level,
                base_node_idx.wrapping_add(i as u32),
                &pairs[i].0,
                &pairs[i].1,
            )
        })
    }
}

/// FIPS 202 SHAKE256-512 (64-byte XOF sponge hash, `c = 512` bits).
///
/// Post-quantum indifferentiable sponge construction (`refs/2026-128.pdf`), avoiding
/// Merkle–Damgård public-indifferentiability impossibility in the QROM. Default hash
/// backend for Protocol-13 / Protocol-14.
#[derive(Debug, Clone, Default)]
pub struct Shake256Hash {
    inner: Shake256,
    #[cfg(feature = "hash-audit")]
    input: audit::ShakeInput,
}

#[cfg(any(test, all(target_arch = "x86_64", not(feature = "hash-audit"))))]
fn visit_hash_batches<P: FnMut(usize)>(count: usize, visit: &mut P) {
    let mut index = 0;
    while index < count {
        visit(index);
        index += 1;
    }
}

#[test]
fn hash_batches_invoke_callback_in_order() {
    for count in 0..=65 {
        let mut seen = Vec::new();
        visit_hash_batches(count, &mut |i| seen.push(i));
        assert_eq!(seen, (0..count).collect::<Vec<_>>());
    }
}

impl Hash for Shake256Hash {
    type Output = Digest512;
    const SUITE_ID: &'static str = "shake256-512-v1";

    #[inline]
    fn update_hash_value(&mut self, input: &[u8]) {
        #[cfg(feature = "hash-audit")]
        self.input.update(input);
        sha3::digest::Update::update(&mut self.inner, input);
    }

    #[inline]
    fn output_reset(&mut self) -> Self::Output {
        let mut out = [0u8; 64];
        let mut reader = std::mem::take(&mut self.inner).finalize_xof();
        reader.read(&mut out);
        let output = Digest512(out);
        #[cfg(feature = "hash-audit")]
        self.input.finish(output);
        output
    }

    fn hash_8x(inputs: [&[u8]; 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if inputs.iter().all(|m| m.len() == inputs[0].len())
                && std::arch::is_x86_feature_detected!("avx512f")
            {
                let raw = unsafe { crate::utils::keccak_avx512::shake256_8x(inputs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(inputs[i]);
            h.output_reset()
        })
    }

    fn hash_pairs_8x(pairs: [(Self::Output, Self::Output); 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let raw_pairs: [([u8; 64], [u8; 64]); 8] =
                    std::array::from_fn(|i| (pairs[i].0.0, pairs[i].1.0));
                let raw = unsafe { crate::utils::keccak_avx512::shake256_merkle_node_8x(&raw_pairs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(pairs[i].0.as_ref());
            h.update_hash_value(pairs[i].1.as_ref());
            h.output_reset()
        })
    }

    fn hash_internal_nodes_8x(
        level: u8,
        base_node_idx: u32,
        pairs: [(Self::Output, Self::Output); 8],
    ) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let raw_pairs: [([u8; 64], [u8; 64]); 8] =
                    std::array::from_fn(|i| (pairs[i].0.0, pairs[i].1.0));
                let raw = unsafe {
                    crate::utils::keccak_avx512::shake256_merkle_node_tagged_8x(
                        level,
                        base_node_idx,
                        &raw_pairs,
                    )
                };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            Self::hash_internal_node(
                level,
                base_node_idx.wrapping_add(i as u32),
                &pairs[i].0,
                &pairs[i].1,
            )
        })
    }

    fn stream_hash_8x_batched<Batch, P, I, F>(
        num_groups: usize,
        num_batches: usize,
        _max_leaf_bytes: usize,
        mut prepare_batch: P,
        init_group: I,
        feed_batch: F,
    ) -> Option<Vec<Self::Output>>
    where
        Batch: Sync,
        P: FnMut(usize) -> Batch,
        I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
        F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                use rayon::prelude::*;
                let mut states: Vec<crate::utils::keccak_avx512::Shake256Stream8x> =
                    (0..num_groups)
                        .into_par_iter()
                        .map(|g| {
                            let mut st = crate::utils::keccak_avx512::Shake256Stream8x::new();
                            init_group(g, &mut |chunks| unsafe { st.update_8x(chunks) });
                            st
                        })
                        .collect();
                visit_hash_batches(num_batches, &mut |batch_idx| {
                    let batch = prepare_batch(batch_idx);
                    states.par_iter_mut().enumerate().for_each(|(g, st)| {
                        feed_batch(&batch, g, &mut |chunks| unsafe { st.update_8x(chunks) });
                    });
                    drop(batch);
                });
                let mut out = vec![Digest512::default(); num_groups * 8];
                out.par_chunks_exact_mut(8)
                    .zip(states.into_par_iter())
                    .for_each(|(dst, st)| {
                        let raw = unsafe { st.finalize_8x() };
                        for lane in 0..8 {
                            dst[lane] = Digest512(raw[lane]);
                        }
                    });
                return Some(out);
            }
        }
        None
    }
}

/// BLAKE3-512 XOF (64-byte extendable tree hash).
///
/// Domain-separated tree-hash mode (NOT Merkle–Damgård, avoiding `refs/2026-128.pdf`
/// length-extension / quantum public-indifferentiability impossibility) with native
/// SIMD acceleration (`blake3` + 8-way AVX-512 Merkle-node compression).
#[derive(Debug, Clone, Default)]
pub struct Blake3Hash {
    inner: blake3::Hasher,
}

#[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
fn blake3_stream_hash_8x_const<const STACK: usize, Out, Batch, P, I, F, M>(
    num_groups: usize,
    num_batches: usize,
    mut prepare_batch: P,
    init_group: I,
    feed_batch: F,
    map_out: M,
) -> Vec<Out>
where
    Out: Default + Clone + Send,
    Batch: Sync,
    P: FnMut(usize) -> Batch,
    I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    M: Fn([u8; 64]) -> Out + Sync,
{
    use rayon::prelude::*;
    let mut states: Vec<crate::utils::blake3_avx512::Blake3Stream8x<STACK>> = (0..num_groups)
        .into_par_iter()
        .map(|g| {
            let mut st = crate::utils::blake3_avx512::Blake3Stream8x::<STACK>::new();
            init_group(g, &mut |chunks| unsafe { st.update_8x(chunks) });
            st
        })
        .collect();
    for batch_idx in 0..num_batches {
        let batch = prepare_batch(batch_idx);
        states.par_iter_mut().enumerate().for_each(|(g, st)| {
            feed_batch(&batch, g, &mut |chunks| unsafe { st.update_8x(chunks) });
        });
        drop(batch);
    }
    let mut out = vec![Out::default(); num_groups * 8];
    out.par_chunks_exact_mut(8)
        .zip(states.into_par_iter())
        .for_each(|(dst, st)| {
            let raw = unsafe { st.finalize_8x() };
            for lane in 0..8 {
                dst[lane] = map_out(raw[lane]);
            }
        });
    out
}

fn blake3_stream_hash_8x_dispatch<Out, Batch, P, I, F, M>(
    num_groups: usize,
    num_batches: usize,
    max_leaf_bytes: usize,
    prepare_batch: P,
    init_group: I,
    feed_batch: F,
    map_out: M,
) -> Option<Vec<Out>>
where
    Out: Default + Clone + Send,
    Batch: Sync,
    P: FnMut(usize) -> Batch,
    I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    M: Fn([u8; 64]) -> Out + Sync,
{
    #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
    {
        if std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx2")
        {
            if max_leaf_bytes <= 32_768 {
                return Some(blake3_stream_hash_8x_const::<6, _, _, _, _, _, _>(
                    num_groups,
                    num_batches,
                    prepare_batch,
                    init_group,
                    feed_batch,
                    map_out,
                ));
            } else if max_leaf_bytes <= 262_144 {
                return Some(blake3_stream_hash_8x_const::<9, _, _, _, _, _, _>(
                    num_groups,
                    num_batches,
                    prepare_batch,
                    init_group,
                    feed_batch,
                    map_out,
                ));
            } else {
                return Some(blake3_stream_hash_8x_const::<14, _, _, _, _, _, _>(
                    num_groups,
                    num_batches,
                    prepare_batch,
                    init_group,
                    feed_batch,
                    map_out,
                ));
            }
        }
    }
    let _ = (
        num_groups,
        num_batches,
        max_leaf_bytes,
        prepare_batch,
        init_group,
        feed_batch,
        map_out,
    );
    None
}

impl Hash for Blake3Hash {
    type Output = Digest512;
    const SUITE_ID: &'static str = "blake3-512-v1";

    #[inline]
    fn update_hash_value(&mut self, input: &[u8]) {
        self.inner.update(input);
    }

    #[inline]
    fn output_reset(&mut self) -> Self::Output {
        let mut out = [0u8; 64];
        let mut reader = self.inner.finalize_xof();
        reader.fill(&mut out);
        self.inner.reset();
        let output = Digest512(out);
        #[cfg(feature = "hash-audit")]
        audit::record(output);
        output
    }

    fn hash_8x(inputs: [&[u8]; 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if inputs[0].len() <= 1024
                && inputs.iter().all(|m| m.len() == inputs[0].len())
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("avx2")
            {
                let raw = unsafe { crate::utils::blake3_avx512::blake3_512_single_chunk_8x(inputs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            let mut h = blake3::Hasher::new();
            h.update(inputs[i]);
            let mut out = [0u8; 64];
            h.finalize_xof().fill(&mut out);
            Digest512(out)
        })
    }

    fn hash_pairs_8x(pairs: [(Self::Output, Self::Output); 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("avx2")
            {
                let raw_pairs: [([u8; 64], [u8; 64]); 8] =
                    std::array::from_fn(|i| (pairs[i].0.0, pairs[i].1.0));
                let raw =
                    unsafe { crate::utils::blake3_avx512::blake3_512_merkle_node_8x(&raw_pairs) };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            let mut h = blake3::Hasher::new();
            h.update(pairs[i].0.as_ref());
            h.update(pairs[i].1.as_ref());
            let mut out = [0u8; 64];
            h.finalize_xof().fill(&mut out);
            Digest512(out)
        })
    }

    fn hash_internal_nodes_8x(
        level: u8,
        base_node_idx: u32,
        pairs: [(Self::Output, Self::Output); 8],
    ) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("avx2")
            {
                let raw_pairs: [([u8; 64], [u8; 64]); 8] =
                    std::array::from_fn(|i| (pairs[i].0.0, pairs[i].1.0));
                let raw = unsafe {
                    crate::utils::blake3_avx512::blake3_512_merkle_node_tagged_8x(
                        level,
                        base_node_idx,
                        &raw_pairs,
                    )
                };
                return std::array::from_fn(|i| Digest512(raw[i]));
            }
        }
        std::array::from_fn(|i| {
            Self::hash_internal_node(
                level,
                base_node_idx.wrapping_add(i as u32),
                &pairs[i].0,
                &pairs[i].1,
            )
        })
    }

    fn stream_hash_8x_batched<Batch, P, I, F>(
        num_groups: usize,
        num_batches: usize,
        max_leaf_bytes: usize,
        prepare_batch: P,
        init_group: I,
        feed_batch: F,
    ) -> Option<Vec<Self::Output>>
    where
        Batch: Sync,
        P: FnMut(usize) -> Batch,
        I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
        F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    {
        blake3_stream_hash_8x_dispatch(
            num_groups,
            num_batches,
            max_leaf_bytes,
            prepare_batch,
            init_group,
            feed_batch,
            Digest512,
        )
    }
}

/// Classical-ROM 32-byte FIPS 202 SHAKE256-256 sponge hash (`c = 512` bits, `256`-bit output):
/// - Halves all Merkle commitments and authentication paths (`64 B -> 32 B`)
/// - Compresses every 70-byte tagged Merkle internal node (`0x01 || level || idx || L32 || R32`)
///   in **1 single 136-byte Keccak-f[1600] block** instead of 2 (**2x faster internal Merkle hashing**!)
/// - Achieves 128-bit Classical-ROM collision & RBR security (`Q <= 2^64`).
#[derive(Debug, Clone, Default)]
pub struct Shake256_256Hash {
    inner: Shake256,
}

impl Hash for Shake256_256Hash {
    type Output = Digest256;
    const SUITE_ID: &'static str = "shake256-256-v1";

    #[inline]
    fn update_hash_value(&mut self, input: &[u8]) {
        sha3::digest::Update::update(&mut self.inner, input);
    }

    #[inline]
    fn output_reset(&mut self) -> Self::Output {
        let mut out = [0u8; 32];
        let mut reader = std::mem::take(&mut self.inner).finalize_xof();
        reader.read(&mut out);
        out
    }

    fn hash_8x(inputs: [&[u8]; 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if inputs.iter().all(|m| m.len() == inputs[0].len())
                && std::arch::is_x86_feature_detected!("avx512f")
            {
                let raw = unsafe { crate::utils::keccak_avx512::shake256_8x(inputs) };
                return std::array::from_fn(|i| {
                    let mut d = [0u8; 32];
                    d.copy_from_slice(&raw[i][..32]);
                    d
                });
            }
        }
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(inputs[i]);
            h.output_reset()
        })
    }

    fn hash_pairs_8x(pairs: [(Self::Output, Self::Output); 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let mut bufs = [[0u8; 64]; 8];
                for i in 0..8 {
                    bufs[i][..32].copy_from_slice(&pairs[i].0);
                    bufs[i][32..64].copy_from_slice(&pairs[i].1);
                }
                let refs: [&[u8]; 8] = std::array::from_fn(|i| bufs[i].as_slice());
                let raw = unsafe { crate::utils::keccak_avx512::shake256_8x(refs) };
                return std::array::from_fn(|i| {
                    let mut d = [0u8; 32];
                    d.copy_from_slice(&raw[i][..32]);
                    d
                });
            }
        }
        std::array::from_fn(|i| {
            let mut h = <Self as Hash>::new();
            h.update_hash_value(&pairs[i].0);
            h.update_hash_value(&pairs[i].1);
            h.output_reset()
        })
    }

    fn hash_internal_nodes_8x(
        level: u8,
        base_node_idx: u32,
        pairs: [(Self::Output, Self::Output); 8],
    ) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                let mut bufs = [[0u8; 70]; 8];
                for i in 0..8 {
                    bufs[i][0] = 0x01u8;
                    bufs[i][1] = level;
                    bufs[i][2..6]
                        .copy_from_slice(&base_node_idx.wrapping_add(i as u32).to_le_bytes());
                    bufs[i][6..38].copy_from_slice(&pairs[i].0);
                    bufs[i][38..70].copy_from_slice(&pairs[i].1);
                }
                let refs: [&[u8]; 8] = std::array::from_fn(|i| bufs[i].as_slice());
                let raw = unsafe { crate::utils::keccak_avx512::shake256_8x(refs) };
                return std::array::from_fn(|i| {
                    let mut d = [0u8; 32];
                    d.copy_from_slice(&raw[i][..32]);
                    d
                });
            }
        }
        std::array::from_fn(|i| {
            Self::hash_internal_node(
                level,
                base_node_idx.wrapping_add(i as u32),
                &pairs[i].0,
                &pairs[i].1,
            )
        })
    }

    fn stream_hash_8x_batched<Batch, P, I, F>(
        num_groups: usize,
        num_batches: usize,
        _max_leaf_bytes: usize,
        mut prepare_batch: P,
        init_group: I,
        feed_batch: F,
    ) -> Option<Vec<Self::Output>>
    where
        Batch: Sync,
        P: FnMut(usize) -> Batch,
        I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
        F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                use rayon::prelude::*;
                let mut states: Vec<crate::utils::keccak_avx512::Shake256Stream8x> =
                    (0..num_groups)
                        .into_par_iter()
                        .map(|g| {
                            let mut st = crate::utils::keccak_avx512::Shake256Stream8x::new();
                            init_group(g, &mut |chunks| unsafe { st.update_8x(chunks) });
                            st
                        })
                        .collect();
                visit_hash_batches(num_batches, &mut |batch_idx| {
                    let batch = prepare_batch(batch_idx);
                    states.par_iter_mut().enumerate().for_each(|(g, st)| {
                        feed_batch(&batch, g, &mut |chunks| unsafe { st.update_8x(chunks) });
                    });
                    drop(batch);
                });
                let mut out = vec![[0u8; 32]; num_groups * 8];
                out.par_chunks_exact_mut(8)
                    .zip(states.into_par_iter())
                    .for_each(|(dst, st)| {
                        let raw = unsafe { st.finalize_8x() };
                        for lane in 0..8 {
                            dst[lane].copy_from_slice(&raw[lane][..32]);
                        }
                    });
                return Some(out);
            }
        }
        None
    }
}

/// Classical-ROM 32-byte BLAKE3-256 hash (`[u8; 32]`):
/// Halves all Merkle commitments and authentication paths with native 8-way AVX-512 compression.
#[derive(Debug, Clone, Default)]
pub struct Blake3_256Hash {
    inner: blake3::Hasher,
}

impl Hash for Blake3_256Hash {
    type Output = Digest256;
    const SUITE_ID: &'static str = "blake3-256-v1";

    #[inline]
    fn update_hash_value(&mut self, input: &[u8]) {
        self.inner.update(input);
    }

    #[inline]
    fn output_reset(&mut self) -> Self::Output {
        let out: [u8; 32] = self.inner.finalize().into();
        self.inner.reset();
        out
    }

    fn hash_8x(inputs: [&[u8]; 8]) -> [Self::Output; 8] {
        #[cfg(all(target_arch = "x86_64", not(feature = "hash-audit")))]
        {
            if inputs[0].len() <= 1024
                && inputs.iter().all(|m| m.len() == inputs[0].len())
                && std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("avx2")
            {
                let raw =
                    unsafe { crate::utils::blake3_avx512::blake3_512_single_chunk_8x(inputs) };
                return std::array::from_fn(|i| {
                    let mut d = [0u8; 32];
                    d.copy_from_slice(&raw[i][..32]);
                    d
                });
            }
        }
        std::array::from_fn(|i| *blake3::hash(inputs[i]).as_bytes())
    }

    fn hash_pairs_8x(pairs: [(Self::Output, Self::Output); 8]) -> [Self::Output; 8] {
        let mut bufs = [[0u8; 64]; 8];
        for i in 0..8 {
            bufs[i][..32].copy_from_slice(&pairs[i].0);
            bufs[i][32..64].copy_from_slice(&pairs[i].1);
        }
        let refs: [&[u8]; 8] = std::array::from_fn(|i| bufs[i].as_slice());
        Self::hash_8x(refs)
    }

    fn hash_internal_nodes_8x(
        level: u8,
        base_node_idx: u32,
        pairs: [(Self::Output, Self::Output); 8],
    ) -> [Self::Output; 8] {
        let mut bufs = [[0u8; 70]; 8];
        for i in 0..8 {
            bufs[i][0] = 0x01u8;
            bufs[i][1] = level;
            bufs[i][2..6].copy_from_slice(&base_node_idx.wrapping_add(i as u32).to_le_bytes());
            bufs[i][6..38].copy_from_slice(&pairs[i].0);
            bufs[i][38..70].copy_from_slice(&pairs[i].1);
        }
        let refs: [&[u8]; 8] = std::array::from_fn(|i| bufs[i].as_slice());
        Self::hash_8x(refs)
    }

    fn stream_hash_8x_batched<Batch, P, I, F>(
        num_groups: usize,
        num_batches: usize,
        max_leaf_bytes: usize,
        prepare_batch: P,
        init_group: I,
        feed_batch: F,
    ) -> Option<Vec<Self::Output>>
    where
        Batch: Sync,
        P: FnMut(usize) -> Batch,
        I: Fn(usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
        F: Fn(&Batch, usize, &mut dyn FnMut([&[u8]; 8])) + Sync,
    {
        blake3_stream_hash_8x_dispatch(
            num_groups,
            num_batches,
            max_leaf_bytes,
            prepare_batch,
            init_group,
            feed_batch,
            |raw| {
                let mut d = [0u8; 32];
                d.copy_from_slice(&raw[..32]);
                d
            },
        )
    }
}

#[cfg(test)]
mod pq_hash_tests {
    use super::*;
    use crate::utils::merkle_tree::MerkleTree;

    #[test]
    fn shake256_512_kat_and_avx512_match_reference() {
        // FIPS 202 SHAKE256("abc", 512 bits)
        let mut h = <Shake256Hash as Hash>::new();
        h.update_hash_value(b"a");
        h.update_hash_value(b"bc");
        let digest = h.output_reset();
        let actual: String = digest.as_ref().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            actual,
            "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
        );
        // Reset works
        h.update_hash_value(b"abc");
        assert_eq!(h.output_reset(), digest);

        // 8-way AVX-512 vs reference across rate-boundary lengths
        for len in [0usize, 1, 64, 128, 135, 136, 137, 271, 272, 1108, 2500] {
            let msgs: Vec<Vec<u8>> = (0..8)
                .map(|lane| {
                    (0..len)
                        .map(|j| ((lane * 131 + j * 17 + 5) & 0xff) as u8)
                        .collect()
                })
                .collect();
            let refs: [&[u8]; 8] = std::array::from_fn(|i| msgs[i].as_slice());
            let simd = <Shake256Hash as Hash>::hash_8x(refs);
            for lane in 0..8 {
                let mut ref_h = Shake256::default();
                sha3::digest::Update::update(&mut ref_h, &msgs[lane]);
                let mut expected = [0u8; 64];
                ref_h.finalize_xof().read(&mut expected);
                assert_eq!(simd[lane].0, expected, "shake256_8x mismatch at len={len}, lane={lane}");
            }
        }
        // Merkle pairs 8x
        let pairs: [(Digest512, Digest512); 8] = std::array::from_fn(|i| {
            let mut h1 = <Shake256Hash as Hash>::new();
            h1.update_hash_value(&[i as u8]);
            let mut h2 = <Shake256Hash as Hash>::new();
            h2.update_hash_value(&[(i + 100) as u8]);
            (h1.output_reset(), h2.output_reset())
        });
        let simd_nodes = <Shake256Hash as Hash>::hash_pairs_8x(pairs);
        for i in 0..8 {
            let mut ref_h = Shake256::default();
            sha3::digest::Update::update(&mut ref_h, &pairs[i].0.0);
            sha3::digest::Update::update(&mut ref_h, &pairs[i].1.0);
            let mut expected = [0u8; 64];
            ref_h.finalize_xof().read(&mut expected);
            assert_eq!(simd_nodes[i].0, expected, "shake256 merkle mismatch lane={i}");
        }
        // Verify domain-separated, position-tagged internal node SIMD vs scalar (`2025-2166` Thm 8.3).
        let tagged_nodes = <Shake256Hash as Hash>::hash_internal_nodes_8x(3, 17, pairs);
        for i in 0..8 {
            let expected =
                <Shake256Hash as Hash>::hash_internal_node(3, 17 + i as u32, &pairs[i].0, &pairs[i].1);
            assert_eq!(tagged_nodes[i].0, expected.0, "shake256 tagged node mismatch lane={i}");
        }
        // MerkleTree roundtrip + tamper rejection
        let leaves: Vec<Digest512> = pairs.iter().map(|p| p.0).collect();
        let mut tree = MerkleTree::<Shake256Hash>::new();
        tree.generate(&leaves);
        for idx in 0..leaves.len() {
            let mut path = tree.query(idx);
            assert!(MerkleTree::<Shake256Hash>::check(&tree.root, idx, &path));
            path[0].0[0] ^= 1;
            assert!(!MerkleTree::<Shake256Hash>::check(&tree.root, idx, &path));
        }
    }

    #[test]
    fn blake3_512_kat_and_avx512_match_reference() {
        // Official BLAKE3("") 32-byte prefix + full 64-byte XOF match
        let mut h = <Blake3Hash as Hash>::new();
        let empty = h.output_reset();
        let mut expected_empty = [0u8; 64];
        blake3::Hasher::new().finalize_xof().fill(&mut expected_empty);
        assert_eq!(empty.0, expected_empty);
        let prefix: String = empty.0[..32].iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            prefix,
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
        );

        // Reset works
        h.update_hash_value(b"a");
        h.update_hash_value(b"bc");
        let abc = h.output_reset();
        let mut expected_abc = [0u8; 64];
        blake3::Hasher::new().update(b"abc").finalize_xof().fill(&mut expected_abc);
        assert_eq!(abc.0, expected_abc);

        // 8-way AVX-512 vs reference across single-chunk & multi-chunk boundaries
        for len in [0usize, 1, 63, 64, 65, 128, 129, 1023, 1024, 1025, 2500] {
            let msgs: Vec<Vec<u8>> = (0..8)
                .map(|lane| {
                    (0..len)
                        .map(|j| ((lane * 131 + j * 17 + 5) & 0xff) as u8)
                        .collect()
                })
                .collect();
            let refs: [&[u8]; 8] = std::array::from_fn(|i| msgs[i].as_slice());
            let simd = <Blake3Hash as Hash>::hash_8x(refs);
            for lane in 0..8 {
                let mut expected = [0u8; 64];
                blake3::Hasher::new()
                    .update(&msgs[lane])
                    .finalize_xof()
                    .fill(&mut expected);
                assert_eq!(simd[lane].0, expected, "blake3_8x mismatch at len={len}, lane={lane}");
            }
        }
        // Merkle pairs 8x
        let pairs: [(Digest512, Digest512); 8] = std::array::from_fn(|i| {
            let mut h1 = <Blake3Hash as Hash>::new();
            h1.update_hash_value(&[i as u8]);
            let mut h2 = <Blake3Hash as Hash>::new();
            h2.update_hash_value(&[(i + 100) as u8]);
            (h1.output_reset(), h2.output_reset())
        });
        let simd_nodes = <Blake3Hash as Hash>::hash_pairs_8x(pairs);
        for i in 0..8 {
            let mut ref_h = blake3::Hasher::new();
            ref_h.update(&pairs[i].0.0);
            ref_h.update(&pairs[i].1.0);
            let mut expected = [0u8; 64];
            ref_h.finalize_xof().fill(&mut expected);
            assert_eq!(simd_nodes[i].0, expected, "blake3 merkle mismatch lane={i}");
        }
        // Verify domain-separated, position-tagged internal node SIMD vs scalar (`2025-2166` Thm 8.3).
        let tagged_nodes = <Blake3Hash as Hash>::hash_internal_nodes_8x(5, 42, pairs);
        for i in 0..8 {
            let expected =
                <Blake3Hash as Hash>::hash_internal_node(5, 42 + i as u32, &pairs[i].0, &pairs[i].1);
            assert_eq!(tagged_nodes[i].0, expected.0, "blake3 tagged node mismatch lane={i}");
        }
        // MerkleTree roundtrip + tamper rejection
        let leaves: Vec<Digest512> = pairs.iter().map(|p| p.0).collect();
        let mut tree = MerkleTree::<Blake3Hash>::new();
        tree.generate(&leaves);
        for idx in 0..leaves.len() {
            let mut path = tree.query(idx);
            assert!(MerkleTree::<Blake3Hash>::check(&tree.root, idx, &path));
            path[0].0[0] ^= 1;
            assert!(!MerkleTree::<Blake3Hash>::check(&tree.root, idx, &path));
        }
    }
}

#[cfg(test)]
mod classical_hash_tests {
    use super::*;

    #[test]
    fn sha512_merkle_paths_match_independent_tree() {
        use crate::utils::merkle_tree::MerkleTree;
        let leaves: Vec<_> = (0u8..8)
            .map(|i| Digest512(Sha512::digest([i]).into()))
            .collect();
        let mut reference: Vec<[u8; 64]> = leaves.iter().map(|d| d.0).collect();
        let mut level: u8 = 1;
        while reference.len() > 1 {
            reference = reference
                .chunks_exact(2)
                .enumerate()
                .map(|(node_idx, pair)| {
                    let mut bytes = [0u8; 134];
                    bytes[0] = 0x01;
                    bytes[1] = level;
                    bytes[2..6].copy_from_slice(&(node_idx as u32).to_le_bytes());
                    bytes[6..70].copy_from_slice(&pair[0]);
                    bytes[70..134].copy_from_slice(&pair[1]);
                    Sha512::digest(bytes).into()
                })
                .collect();
            level += 1;
        }
        let mut tree = MerkleTree::<Sha512>::new();
        tree.generate(&leaves);
        assert_eq!(tree.root.0, reference[0]);
        for index in 0..leaves.len() {
            let path = tree.query(index);
            assert_eq!(path[0], leaves[index]);
            let bytes = bincode::serde::encode_to_vec(&path, bincode::config::standard()).unwrap();
            let (decoded, used): (Vec<Digest512>, usize) =
                bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
            assert_eq!(used, bytes.len());
            assert!(MerkleTree::<Sha512>::check(&tree.root, index, &decoded));
            let mut bad = decoded;
            bad[1].0[63] ^= 1;
            assert!(!MerkleTree::<Sha512>::check(&tree.root, index, &bad));
        }
    }

    #[test]
    fn sha512_known_answer_reset_and_fixed_wire() {
        let mut hash = <Sha512 as Hash>::new();
        hash.update_hash_value(b"a");
        hash.update_hash_value(b"bc");
        let value = hash.output_reset();
        // FIPS 180-4 SHA-512("abc"), independent of this wrapper's reset path.
        let expected = "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f";
        let actual: String = value.as_ref().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(actual, expected);
        hash.update_hash_value(b"abc");
        assert_eq!(hash.output_reset(), value);
        let bytes = bincode::serde::encode_to_vec(value, bincode::config::standard()).unwrap();
        assert_eq!(bytes, value.0);
        let (decoded, used): (Digest512, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!((decoded, used), (value, 64));
        assert!(
            bincode::serde::decode_from_slice::<Digest512, _>(
                &bytes[..63],
                bincode::config::standard()
            )
            .is_err()
        );
    }

    #[test]
    fn sha512_avx512_8x_matches_scalar_across_lengths() {
        for len in [0usize, 1, 55, 64, 111, 112, 127, 128, 129, 255, 256, 1108, 2500] {
            let msgs: Vec<Vec<u8>> = (0..8)
                .map(|lane| {
                    (0..len)
                        .map(|j| ((lane * 131 + j * 17 + 5) & 0xff) as u8)
                        .collect()
                })
                .collect();
            let refs: [&[u8]; 8] = std::array::from_fn(|i| msgs[i].as_slice());
            let simd = <Sha512 as Hash>::hash_8x(refs);
            for lane in 0..8 {
                let expected: [u8; 64] = Sha512::digest(&msgs[lane]).into();
                assert_eq!(simd[lane].0, expected, "mismatch at len={len}, lane={lane}");
            }
        }
        let pairs: [(Digest512, Digest512); 8] = std::array::from_fn(|i| {
            let l = Digest512(Sha512::digest([i as u8]).into());
            let r = Digest512(Sha512::digest([(i + 100) as u8]).into());
            (l, r)
        });
        let simd_nodes = <Sha512 as Hash>::hash_pairs_8x(pairs);
        for i in 0..8 {
            let mut h = <Sha512 as Digest>::new();
            h.update(&pairs[i].0.0);
            h.update(&pairs[i].1.0);
            let expected: [u8; 64] = h.finalize().into();
            assert_eq!(simd_nodes[i].0, expected, "merkle node mismatch at lane={i}");
        }
    }

    #[test]
    fn digest256_shake256_and_blake3_match_scalar_and_512_prefix() {
        for len in [0usize, 1, 64, 70, 135, 136, 137, 512] {
            let msgs: Vec<Vec<u8>> = (0..8)
                .map(|lane| {
                    (0..len)
                        .map(|j| ((lane * 97 + j * 29 + 11) & 0xff) as u8)
                        .collect()
                })
                .collect();
            let refs: [&[u8]; 8] = std::array::from_fn(|i| msgs[i].as_slice());
            let s256 = <Shake256_256Hash as Hash>::hash_8x(refs);
            let s512 = <Shake256Hash as Hash>::hash_8x(refs);
            let b256 = <Blake3_256Hash as Hash>::hash_8x(refs);
            let b512 = <Blake3Hash as Hash>::hash_8x(refs);
            for lane in 0..8 {
                assert_eq!(s256[lane], s512[lane].0[..32]);
                assert_eq!(b256[lane], b512[lane].0[..32]);
            }
        }
        let pairs: [(Digest256, Digest256); 8] =
            std::array::from_fn(|i| ([i as u8; 32], [(i + 50) as u8; 32]));
        let stagged = <Shake256_256Hash as Hash>::hash_internal_nodes_8x(2, 9, pairs);
        let btagged = <Blake3_256Hash as Hash>::hash_internal_nodes_8x(2, 9, pairs);
        for i in 0..8 {
            assert_eq!(
                stagged[i],
                <Shake256_256Hash as Hash>::hash_internal_node(
                    2,
                    9 + i as u32,
                    &pairs[i].0,
                    &pairs[i].1
                )
            );
            assert_eq!(
                btagged[i],
                <Blake3_256Hash as Hash>::hash_internal_node(
                    2,
                    9 + i as u32,
                    &pairs[i].0,
                    &pairs[i].1
                )
            );
        }
    }
}
