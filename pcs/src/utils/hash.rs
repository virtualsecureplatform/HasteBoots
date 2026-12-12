use std::fmt::Debug;

/// Optional scoped standard-SHA512 output observer, excluded from default builds.
#[cfg(feature = "hash-audit")]
pub mod audit;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256, Sha512};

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
}

impl Hash for Sha256 {
    type Output = [u8; 32];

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
        while reference.len() > 1 {
            reference = reference
                .chunks_exact(2)
                .map(|pair| {
                    let mut bytes = [0; 128];
                    bytes[..64].copy_from_slice(&pair[0]);
                    bytes[64..].copy_from_slice(&pair[1]);
                    Sha512::digest(bytes).into()
                })
                .collect();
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
}
