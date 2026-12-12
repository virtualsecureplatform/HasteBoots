use bincode::error::{DecodeError, EncodeError};
use serde::{Deserialize, Serialize};

use crate::utils::hash::Hash;
use rayon::prelude::*;

/// Root of the Merkle Tree
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MerkleRoot<H: Hash> {
    /// The depth of the merkle tree
    pub depth: usize,
    /// The root of the merkle tree
    pub root: H::Output,
}

impl<H: Hash> MerkleRoot<H> {
    /// Instantiate a merkle root
    pub fn new(depth: usize, root: H::Output) -> Self {
        Self { depth, root }
    }

    /// Convert into bytes.
    pub fn to_bytes(&self) -> Result<Vec<u8>, EncodeError> {
        bincode::serde::encode_to_vec(self, bincode::config::standard())
    }

    /// Recover from bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<(Self, usize), DecodeError> {
        bincode::serde::decode_from_slice(bytes, bincode::config::standard())
    }
}

/// Deduplicated Merkle multiproof covering a sorted, unique set of leaf indices.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MerkleMultiProof<O> {
    /// Sibling digests required in bottom-up left-to-right order.
    pub aux_hashes: Vec<O>,
}

/// Merkle Tree for Vector Commitment
#[derive(Debug, Clone, Default)]
pub struct MerkleTree<H: Hash + Send + Sync> {
    /// the depth of the merkle tree
    pub depth: usize,
    /// the root of the merkle tree
    pub root: H::Output,
    /// the merkle tree
    pub tree: Vec<H::Output>,
    /// input size,
    pub input_size: usize,
}

impl<H: Hash + Send + Sync> MerkleTree<H> {
    /// Create a new instance.
    pub fn new() -> Self {
        Self {
            depth: 0,
            root: H::Output::default(),
            tree: Vec::default(),
            input_size: 0,
        }
    }

    /// Instantiate a merkle tree by committing the leaves
    /// In this case, we assume all the input leaves as the hashed values.
    ///
    /// # Arguments.
    ///
    /// * `leaves` - The leaves used to generate the merkle tree.
    pub fn generate(&mut self, leaves: &[H::Output]) {
        // Resize the size from leaves size to tree size
        self.input_size = leaves.len();
        let depth = leaves.len().next_power_of_two().ilog2() as usize;
        let size = (1 << (depth + 1)) - 1;
        self.tree = vec![H::Output::default(); size];
        self.tree[..leaves.len()].copy_from_slice(leaves);

        // Use base to index the start of the lower layer
        let mut base = 0;
        for depth in (1..=depth).rev() {
            // View the lower layer as the input and the upper layer as its output
            let input_len = 1 << depth;
            let output_len = input_len >> 1;
            let (inputs, outputs) =
                self.tree[base..base + input_len + output_len].split_at_mut(input_len);

            // Compute the output of the hash function given the input (8-way SIMD when possible)
            if output_len >= 8 && output_len % 8 == 0 {
                inputs
                    .par_chunks_exact(16)
                    .zip(outputs.par_chunks_exact_mut(8))
                    .for_each(|(in_chunk, out_chunk)| {
                        let pairs: [(H::Output, H::Output); 8] =
                            std::array::from_fn(|i| (in_chunk[2 * i], in_chunk[2 * i + 1]));
                        let digests = H::hash_pairs_8x(pairs);
                        out_chunk.copy_from_slice(&digests);
                    });
            } else {
                inputs
                    .par_chunks_exact(2)
                    .zip(outputs.par_iter_mut())
                    .for_each(|(input, output)| {
                        let mut hasher = H::new();
                        hasher.update_hash_value(input[0].as_ref());
                        hasher.update_hash_value(input[1].as_ref());
                        *output = hasher.output_reset();
                    });
            }
            base += input_len;
        }

        self.depth = depth;
        self.root = self.tree[size - 1];
    }

    /// Return merkle paths of the indexed leaf
    /// which consists of the leaf hash and neighbour hashes
    #[inline]
    pub fn query(&self, leaf_idx: usize) -> Vec<H::Output> {
        assert!(leaf_idx <= self.input_size);
        let mut base = 0;
        let mut merkle_path: Vec<H::Output> = Vec::new();
        merkle_path.push(self.tree[leaf_idx]);
        (1..=self.depth).rev().enumerate().for_each(|(idx, depth)| {
            let layer_len = 1 << depth;
            let neighbour_idx = (leaf_idx >> idx) ^ 1;
            merkle_path.push(self.tree[base + neighbour_idx]);
            base += layer_len;
        });
        merkle_path
    }

    /// Check whether the merkle path is consistent with the root
    #[inline]
    pub fn check(committed_root: &H::Output, leaf_idx: usize, path: &[H::Output]) -> bool {
        let mut hasher = H::new();

        let leaf = path[0];
        let path_root = path[1..].iter().enumerate().fold(leaf, |acc, (idx, hash)| {
            if (leaf_idx >> idx) & 1 == 0 {
                hasher.update_hash_value(acc.as_ref());
                hasher.update_hash_value(hash.as_ref());
            } else {
                hasher.update_hash_value(hash.as_ref());
                hasher.update_hash_value(acc.as_ref());
            }
            hasher.output_reset()
        });

        path_root == *committed_root
    }

    /// Generate a deduplicated Merkle multiproof for strictly increasing unique leaf indices.
    pub fn query_multi(&self, sorted_unique_indices: &[usize]) -> MerkleMultiProof<H::Output> {
        debug_assert!(!sorted_unique_indices.is_empty());
        let mut cur = sorted_unique_indices.to_vec();
        let mut aux_hashes = Vec::new();
        let mut base = 0usize;
        for layer in 0..self.depth {
            let layer_len = 1usize << (self.depth - layer);
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0usize;
            while i < cur.len() {
                let idx = cur[i];
                let sib = idx ^ 1;
                if (idx & 1 == 0) && i + 1 < cur.len() && cur[i + 1] == sib {
                    next.push(idx >> 1);
                    i += 2;
                } else {
                    aux_hashes.push(self.tree[base + sib]);
                    next.push(idx >> 1);
                    i += 1;
                }
            }
            base += layer_len;
            cur = next;
        }
        MerkleMultiProof { aux_hashes }
    }

    /// Verify a deduplicated Merkle multiproof against `committed_root`.
    pub fn check_multi(
        committed_root: &H::Output,
        depth: usize,
        sorted_unique_indices: &[usize],
        leaf_hashes: &[H::Output],
        proof: &MerkleMultiProof<H::Output>,
    ) -> bool {
        if sorted_unique_indices.is_empty() || sorted_unique_indices.len() != leaf_hashes.len() {
            return false;
        }
        let max_leaves = 1usize << depth;
        for w in sorted_unique_indices.windows(2) {
            if w[0] >= w[1] {
                return false;
            }
        }
        if *sorted_unique_indices.last().unwrap() >= max_leaves {
            return false;
        }

        let mut cur: Vec<(usize, H::Output)> = sorted_unique_indices
            .iter()
            .copied()
            .zip(leaf_hashes.iter().copied())
            .collect();
        let mut aux_pos = 0usize;
        let mut hasher = H::new();

        for _ in 0..depth {
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0usize;
            while i < cur.len() {
                let (idx, hash) = cur[i];
                let (left, right) =
                    if (idx & 1 == 0) && i + 1 < cur.len() && cur[i + 1].0 == (idx ^ 1) {
                        let right = cur[i + 1].1;
                        i += 2;
                        (hash, right)
                    } else {
                        if aux_pos >= proof.aux_hashes.len() {
                            return false;
                        }
                        let sib = proof.aux_hashes[aux_pos];
                        aux_pos += 1;
                        i += 1;
                        if idx & 1 == 0 {
                            (hash, sib)
                        } else {
                            (sib, hash)
                        }
                    };
                hasher.update_hash_value(left.as_ref());
                hasher.update_hash_value(right.as_ref());
                let parent = hasher.output_reset();
                next.push((idx >> 1, parent));
            }
            cur = next;
        }

        aux_pos == proof.aux_hashes.len()
            && cur.len() == 1
            && cur[0].0 == 0
            && cur[0].1 == *committed_root
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::Sha512;

    #[test]
    fn merkle_multiproof_roundtrip_and_tamper() {
        let n = 64usize;
        let leaves: Vec<<Sha512 as Hash>::Output> = (0..n)
            .map(|i| {
                let mut h = Sha512::new();
                h.update_hash_value(&(i as u64).to_le_bytes());
                h.output_reset()
            })
            .collect();
        let mut tree = MerkleTree::<Sha512>::new();
        tree.generate(&leaves);

        for indices in [
            vec![0usize],
            vec![63],
            vec![0, 1, 2, 3],
            vec![1, 4, 5, 17, 32, 33, 62],
            (0..n).collect(),
        ] {
            let mp = tree.query_multi(&indices);
            let q_leaves: Vec<_> = indices.iter().map(|&i| leaves[i]).collect();
            assert!(MerkleTree::<Sha512>::check_multi(
                &tree.root, tree.depth, &indices, &q_leaves, &mp
            ));

            // Tampered leaf must fail
            let mut bad_leaves = q_leaves.clone();
            bad_leaves[0] = leaves[(indices[0] + 1) % n];
            assert!(!MerkleTree::<Sha512>::check_multi(
                &tree.root, tree.depth, &indices, &bad_leaves, &mp
            ));

            // Extra aux hash must fail
            let mut extra = mp.clone();
            extra.aux_hashes.push(leaves[0]);
            assert!(!MerkleTree::<Sha512>::check_multi(
                &tree.root, tree.depth, &indices, &q_leaves, &extra
            ));
        }
    }
}
