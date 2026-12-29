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

// Keep the flat tree traversal independent of the parallel hashing backend.
trait MerkleLayer<T> {
    fn write(&self, level: u8, wide: bool, inputs: &[T], outputs: &mut [T]);
}

fn build_merkle_layers<T, L: MerkleLayer<T>>(
    tree: &mut [T],
    depth: usize,
    layer: L,
) {
    let mut base = 0;
    let mut bits = depth;
    while bits > 0 {
        let level = (depth - bits + 1) as u8;
        let input_len = 1usize << bits;
        let output_len = input_len >> 1;
        let next = base + input_len;
        let (inputs, outputs) = tree[base..next + output_len].split_at_mut(input_len);
        // The output length is a power of two.
        if output_len >= 8 {
            layer.write(level, true, inputs, outputs);
        } else {
            layer.write(level, false, inputs, outputs);
        }
        base = next;
        bits -= 1;
    }
}

impl<H: Hash + Send + Sync> MerkleLayer<H::Output> for std::marker::PhantomData<H> {
    fn write(&self, level: u8, wide: bool, inputs: &[H::Output], outputs: &mut [H::Output]) {
        if wide {
            inputs
                .par_chunks_exact(16)
                .zip(outputs.par_chunks_exact_mut(8))
                .enumerate()
                .for_each(|(chunk_idx, (in_chunk, out_chunk))| {
                    let pairs: [(H::Output, H::Output); 8] =
                        std::array::from_fn(|i| (in_chunk[2 * i], in_chunk[2 * i + 1]));
                    let digests =
                        H::hash_internal_nodes_8x(level, (chunk_idx * 8) as u32, pairs);
                    out_chunk.copy_from_slice(&digests);
                });
        } else {
            inputs
                .par_chunks_exact(2)
                .zip(outputs.par_iter_mut())
                .enumerate()
                .for_each(|(node_idx, (input, output))| {
                    *output =
                        H::hash_internal_node(level, node_idx as u32, &input[0], &input[1]);
                });
        }
    }
}

// The bit length of n - 1 is ceil(log2(n)). The empty tree has one padding slot.
fn merkle_depth(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        (usize::BITS - (n - 1).leading_zeros()) as usize
    }
}

fn merkle_tree_size(depth: usize) -> usize {
    (1 << (depth + 1)) - 1
}

fn merkle_root_slot<T>(tree: &[T], size: usize) -> &T {
    &tree[size - 1]
}

fn initialize_merkle_tree<T: Copy>(leaves: &[T], pad: T, size: usize) -> Vec<T> {
    let mut tree = vec![pad; size];
    tree[..leaves.len()].copy_from_slice(leaves);
    tree
}

fn generate_merkle_tree<T: Copy, L: MerkleLayer<T>>(
    tree: &mut Vec<T>,
    leaves: &[T],
    pad: T,
    layer: L,
) -> (usize, T) {
    let depth = merkle_depth(leaves.len());
    let size = merkle_tree_size(depth);
    *tree = initialize_merkle_tree(leaves, pad, size);
    build_merkle_layers(tree, depth, layer);
    (depth, *merkle_root_slot(tree, size))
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
        self.input_size = leaves.len();
        (self.depth, self.root) = generate_merkle_tree(
            &mut self.tree,
            leaves,
            H::Output::default(),
            std::marker::PhantomData::<H>,
        );
    }

    /// Return merkle paths of the indexed leaf
    /// which consists of the leaf hash and neighbour hashes
    #[inline]
    pub fn query(&self, leaf_idx: usize) -> Vec<H::Output> {
        assert!(leaf_idx < self.input_size);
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

    /// Check whether the merkle path is consistent with the root.
    #[inline]
    pub fn check(committed_root: &H::Output, leaf_idx: usize, path: &[H::Output]) -> bool {
        if path.is_empty() {
            return false;
        }
        let leaf = path[0];
        let path_root = path[1..].iter().enumerate().fold(leaf, |acc, (idx, hash)| {
            let level = (idx + 1) as u8;
            let node_idx = (leaf_idx >> (idx + 1)) as u32;
            if (leaf_idx >> idx) & 1 == 0 {
                H::hash_internal_node(level, node_idx, &acc, hash)
            } else {
                H::hash_internal_node(level, node_idx, hash, &acc)
            }
        });

        path_root == *committed_root
    }

    /// Check whether a single-leaf Merkle path has the exact expected tree `depth`
    /// and is consistent with `committed_root`.
    #[inline]
    pub fn check_with_depth(
        committed_root: &H::Output,
        depth: usize,
        leaf_idx: usize,
        path: &[H::Output],
    ) -> bool {
        if depth > 32 || path.len() != depth + 1 || leaf_idx >= (1usize << depth) {
            return false;
        }
        Self::check(committed_root, leaf_idx, path)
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
        if depth > 32
            || sorted_unique_indices.is_empty()
            || sorted_unique_indices.len() != leaf_hashes.len()
        {
            return false;
        }
        let max_leaves = 1usize << depth;
        let mut n = 0usize;
        while n < sorted_unique_indices.len() {
            let idx = sorted_unique_indices[n];
            if idx >= max_leaves || (n > 0 && sorted_unique_indices[n - 1] >= idx) {
                break;
            }
            n += 1;
        }
        if n != sorted_unique_indices.len() {
            return false;
        }

        let mut cur = Vec::with_capacity(n);
        let mut j = 0usize;
        while j < n {
            cur.push((sorted_unique_indices[j], leaf_hashes[j]));
            j += 1;
        }
        let mut aux_pos = 0usize;
        let mut layer = 0usize;
        while layer < depth {
            let level = (layer + 1) as u8;
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0usize;
            while i < cur.len() {
                let (idx, hash) = cur[i];
                let (left, right) = if idx % 2 == 0 && i + 1 < cur.len() && cur[i + 1].0 == idx + 1
                {
                    let right = cur[i + 1].1;
                    i += 2;
                    (hash, right)
                } else {
                    if aux_pos >= proof.aux_hashes.len() {
                        break;
                    }
                    let sib = proof.aux_hashes[aux_pos];
                    aux_pos += 1;
                    i += 1;
                    if idx % 2 == 0 {
                        (hash, sib)
                    } else {
                        (sib, hash)
                    }
                };
                let parent_idx = idx / 2;
                let parent = H::hash_internal_node(level, parent_idx as u32, &left, &right);
                next.push((parent_idx, parent));
            }
            if i != cur.len() {
                break;
            }
            cur = next;
            layer += 1;
        }

        layer == depth
            && aux_pos == proof.aux_hashes.len()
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
    fn merkle_depth_matches_power_of_two_boundaries() {
        for bit in 0..usize::BITS {
            let power = 1usize << bit;
            for n in [power - 1, power, power + 1] {
                if let Some(width) = n.checked_next_power_of_two() {
                    assert_eq!(merkle_depth(n), width.ilog2() as usize);
                } else {
                    assert_eq!(merkle_depth(n), usize::BITS as usize);
                }
            }
        }
        assert_eq!(merkle_depth(usize::MAX), usize::BITS as usize);
    }

    fn compare_scalar_tree<H: Hash + Send + Sync>() {
        let mut tree = MerkleTree::<H>::new();
        for n in [0usize, 1, 2, 7, 8, 15, 16, 17, 32, 45, 64, 3] {
            let leaves: Vec<_> = (0..n)
                .map(|i| {
                    let mut h = H::new();
                    h.update_hash_value(&i.to_le_bytes());
                    h.output_reset()
                })
                .collect();
            tree.generate(&leaves);
            let mut layer = leaves.clone();
            layer.resize(n.next_power_of_two(), H::Output::default());
            let mut expected = layer.clone();
            let mut depth = 0;
            while layer.len() > 1 {
                depth += 1;
                layer = layer
                    .chunks_exact(2)
                    .enumerate()
                    .map(|(i, pair)| {
                        let mut h = H::new();
                        h.update_hash_value(&[1, depth as u8]);
                        h.update_hash_value(&(i as u32).to_le_bytes());
                        h.update_hash_value(pair[0].as_ref());
                        h.update_hash_value(pair[1].as_ref());
                        h.output_reset()
                    })
                    .collect();
                expected.extend_from_slice(&layer);
            }
            assert_eq!(tree.input_size, n);
            assert_eq!(tree.depth, depth);
            assert_eq!(tree.tree, expected);
            assert_eq!(tree.root, layer[0]);
            for (i, leaf) in leaves.iter().enumerate() {
                let path = tree.query(i);
                assert_eq!(path[0], *leaf);
                assert!(MerkleTree::<H>::check_with_depth(&tree.root, depth, i, &path));
            }
        }
    }

    #[test]
    fn tagged_layers_match_scalar_framing_and_paths() {
        compare_scalar_tree::<Sha512>();
        compare_scalar_tree::<crate::utils::hash::Shake256Hash>();
        compare_scalar_tree::<crate::utils::hash::Blake3Hash>();
        compare_scalar_tree::<sha2::Sha256>();
    }

    #[test]
    fn shake_multiproof_all_small_subsets() {
        use crate::utils::hash::Shake256Hash as H;
        type Tree = MerkleTree<H>;
        let leaves: Vec<_> = (0u8..8)
            .map(|i| {
                let mut h = H::new();
                h.update_hash_value(&[i]);
                h.output_reset()
            })
            .collect();
        let mut tree = Tree::new();
        tree.generate(&leaves);
        for mask in 1..256 {
            let indices: Vec<usize> = (0..8).filter(|i| mask & (1 << i) != 0).collect();
            let opened: Vec<_> = indices.iter().map(|&i| leaves[i]).collect();
            let mut proof = tree.query_multi(&indices);
            let check =
                |p: &MerkleMultiProof<_>| Tree::check_multi(&tree.root, 3, &indices, &opened, p);
            assert!(check(&proof));
            proof.aux_hashes.push(leaves[0]);
            assert!(!check(&proof));
            proof.aux_hashes.pop();
            if proof.aux_hashes.pop().is_some() {
                assert!(!check(&proof));
            }
        }

        let empty = MerkleMultiProof { aux_hashes: vec![] };
        assert!(Tree::check_multi(&leaves[0], 0, &[0], &leaves[..1], &empty));
        assert!(!Tree::check_multi(&leaves[0], 0, &[], &[], &empty));
        assert!(!Tree::check_multi(
            &tree.root,
            33,
            &[0],
            &leaves[..1],
            &empty
        ));
        let pair = tree.query_multi(&[0, 1]);
        for indices in [[1, 0], [0, 0], [0, 8], [usize::MAX, 0]] {
            assert!(!Tree::check_multi(
                &tree.root,
                3,
                &indices,
                &leaves[..2],
                &pair
            ));
        }
        assert!(!Tree::check_multi(
            &tree.root,
            3,
            &[0, 1],
            &leaves[..1],
            &pair
        ));
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn shake_multiproof_highest_index() {
        use crate::utils::hash::Shake256Hash as H;
        let leaf = <H as Hash>::Output::default();
        let mut root = leaf;
        let mut index = u32::MAX;
        for level in 1..=32 {
            index >>= 1;
            root = H::hash_internal_node(level, index, &leaf, &root);
        }
        let proof = MerkleMultiProof {
            aux_hashes: vec![leaf; 32],
        };
        let check = |i| MerkleTree::<H>::check_multi(&root, 32, &[i], &[leaf], &proof);
        assert!(check(u32::MAX as usize));
        assert!(!check(1usize << 32));
    }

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
