//! Sparse Merkle verification for projected openings. The existing
//! hash_internal_nodes_8x helper assumes consecutive parent indices.
//! Here each lane must carry its actual index.
use super::*;

fn hash_groups<const N: usize>(inputs: &[[u8; N]]) -> Vec<Digest512> {
    let mut result = Vec::with_capacity(inputs.len());
    let mut chunks = inputs.chunks_exact(8);
    for group in &mut chunks {
        result.extend(H::hash_8x(std::array::from_fn(|i| group[i].as_slice())));
    }
    for bytes in chunks.remainder() {
        let mut h = H::new();
        h.update_hash_value(bytes);
        result.push(h.output_reset());
    }
    result
}

fn leaves(ids: &[usize], symbols: &[F], width: usize) -> Vec<Digest512> {
    let mut hashes = Vec::with_capacity(ids.len());
    let mut buffers: [Vec<u8>; 8] = std::array::from_fn(|_| Vec::with_capacity(24 + width * 8));
    for (group, columns) in ids.chunks(8).zip(symbols.chunks(8 * width)) {
        if group.len() == 8 {
            for ((buf, &i), col) in buffers
                .iter_mut()
                .zip(group)
                .zip(columns.chunks_exact(width))
            {
                buf.clear();
                buf.extend_from_slice(b"PRS-col1");
                buf.extend_from_slice(&(i as u64).to_le_bytes());
                buf.extend_from_slice(&(width as u64).to_le_bytes());
                pack(col, buf);
            }
            hashes.extend(H::hash_8x(buffers.each_ref().map(Vec::as_slice)));
        } else {
            hashes.extend(
                group
                    .iter()
                    .zip(columns.chunks_exact(width))
                    .map(|(&i, c)| leaf_hash(i, c)),
            );
        }
    }
    hashes
}

pub(super) fn authenticate(
    opening: &Opening,
    root: &Digest512,
    depth: usize,
    ids: &[usize],
    width: usize,
) -> bool {
    if depth > 32
        || depth >= usize::BITS as usize
        || ids.is_empty()
        || ids[ids.len() - 1] >= 1usize << depth
        || ids.windows(2).any(|p| p[0] >= p[1])
        || width == 0
        || width.checked_mul(ids.len()) != Some(opening.symbols.len())
    {
        return false;
    }
    let mut positions = ids.to_vec();
    let mut hashes = leaves(ids, &opening.symbols, width);
    let mut aux = opening.path.aux_hashes.iter();
    let mut inputs = Vec::with_capacity(ids.len());
    for level in 1..=depth {
        inputs.clear();
        let mut i = 0;
        while i < positions.len() {
            let index = positions[i];
            let node = &hashes[i];
            i += 1;
            let (left, right) = if index % 2 == 0 && positions.get(i) == Some(&(index + 1)) {
                i += 1;
                (node, &hashes[i - 1])
            } else {
                let Some(other) = aux.next() else {
                    return false;
                };
                if index % 2 == 0 {
                    (node, other)
                } else {
                    (other, node)
                }
            };
            let parent = index / 2;
            positions[inputs.len()] = parent;
            let mut bytes = [0u8; 134];
            bytes[0] = 1;
            bytes[1] = level as u8;
            bytes[2..6].copy_from_slice(&(parent as u32).to_le_bytes());
            bytes[6..70].copy_from_slice(left.as_ref());
            bytes[70..].copy_from_slice(right.as_ref());
            inputs.push(bytes);
        }
        positions.truncate(inputs.len());
        hashes = hash_groups(&inputs);
    }
    aux.next().is_none() && positions == [0] && hashes.as_slice() == std::slice::from_ref(root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_paths_match_scalar_checker() {
        let mut rng = StdRng::seed_from_u64(730);
        let oracle = Oracle::commit(
            (0..8)
                .map(|_| (0..256).map(|_| F::random(&mut rng)).collect())
                .collect(),
        );
        let root = oracle.tree.root;
        for n in [1, 7, 8, 9, 16, 31, 66, 127, 256] {
            let mut ids: Vec<_> = (0..n).map(|i| i * 73 % 256).collect();
            ids.sort_unstable();
            let mut proof = oracle.open(&ids);
            let reference: Vec<_> = ids
                .iter()
                .zip(proof.symbols.chunks_exact(8))
                .map(|(&i, c)| leaf_hash(i, c))
                .collect();
            assert_eq!(reference, leaves(&ids, &proof.symbols, 8));
            let check = |p: &Opening, want| {
                assert_eq!(
                    MerkleTree::<H>::check_multi(&root, 8, &ids, &reference, &p.path),
                    want
                );
                assert_eq!(authenticate(p, &root, 8, &ids, 8), want);
            };
            check(&proof, true);
            proof.path.aux_hashes.push(root);
            check(&proof, false);
            proof.path.aux_hashes.pop();
            if !proof.path.aux_hashes.is_empty() {
                proof.path.aux_hashes[0] = root;
                check(&proof, false);
                proof.path.aux_hashes.pop();
                check(&proof, false);
            }
        }
        let p = oracle.open(&[1, 3]);
        for ids in [[1, 1], [3, 1], [1, 256]] {
            assert!(!authenticate(&p, &root, 8, &ids, 8));
        }
    }
}
