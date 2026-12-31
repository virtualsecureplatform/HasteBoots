//! The PBS source oracles use width-eight projected rows. Parallelize
//! across rows and hash successive row batches in column order. With the
//! cache disabled only the requested windows are recomputed at opening.
use super::*;
use crate::whir::{
    bit_reverse_index, fft_bit_reversed_ntt_serial_from_coeffs, fft_bit_reversed_pruned_rec,
    precompute_dif_twiddles,
};

const WIDTH: usize = 8;
const BATCH: usize = 32;

// Read all eight elements of each cache line before moving to the next
// bit-reversed index. Adjacent loads belong to eight different output runs.
fn encode(plan: &Plan, row: &[F]) -> Vec<F> {
    let n = plan.n;
    assert_eq!(row.len(), plan.k);
    assert!(matches!(plan.kind, Variant::Projected { width: WIDTH }));
    let mut word = fft_bit_reversed_ntt_serial_from_coeffs(row, n, plan.root);
    let bits = n.ilog2() as usize - 3;
    let run = n / 8;
    let mut orbit = vec![F::zero(); n + WIDTH - 1];
    for i in 0..run {
        let base = bit_reverse_index(i, bits) * 8;
        let line = &word[base..base + 8];
        for j in 0..8 {
            orbit[j * run + i] = line[bit_reverse_index(j, 3)];
        }
    }
    orbit.copy_within(0..WIDTH - 1, n);
    for ((out, x), c) in word
        .iter_mut()
        .zip(orbit.windows(WIDTH))
        .zip(plan.weights.chunks_exact(WIDTH - 1))
    {
        *out = (x[0] + F::wide_dot_slice(c, &x[1..])).canonicalized();
    }
    word
}

fn encode_rows(plan: &Plan, rows: &[&[F]]) -> Vec<Vec<F>> {
    rows.par_iter().map(|row| encode(plan, row)).collect()
}

fn streamed(plan: &Plan, rows: &[&[F]]) -> Option<Vec<Digest512>> {
    H::stream_hash_8x_batched(
        plan.n / 8,
        rows.len().div_ceil(BATCH),
        24 + 8 * rows.len(),
        |b| {
            let start = b * BATCH;
            encode_rows(plan, &rows[start..rows.len().min(start + BATCH)])
        },
        |group, update| {
            let mut headers = [[0u8; 24]; 8];
            for (j, bytes) in headers.iter_mut().enumerate() {
                bytes[..8].copy_from_slice(b"PRS-col1");
                bytes[8..16].copy_from_slice(&((8 * group + j) as u64).to_le_bytes());
                bytes[16..].copy_from_slice(&(rows.len() as u64).to_le_bytes());
            }
            update(headers.each_ref().map(|x| x.as_slice()));
        },
        |words, group, update| {
            let mut buf = [[0u8; 8 * BATCH]; 8];
            for (i, word) in words.iter().enumerate() {
                for (j, lane) in buf.iter_mut().enumerate() {
                    lane[i * 8..(i + 1) * 8]
                        .copy_from_slice(&word[group * 8 + j].value().to_le_bytes());
                }
            }
            update(buf.each_ref().map(|x| &x[..8 * words.len()]));
        },
    )
}

pub(super) fn commit(plan: &Plan, rows: &[&[F]], cache: bool) -> Oracle {
    assert!(!rows.is_empty());
    if !cache && rows.len() > BATCH {
        if let Some(leaves) = streamed(plan, rows) {
            let mut tree = MerkleTree::new();
            tree.generate(&leaves);
            return Oracle {
                tree,
                lanes: Vec::new(),
            };
        }
    }
    // The scalar SHAKE backend has no streaming interface. Preserve the
    // same cache policy and leaf bytes on those hosts.
    let mut oracle = Oracle::commit(encode_rows(plan, rows));
    if !cache {
        oracle.lanes.clear();
    }
    oracle
}

pub(super) fn query(plan: &Plan, rows: &[&[F]], ids: &[usize]) -> Vec<Vec<F>> {
    // Each queried symbol needs the evaluations in one cyclic window.
    // Translate once to the bit-reversed order of the pruned DIF kernel.
    let bits = plan.n.ilog2() as usize;
    let position = |id: usize, j: usize| bit_reverse_index((id + j) & (plan.n - 1), bits);
    let mut want = Vec::with_capacity(ids.len() * WIDTH);
    for &id in ids {
        want.extend((0..WIDTH).map(|j| position(id, j)));
    }
    want.sort_unstable();
    want.dedup();
    let gather = ids
        .iter()
        .map(|&id| {
            std::array::from_fn::<_, WIDTH, _>(|j| want.binary_search(&position(id, j)).unwrap())
        })
        .collect::<Vec<_>>();
    let twiddles = precompute_dif_twiddles(plan.n, plan.root);
    let scratch_len = ((plan.n / plan.k).ilog2() as usize + 3) * plan.k + 64;
    rows.par_iter()
        .map_init(
            || (vec![F::zero(); scratch_len], Vec::with_capacity(want.len())),
            |(scratch, values), row| {
                values.clear();
                fft_bit_reversed_pruned_rec(
                    *row, plan.n, 1, 0, &want, 1, plan.root, &twiddles, scratch, values,
                );
                ids.iter()
                    .zip(&gather)
                    .map(|(&id, indices)| {
                        let x = indices.map(|i| values[i]);
                        let (_, weights, _) = plan.window(id);
                        (x[0] + F::wide_dot_slice(weights, &x[1..])).canonicalized()
                    })
                    .collect()
            },
        )
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_and_streamed_rows_match_the_reference_oracle() {
        let mut rng = StdRng::seed_from_u64(712);
        // A partial last batch, adjacent queries, overlap and wraparound.
        for (k, count) in [(2048, BATCH + 3), (1 << 18, 1)] {
            let plan = Plan::new(k, 4, Variant::Projected { width: WIDTH }, &mut rng);
            let message = (0..k * count)
                .map(|_| F::random(&mut rng))
                .collect::<Vec<_>>();
            let rows = message.chunks_exact(k).collect::<Vec<_>>();
            let oracle = Oracle::commit(rows.par_iter().map(|row| plan.encode(row)).collect());
            let cached = commit(&plan, &rows, true);
            assert_eq!(cached.tree.root, oracle.tree.root);
            assert_eq!(cached.lanes, oracle.lanes);
            let lean = commit(&plan, &rows, false);
            assert!(lean.lanes.is_empty());
            assert_eq!(lean.tree.root, oracle.tree.root);
            let mut ids = (0..210).map(|i| i * 3779 % plan.n).collect::<Vec<_>>();
            ids.extend([1, 2, 3, plan.n - 2, plan.n - 1]);
            ids.sort_unstable();
            ids.dedup();
            for (word, values) in oracle.lanes.iter().zip(query(&plan, &rows, &ids)) {
                assert_eq!(values, ids.iter().map(|&i| word[i]).collect::<Vec<_>>());
            }
        }
    }
}
