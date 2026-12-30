//! Public weight binding for the recursive experiment. Mode selection is
//! local to prover and verifier. No proof-supplied digest is accepted.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Binding {
    Direct,
    Chunked,
}

// Keep the digest and the exact immutable slice together, including when
// amortizing preparation across statements with different roots.
pub(super) struct Prepared<'a> {
    weights: &'a [E],
    digest: Option<Digest512>,
}

impl Binding {
    pub(super) fn prepare(self, weights: &[E]) -> Prepared<'_> {
        let digest = match self {
            Self::Direct => None,
            Self::Chunked => Some(weight_digest(weights)),
        };
        Prepared { weights, digest }
    }
}

impl Prepared<'_> {
    pub(super) fn values(&self) -> &[E] {
        self.weights
    }
    pub(super) fn absorb(&self, tape: &mut Tape) {
        match self.digest {
            None => tape.fields(1, self.weights),
            Some(digest) => tape.bind(13, digest.as_ref()),
        }
    }
}

const BLOCK: usize = 256;

fn encode_block(i: usize, values: &[E], buf: &mut Vec<u8>) {
    buf.clear();
    buf.extend_from_slice(b"hayate/prs/weight-block/v2");
    buf.extend_from_slice(&(i as u64).to_le_bytes());
    buf.extend_from_slice(&(values.len() as u64).to_le_bytes());
    for x in values {
        pack(x.as_base_slice(), buf);
    }
}

fn hash_block(i: usize, values: &[E]) -> Digest512 {
    let mut bytes = Vec::new();
    encode_block(i, values, &mut bytes);
    let mut h = H::new();
    h.update_hash_value(&bytes);
    h.output_reset()
}

fn header(len: usize) -> H {
    let mut h = H::new();
    h.update_hash_value(b"hayate/prs/weight-vector/v2");
    for n in [E::D, BLOCK, len] {
        h.update_hash_value(&(n as u64).to_le_bytes());
    }
    h
}

fn weight_digest(weights: &[E]) -> Digest512 {
    let mut h = header(weights.len());
    let batches = weights.par_chunks_exact(BLOCK * 8);
    let tail = batches.remainder();
    // Indexed collection preserves the order regardless of worker count.
    let hashes: Vec<_> = batches
        .enumerate()
        .map_init(
            || std::array::from_fn::<_, 8, _>(|_| Vec::with_capacity(BLOCK * 8 * E::D + 64)),
            |buffers, (group, batch)| {
                for (j, (buf, block)) in buffers
                    .iter_mut()
                    .zip(batch.chunks_exact(BLOCK))
                    .enumerate()
                {
                    encode_block(group * 8 + j, block, buf);
                }
                H::hash_8x(buffers.each_ref().map(Vec::as_slice))
            },
        )
        .collect();
    for digest in hashes.iter().flatten() {
        h.update_hash_value(digest.as_ref());
    }
    for (j, chunk) in tail.chunks(BLOCK).enumerate() {
        h.update_hash_value(hash_block(hashes.len() * 8 + j, chunk).as_ref());
    }
    h.output_reset()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_digest_agrees_with_serial_including_tails() {
        let mut rng = StdRng::seed_from_u64(333);
        let w: Vec<E> = (0..17 * BLOCK + 1).map(|_| E::random(&mut rng)).collect();
        for n in [
            0,
            1,
            BLOCK - 1,
            BLOCK,
            8 * BLOCK - 1,
            8 * BLOCK,
            8 * BLOCK + 1,
            w.len(),
        ] {
            let mut h = header(n);
            for (j, block) in w[..n].chunks(BLOCK).enumerate() {
                h.update_hash_value(hash_block(j, block).as_ref());
            }
            assert_eq!(weight_digest(&w[..n]), h.output_reset());
        }
    }
}
