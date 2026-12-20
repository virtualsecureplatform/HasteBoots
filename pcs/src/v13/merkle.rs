//! Common Merkle framing for registration, local proving and verification.

use super::{ForkOracle, body::Hash, groups::put, parent};

/// Every parent binds both its level and its location. The payload is
/// fixed-width, so no intermediate allocation is needed even in verification.
pub(crate) fn join<D: ForkOracle>(
    domain: &D,
    level: u8,
    index: u32,
    left: &Hash,
    right: &Hash,
) -> Hash {
    let (tag, offset) = parent(level, index);
    let mut input = [0u8; 134];
    let i = put(&mut input, 0, &tag);
    let i = put(&mut input, i, &offset);
    let i = put(&mut input, i, left);
    put(&mut input, i, right);
    domain.read64(&input)
}

/// A cloned domain state after absorbing the given bytes.
pub(crate) trait Prefix: Sized {
    fn absorb(&self, input: &[u8]) -> Self;
}

/// Prepare the common part once per tree, before parallel leaf hashing.
pub(crate) fn seed<D: Prefix>(domain: &D, tag: &[u8; 4], context: &Hash) -> D {
    let mut head = [0u8; 68];
    let i = put(&mut head, 0, tag);
    put(&mut head, i, context);
    domain.absorb(&head)
}

pub(crate) trait Word {
    fn canonical(&self) -> u64;
}

/// Retained by a Rayon worker. Every byte is overwritten for each leaf.
pub(crate) fn scratch(rows: usize, width: usize) -> Vec<u8> {
    vec![0u8; 16 + 8 * (rows * width)]
}

fn block<T: Word>(values: &[T], buf: &mut [u8], mut pos: usize) -> usize {
    let mut j = 0;
    while j < values.len() {
        pos = put(buf, pos, &values[j].canonical().to_le_bytes());
        j += 1;
    }
    pos
}

/// The i-th leaf reads the same contiguous block from each encoded row.
pub(crate) fn leaf<D: ForkOracle, T: Word>(
    prefix: &D,
    rows: &[Vec<T>],
    width: usize,
    i: usize,
    buf: &mut [u8],
) -> Hash {
    let (location, count) = super::leaf_words(i as u64, (rows.len() * width) as u64);
    let pos = put(buf, 0, &location);
    let mut pos = put(buf, pos, &count);
    let start = i * width;
    let end = start + width;
    let mut r = 0;
    while r < rows.len() {
        pos = block(&rows[r][start..end], buf, pos);
        r += 1;
    }
    prefix.read64(&buf[0..pos])
}
