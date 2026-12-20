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
