//! Produce the exact symbols saved at one WHIR leaf and hash those
//! same words. The row transforms and the ordered parallel map can
//! run independently on different workers.
use super::{ForkOracle, body::Hash, leaf_hash, merkle::Word};

#[inline]
fn quad<T: Word>(row: &[T], start: usize) -> [u64; 4] {
    [
        row[start].canonical(),
        row[start + 1].canonical(),
        row[start + 2].canonical(),
        row[start + 3].canonical(),
    ]
}

#[inline]
pub(crate) fn base<D: ForkOracle, T: Word>(prefix: &D, row: &[T], i: usize) -> ([u64; 4], Hash) {
    let words = quad(row, 4 * i);
    let hash = leaf_hash::base(prefix, i as u64, &words);
    (words, hash)
}

/// The mask stores four consecutive evaluations of lane 0, then lane 1,
/// lane 2 and lane 3. This differs from the quartic extension order.
#[inline]
fn lane_major<T: Word>(lanes: &[Vec<T>], start: usize) -> [u64; 16] {
    let a = quad(&lanes[0], start);
    let b = quad(&lanes[1], start);
    let c = quad(&lanes[2], start);
    let d = quad(&lanes[3], start);
    [
        a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3], d[0], d[1], d[2],
        d[3],
    ]
}

#[inline]
pub(crate) fn mask<D: ForkOracle, T: Word>(
    prefix: &D,
    lanes: &[Vec<T>],
    i: usize,
) -> ([u64; 16], Hash) {
    let words = lane_major(lanes, 4 * i);
    let hash = leaf_hash::mask(prefix, i as u64, &words);
    (words, hash)
}

#[inline]
fn quartic<T: Word>(lanes: &[Vec<T>], pos: usize) -> [u64; 4] {
    [
        lanes[0][pos].canonical(),
        lanes[1][pos].canonical(),
        lanes[2][pos].canonical(),
        lanes[3][pos].canonical(),
    ]
}

#[inline]
pub(crate) fn extension<D: ForkOracle, T: Word, const W: usize>(
    prefix: &D,
    lanes: &[Vec<T>],
    i: usize,
) -> ([[u64; 4]; W], Hash) {
    let mut words = [[0; 4]; W];
    let start = W * i;
    let mut j = 0;
    while j < W {
        words[j] = quartic(lanes, start + j);
        j += 1;
    }
    let hash = leaf_hash::extension(prefix, i as u64, &words);
    (words, hash)
}
