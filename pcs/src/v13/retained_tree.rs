//! Retain each WHIR layer for the later compact opening. Registration
//! trees use the same ordered pair hashing operation and release layers.
use super::{body::Hash, whir_gather, whir_nodes};

/// Hash all adjacent pairs in index order without consuming the children.
pub(crate) trait Parents<D> {
    fn parents(&self, domain: &D, level: u8, children: &Vec<Hash>) -> Vec<Hash>;
}

pub(crate) struct Tree<T> {
    pub(crate) cells: Vec<T>,
    pub(crate) layers: Vec<Vec<Hash>>,
}

pub(crate) fn assemble<T, D, P: Parents<D>>(
    pool: &P,
    domain: &D,
    depth: usize,
    cells: Vec<T>,
    leaves: Vec<Hash>,
) -> Tree<T> {
    let mut layers = Vec::with_capacity(depth + 1);
    layers.push(leaves);
    let mut i = 0;
    while i < depth {
        let next = pool.parents(domain, (i + 1) as u8, &layers[i]);
        layers.push(next);
        i += 1;
    }
    Tree { cells, layers }
}

impl<T: Copy> Tree<T> {
    pub(crate) fn root(&self, depth: usize) -> Hash {
        self.layers[depth][0]
    }

    pub(crate) fn opening(
        &self,
        indices: &Vec<usize>,
        schedule: &Vec<Vec<usize>>,
    ) -> (Vec<T>, Vec<Hash>) {
        (
            whir_gather(&self.cells, indices, Vec::with_capacity(indices.len())),
            whir_nodes(&self.layers, schedule),
        )
    }
}

/// A transformed row or a set of four transformed lanes. The extracted
/// implementation chooses both the prefix and the order of the words.
pub(crate) trait Source<D, T> {
    fn seed(&self, domain: &D) -> D;
    fn at(&self, prefix: &D, i: usize) -> (T, Hash);
}

/// The runtime applies Source::at to indices 0..count in order, then
/// releases the transformed rows before the first parent pass.
pub(crate) trait Map<D, T, S: Source<D, T>> {
    fn map(&self, prefix: &D, source: S, count: usize) -> (Vec<T>, Vec<Hash>);
}

pub(crate) fn commit<D, T, S: Source<D, T>, P: Parents<D> + Map<D, T, S>>(
    pool: &P,
    domain: &D,
    depth: usize,
    source: S,
) -> Tree<T> {
    let prefix = source.seed(domain);
    let (cells, hashes) = pool.map(&prefix, source, 1 << depth);
    assemble(pool, domain, depth, cells, hashes)
}

use super::{
    ForkOracle, leaf_hash, leaf_pack,
    merkle::{Prefix, Word},
};

pub(crate) struct Base<Z> {
    pub(crate) row: Vec<Z>,
}

pub(crate) struct Mask<Z> {
    pub(crate) lanes: Vec<Vec<Z>>,
}

pub(crate) struct Extension<Z> {
    pub(crate) round: u8,
    pub(crate) lanes: Vec<Vec<Z>>,
}

impl<D: Prefix + ForkOracle, Z: Word> Source<D, [u64; 4]> for Base<Z> {
    fn seed(&self, domain: &D) -> D {
        leaf_hash::base_seed(domain)
    }

    #[inline]
    fn at(&self, prefix: &D, i: usize) -> ([u64; 4], Hash) {
        leaf_pack::base(prefix, &self.row, i)
    }
}

impl<D: Prefix + ForkOracle, Z: Word> Source<D, [u64; 16]> for Mask<Z> {
    fn seed(&self, domain: &D) -> D {
        leaf_hash::mask_seed(domain)
    }

    #[inline]
    fn at(&self, prefix: &D, i: usize) -> ([u64; 16], Hash) {
        leaf_pack::mask(prefix, &self.lanes, i)
    }
}

impl<D: Prefix + ForkOracle, Z: Word, const W: usize> Source<D, [[u64; 4]; W]> for Extension<Z> {
    fn seed(&self, domain: &D) -> D {
        leaf_hash::extension_seed(domain, self.round)
    }

    #[inline]
    fn at(&self, prefix: &D, i: usize) -> ([[u64; 4]; W], Hash) {
        leaf_pack::extension(prefix, &self.lanes, i)
    }
}
