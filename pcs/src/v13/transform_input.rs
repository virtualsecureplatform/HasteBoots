//! Gather the coefficient buffers consumed by the WHIR transforms.
//! Every worker owns its input. Lanes are numbered by the wire order.
use super::{
    ForkOracle,
    accumulator::Word,
    merkle::{Prefix, Word as Canonical},
    retained_tree::{self, Map, Parents, Tree},
};

pub(crate) trait Columns {
    fn cells(&self) -> usize;
    fn at(&self, lane: usize, i: usize) -> u64;
}

pub(crate) struct Base<'a>(pub(crate) &'a [u64; 32768]);
pub(crate) struct Mask<'a>(pub(crate) &'a [u64; 131072]);
pub(crate) struct Extension<'a>(pub(crate) &'a [[u64; 4]]);

impl Columns for Base<'_> {
    #[inline]
    fn cells(&self) -> usize {
        32768
    }
    #[inline]
    fn at(&self, _: usize, i: usize) -> u64 {
        self.0[i]
    }
}

impl Columns for Mask<'_> {
    #[inline]
    fn cells(&self) -> usize {
        32768
    }
    #[inline]
    fn at(&self, lane: usize, i: usize) -> u64 {
        self.0[4 * i + lane]
    }
}

impl Columns for Extension<'_> {
    #[inline]
    fn cells(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn at(&self, lane: usize, i: usize) -> u64 {
        self.0[i][lane]
    }
}

/// One allocation per transform input. All coefficients are read before
/// the in-place interpolation may overwrite the buffer.
#[inline]
pub(crate) fn gather<T: Word, C: Columns>(source: &C, lane: usize) -> Vec<T> {
    let n = source.cells();
    let mut row = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        row.push(T::from_word(source.at(lane, i)));
        i += 1;
    }
    row
}

pub(crate) trait Transform<T> {
    fn encode(&self, row: Vec<T>, depth: u32, width: usize) -> Vec<T>;
}

#[inline]
pub(crate) fn symbols<T: Word, C: Columns, E: Transform<T>>(
    plan: &E,
    source: &C,
    lane: usize,
    depth: usize,
    width: usize,
) -> Vec<T> {
    plan.encode(gather(source, lane), depth as u32, width)
}

/// Run symbols on the four lanes independently and collect in index order.
pub(crate) trait Four<T, C: Columns> {
    fn four(&self, source: &C, depth: usize, width: usize) -> Vec<Vec<T>>;
}

pub(crate) fn base<D, T, P>(pool: &P, domain: &D, row: &[u64; 32768]) -> Tree<[u64; 4]>
where
    D: Prefix + ForkOracle,
    T: Word + Canonical,
    P: Transform<T> + Parents<D> + Map<D, [u64; 4], retained_tree::Base<T>>,
{
    let row = symbols(pool, &Base(row), 0, 15, 4);
    retained_tree::commit(pool, domain, 15, retained_tree::Base { row })
}

pub(crate) fn mask<'a, D, T, P>(pool: &P, domain: &D, row: &'a [u64; 131072]) -> Tree<[u64; 16]>
where
    D: Prefix + ForkOracle,
    T: Word + Canonical,
    P: Four<T, Mask<'a>> + Parents<D> + Map<D, [u64; 16], retained_tree::Mask<T>>,
{
    let lanes = pool.four(&Mask(row), 15, 4);
    retained_tree::commit(pool, domain, 15, retained_tree::Mask { lanes })
}

pub(crate) fn extension<'a, D, T, P, const W: usize>(
    pool: &P,
    domain: &D,
    depth: usize,
    round: u8,
    row: &'a [[u64; 4]],
) -> Tree<[[u64; 4]; W]>
where
    D: Prefix + ForkOracle,
    T: Word + Canonical,
    P: Four<T, Extension<'a>> + Parents<D> + Map<D, [[u64; 4]; W], retained_tree::Extension<T>>,
{
    let lanes = pool.four(&Extension(row), depth, W);
    retained_tree::commit(
        pool,
        domain,
        depth,
        retained_tree::Extension { round, lanes },
    )
}
