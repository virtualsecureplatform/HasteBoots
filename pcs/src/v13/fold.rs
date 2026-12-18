//! Native four-lane fold. Each row is consumed in place in low-bit-first order.
use algebra::modulus::GoldilocksModulus;
use algebra::reduce::{AddReduce, MulReduce};

/// Four raw Goldilocks words in lane order.
pub type Cell = [u64; 4];
/// Matrices for the zero and one children, in row-major order.
pub type Weights = [[Cell; 4]; 2];

#[inline]
fn lane_mac(acc: u64, x: u64, y: u64) -> u64 {
    acc.add_reduce(x.mul_reduce(y, GoldilocksModulus), GoldilocksModulus)
}

#[inline]
fn dot(m: &Cell, x: &Cell, acc: u64) -> u64 {
    let a = lane_mac(acc, m[0], x[0]);
    let b = lane_mac(a, m[1], x[1]);
    let c = lane_mac(b, m[2], x[2]);
    lane_mac(c, m[3], x[3])
}

#[inline]
fn combine(pair: &Weights, x: &Cell, y: &Cell) -> Cell {
    [
        dot(&pair[1][0], y, dot(&pair[0][0], x, 0)),
        dot(&pair[1][1], y, dot(&pair[0][1], x, 0)),
        dot(&pair[1][2], y, dot(&pair[0][2], x, 0)),
        dot(&pair[1][3], y, dot(&pair[0][3], x, 0)),
    ]
}

fn round(cells: &mut [Cell], pair: &Weights, count: usize) {
    let mut i = 0;
    while i < count {
        cells[i] = combine(pair, &cells[2 * i], &cells[2 * i + 1]);
        i += 1;
    }
}

/// Evaluate one row. The active prefix halves after each matrix pair.
/// Reject zero cells, an incorrect query depth or more than 2^18 words.
pub fn evaluate(cells: &mut [Cell], query: &[Weights]) -> Option<Cell> {
    if query.len() > 16 || cells.len() != 1usize << query.len() {
        return None;
    }
    let mut active = cells.len();
    let mut i = 0;
    while i < query.len() {
        active /= 2;
        round(cells, &query[i], active);
        i += 1;
    }
    Some(cells[0])
}

pub(super) fn bank<const N: usize, const R: usize>(
    mut rows: [Vec<Cell>; R],
    query: &[Weights],
) -> Option<[u64; N]> {
    if N / 4 != R || N % 4 != 0 {
        return None;
    }
    let mut out = [0; N];
    let mut i = 0;
    while i < R {
        let v = match evaluate(&mut rows[i], query) {
            Some(v) => v,
            None => return None,
        };
        out[4 * i] = v[0];
        out[4 * i + 1] = v[1];
        out[4 * i + 2] = v[2];
        out[4 * i + 3] = v[3];
        i += 1;
    }
    Some(out)
}
