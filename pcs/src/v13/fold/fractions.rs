//! Arithmetic of the registered fractional GKR writer. Children are
//! [p(0), p(1), q(0), q(1)]. The lower address bit is always folded first.

use super::super::veil::{gate_product, horner};
use super::{
    Auxiliary, Cell, LookupGroup, gate_add, gate_difference, gate_line, gate_pad, gate_scale,
    lookup_inverse,
};

pub(crate) type Row = [Cell; 4];
pub(crate) type Pair = (Cell, Cell);
pub(crate) type Samples = (Pair, Pair, Pair);

// Groups arrive in first-occurrence order. The native histogram bins
// already index the concatenation, including the shared tables.
pub(crate) fn denominators(groups: &[LookupGroup], width: usize) -> Option<Vec<Cell>> {
    let mut out = Vec::with_capacity(width);
    let mut g = 0;
    while g < groups.len() {
        let group = &groups[g];
        if group.start != out.len() || group.denominators.len() > width - out.len() {
            return None;
        }
        let mut j = 0;
        while j < group.denominators.len() {
            out.push(group.denominators[j]);
            j += 1;
        }
        g += 1;
    }
    if out.len() == width { Some(out) } else { None }
}

#[inline]
pub(crate) fn node(r: Row) -> Pair {
    let p = gate_product(r[0], r[3], gate_product(r[1], r[2], [0; 4]));
    (p, gate_product(r[2], r[3], [0; 4]))
}

// All native positions are active, including comparisons against zero
// padding. This eliminates two multiplications for every leaf pair.
#[inline]
fn leaf(q: Pair) -> Pair {
    (gate_add(q.0, q.1), gate_product(q.0, q.1, [0; 4]))
}

#[inline]
fn siblings(a: Pair, b: Pair) -> Row {
    [a.0, b.0, a.1, b.1]
}

pub(crate) fn bottom(rows: &[Pair]) -> Vec<Row> {
    let mut out = Vec::with_capacity(rows.len() / 2);
    let mut i = 0;
    while i < rows.len() / 2 {
        out.push(siblings(leaf(rows[2 * i]), leaf(rows[2 * i + 1])));
        i += 1;
    }
    out
}

pub(crate) fn ascend(rows: &[Row]) -> Vec<Row> {
    let mut out = Vec::with_capacity(rows.len() / 2);
    let mut i = 0;
    while i < rows.len() / 2 {
        out.push(siblings(node(rows[2 * i]), node(rows[2 * i + 1])));
        i += 1;
    }
    out
}

pub(crate) fn masked(aux: &Auxiliary, off: usize, r: Row) -> Row {
    [
        gate_add(r[0], gate_pad(aux, off)),
        gate_add(r[1], gate_pad(aux, off + 4)),
        gate_add(r[2], gate_pad(aux, off + 8)),
        gate_add(r[3], gate_pad(aux, off + 12)),
    ]
}

// The two copies meet at the root. Use the inverse of the product
// for the rational sum as well as the inverse witness.
pub(crate) fn header(aux: &Auxiliary, off: usize, r: Row) -> Option<(Row, Cell, Cell, Cell)> {
    let root = node(r);
    let row = siblings(root, root);
    let (p, den) = node(row);
    if (den[0] | den[1] | den[2] | den[3]) == 0 {
        return None;
    }
    let inv = lookup_inverse(den);
    let sum = gate_product(p, inv, gate_pad(aux, off + 16));
    let d = gate_add(den, gate_pad(aux, off + 20));
    let z = gate_add(inv, gate_pad(aux, off + 24));
    Some((masked(aux, off, row), sum, d, z))
}

// Expand a suffix equality table at the low end, preserving the
// previous table for the next round. The duplicate bit sums to one.
pub(crate) fn suffix(previous: &[Cell], z: Cell) -> Vec<Cell> {
    let mut next = Vec::with_capacity(2 * previous.len());
    let mut i = 0;
    while i < previous.len() {
        let w = previous[i];
        let right = gate_product(w, z, [0; 4]);
        next.push(gate_difference(w, right));
        next.push(right);
        i += 1;
    }
    next
}

#[inline]
fn accumulate(acc: Pair, w: Cell, v: Pair) -> Pair {
    (gate_product(w, v.0, acc.0), gate_product(w, v.1, acc.1))
}

#[inline]
fn difference(lo: Row, hi: Row) -> Row {
    [
        gate_difference(hi[0], lo[0]),
        gate_difference(hi[1], lo[1]),
        gate_difference(hi[2], lo[2]),
        gate_difference(hi[3], lo[3]),
    ]
}

// Sum the quadratic at 0, 1 and infinity. The last entry is the
// coefficient of X^2. This needs no challenge-dependent division.
pub(crate) fn samples(rows: &[Row], weights: &[Cell]) -> Samples {
    let zero = ([0; 4], [0; 4]);
    let mut acc = (zero, zero, zero);
    let mut i = 0;
    while i < weights.len() {
        let w = weights[i];
        let lo = rows[2 * i];
        let hi = rows[2 * i + 1];
        acc.0 = accumulate(acc.0, w, node(lo));
        acc.1 = accumulate(acc.1, w, node(hi));
        acc.2 = accumulate(acc.2, w, node(difference(lo, hi)));
        i += 1;
    }
    acc
}

pub(crate) fn leaf_samples(rows: &[Pair], weights: &[Cell]) -> Samples {
    let zero = ([0; 4], [0; 4]);
    let mut acc = (zero, zero, zero);
    let mut i = 0;
    while i < weights.len() {
        let w = weights[i];
        let lo = rows[2 * i];
        let hi = rows[2 * i + 1];
        acc.0 = accumulate(acc.0, w, leaf(lo));
        acc.1 = accumulate(acc.1, w, leaf(hi));
        let a = gate_difference(hi.0, lo.0);
        let b = gate_difference(hi.1, lo.1);
        acc.2.1 = gate_product(w, gate_product(a, b, [0; 4]), acc.2.1);
        i += 1;
    }
    acc
}

// A single row represents both values of the highest address bit.
pub(crate) fn repeated(row: Row) -> Samples {
    let v = node(row);
    (v, v, ([0; 4], [0; 4]))
}

pub(crate) fn leaf_row(q: Pair) -> Row {
    [[1, 0, 0, 0], [1, 0, 0, 0], q.0, q.1]
}

pub(crate) fn bind(rows: &mut [Row], count: usize, x: Cell) {
    let mut i = 0;
    while i < count {
        let a = rows[2 * i];
        let b = rows[2 * i + 1];
        rows[i] = [
            gate_line(a[0], b[0], x),
            gate_line(a[1], b[1], x),
            gate_line(a[2], b[2], x),
            gate_line(a[3], b[3], x),
        ];
        i += 1;
    }
}

pub(crate) fn bind_leaf(rows: &mut [Pair], count: usize, x: Cell) {
    let mut i = 0;
    while i < count {
        let a = rows[2 * i];
        let b = rows[2 * i + 1];
        rows[i] = (gate_line(a.0, b.0, x), gate_line(a.1, b.1, x));
        i += 1;
    }
}

#[inline]
fn batch(alpha: Cell, v: Pair, acc: Cell) -> Cell {
    gate_product(alpha, gate_product(alpha, acc, v.1), v.0)
}

// Reverse Horner gives powers alpha^(2i) on p and alpha^(2i+1) on q.
pub(crate) fn combine(alpha: Cell, values: &[Samples]) -> (Cell, Cell, Cell) {
    let mut a = [0; 4];
    let mut b = [0; 4];
    let mut c = [0; 4];
    let mut i = values.len();
    while i > 0 {
        i -= 1;
        let v = values[i];
        a = batch(alpha, v.0, a);
        b = batch(alpha, v.1, b);
        c = batch(alpha, v.2, c);
    }
    (a, b, c)
}

// Multiply the combined quadratic by the affine equality factor.
pub(crate) fn cubic(eq: Cell, z: Cell, values: (Cell, Cell, Cell)) -> Row {
    let right = gate_product(eq, z, [0; 4]);
    let left = gate_difference(eq, right);
    let slope = gate_difference(right, left);
    let (a, end, c) = values;
    let b = gate_difference(gate_difference(end, a), c);
    [
        gate_product(left, a, [0; 4]),
        gate_product(left, b, gate_product(slope, a, [0; 4])),
        gate_product(left, c, gate_product(slope, b, [0; 4])),
        gate_product(slope, c, [0; 4]),
    ]
}

// Prefix contains the constant and the mask terms at earlier challenges.
// Each future positive power is one on half of the Boolean suffix.
pub(crate) fn blind(
    aux: &Auxiliary,
    off: usize,
    end: usize,
    prefix: Cell,
    zk: Cell,
    count: u64,
    p: Row,
) -> Row {
    let mut tail = [0; 4];
    let mut i = off + 12;
    while i < end {
        tail = gate_add(tail, gate_pad(aux, i));
        i += 4;
    }
    let constant = gate_add(prefix, gate_scale(tail, 0x7fff_ffff_8000_0001));
    let scale = gate_scale(zk, count);
    [
        gate_product(scale, constant, p[0]),
        gate_product(scale, gate_pad(aux, off), p[1]),
        gate_product(scale, gate_pad(aux, off + 4), p[2]),
        gate_product(scale, gate_pad(aux, off + 8), p[3]),
    ]
}

pub(crate) fn advance(
    aux: &Auxiliary,
    off: usize,
    prefix: Cell,
    eq: Cell,
    z: Cell,
    x: Cell,
) -> Pair {
    let mask = horner(
        x,
        [0; 4],
        gate_pad(aux, off),
        gate_pad(aux, off + 4),
        gate_pad(aux, off + 8),
        prefix,
    );
    let factor = gate_line(gate_difference([1, 0, 0, 0], z), z, x);
    (mask, gate_product(eq, factor, [0; 4]))
}

pub(crate) fn initial(aux: &Auxiliary, base: usize) -> Cell {
    gate_pad(aux, base)
}

// Put the shallowest layer at the end for subsequent in-place consumption.
pub(crate) fn levels(leaves: &[Pair], depth: usize) -> Vec<Vec<Row>> {
    let mut levels = Vec::with_capacity(depth);
    let mut current = bottom(leaves);
    while current.len() > 1 {
        let next = ascend(&current);
        levels.push(current);
        current = next;
    }
    levels.push(current);
    levels
}

// Pop once per bind. The empty marker retains the repeated high bit.
pub(crate) fn weights(point: &[Cell]) -> Vec<Vec<Cell>> {
    let mut stack = Vec::with_capacity(point.len());
    stack.push(Vec::new());
    if point.len() > 1 {
        let mut current = Vec::with_capacity(1);
        current.push([1, 0, 0, 0]);
        let mut i = point.len() - 1;
        while i > 1 {
            i -= 1;
            let next = suffix(&current, point[i]);
            stack.push(current);
            current = next;
        }
        stack.push(current);
    }
    stack
}

// Layout::regions checks the entire auxiliary interval before the first
// header. All of these displacements are in base-field words.
pub(crate) fn header_base(base: usize, rounds: usize, depth: usize) -> usize {
    base + 12 * rounds + 4 * depth
}

pub(crate) fn child_base(header: usize, slots: usize) -> usize {
    header + 48 * slots
}

pub(crate) fn row_offset(base: usize, index: usize) -> usize {
    base + 28 * index
}

pub(crate) fn mask_offset(base: usize, index: usize) -> usize {
    base + 4 + 12 * index
}

// The point and accumulated mask stay unchanged between emission and
// binding. The degree-three mask uses all later Boolean coordinates.
pub(crate) fn polynomial(
    aux: &Auxiliary,
    (base, round): (usize, usize),
    point: &[Cell],
    (prefix, eq): Pair,
    zk: Cell,
    alpha: Cell,
    values: &[Samples],
) -> Row {
    let raw = cubic(eq, point[round], combine(alpha, values));
    blind(
        aux,
        mask_offset(base, round),
        mask_offset(base, point.len()),
        prefix,
        zk,
        1u64 << (point.len() - 1 - round),
        raw,
    )
}

pub(crate) fn update(
    aux: &Auxiliary,
    (base, round): (usize, usize),
    point: &[Cell],
    (prefix, eq): Pair,
    x: Cell,
) -> Pair {
    advance(aux, mask_offset(base, round), prefix, eq, point[round], x)
}
