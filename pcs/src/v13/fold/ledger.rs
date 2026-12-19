//! Gate-dependent part of the registered equation ledger. Keep the
//! absolute equation powers even where whole spans have no gate terms.
use super::super::veil::gate_product;
use super::{
    Auxiliary, Cell, GateExpr, SparseColumn, append_block, canonical_cell, chain::LayerProof,
    gate_affine, gate_difference, gate_line, gate_pad,
};

fn times(a: Cell, b: Cell) -> Cell {
    gate_product(a, b, [0; 4])
}

fn factor(w: Cell, u: Cell, x: Cell) -> Cell {
    let lo = gate_difference([1, 0, 0, 0], u);
    times(w, gate_line(lo, u, x))
}

// The low coordinate comes from the previous fold. The remaining
// coordinates are the preceding layer's rho, in absorption order.
fn equality(first: Cell, layers: &[LayerProof], j: usize) -> Option<Cell> {
    let rho = &layers[j].rho;
    if rho.len() != j + 1 {
        return None;
    }
    let one = [1, 0, 0, 0];
    if j == 0 {
        return Some(factor(one, first, rho[0]));
    }
    let prev = &layers[j - 1];
    if prev.rho.len() != j {
        return None;
    }
    let mut w = factor(one, prev.mu, rho[0]);
    let mut i = 0;
    while i < j {
        w = factor(w, prev.rho[i], rho[i + 1]);
        i += 1;
    }
    Some(w)
}

// Three equations check the denominator, the inverse and the sum.
fn top(out: &mut SparseColumn, base: usize, slots: usize, z: Cell, start: Cell) -> Cell {
    let mut p = start;
    let mut i = 0;
    while i < slots {
        let off = 4 * (base + 5 * i);
        let q = times(p, z);
        let r = times(q, z);
        let neg = gate_difference([0; 4], r);
        append_block(out, off + 8, p);
        append_block(out, off + 12, q);
        append_block(out, off + 16, r);
        append_block(out, off, neg);
        append_block(out, off + 4, neg);
        p = times(r, z);
        i += 1;
    }
    p
}

fn children(out: &mut SparseColumn, base: usize, slots: usize, alpha: Cell, start: Cell) {
    let mut a = start;
    let mut i = 0;
    while i < slots {
        let off = 4 * (base + 3 * i);
        let b = times(a, alpha);
        append_block(out, off, a);
        append_block(out, off + 4, a);
        append_block(out, off + 8, b);
        a = times(b, alpha);
        i += 1;
    }
}

fn branch(
    out: &mut SparseColumn,
    base: usize,
    slots: usize,
    z: Cell,
    start: Cell,
    first: Cell,
    layers: &[LayerProof],
) -> bool {
    let next = top(out, base, slots, z, start);
    // Only the second equation of each layer reads gate memory.
    let mut p = times(next, z);
    let step = times(z, z);
    let mut j = 0;
    while j < layers.len() {
        let Some(eq) = equality(first, layers, j) else {
            return false;
        };
        let off = base + 5 * slots + 3 * (j * slots);
        children(out, off, slots, layers[j].alpha, times(p, eq));
        p = times(p, step);
        j += 1;
    }
    true
}

fn switching_start(z: Cell) -> Cell {
    let mut p = z;
    let mut i = 0;
    while i < 18 {
        p = times(p, p);
        i += 1;
    }
    times(p, z)
}

/// The balance block and 1,625 active products, four words each.
pub(crate) fn column(
    z: Cell,
    br: Cell,
    rotation: &[LayerProof],
    ks: Cell,
    switching: &[LayerProof],
) -> Option<SparseColumn> {
    if rotation.len() != 20 || switching.len() != 10 {
        return None;
    }
    let mut out = Vec::with_capacity(6504);
    append_block(&mut out, 6976, [1, 0, 0, 0]);
    if !branch(&mut out, 0, 18, z, z, br, rotation) {
        return None;
    }
    if !branch(&mut out, 1170, 13, z, switching_start(z), ks, switching) {
        return None;
    }
    Some(out)
}

/// Evaluate the same column that will be used in the cross openings.
pub(crate) fn claim(row: &Auxiliary, terms: SparseColumn) -> Option<(Cell, SparseColumn)> {
    let expr = GateExpr {
        constant: gate_pad(row, 32276),
        terms,
    };
    let Some(y) = gate_affine(row, &expr) else {
        return None;
    };
    Some((canonical_cell(y), expr.terms))
}
