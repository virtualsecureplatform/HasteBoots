//! Sparse parts of the registered equation ledger. Keep the
//! absolute equation powers even where whole spans have no gate terms.
use super::super::veil::gate_product;
use super::{
    Auxiliary, Cell, GateExpr, SparseColumn, append_block, canonical_cell, chain::LayerProof,
    gate_add, gate_affine, gate_difference, gate_line, gate_pad,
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

// Binary powering also handles zero challenges. The offsets refer to the
// full equation order even when a whole row contributes no auxiliary term.
fn power(mut z: Cell, mut n: usize) -> Cell {
    let mut value = [1, 0, 0, 0];
    while n > 0 {
        if n % 2 == 1 {
            value = times(value, z);
        }
        z = times(z, z);
        n /= 2;
    }
    value
}

// Each entry i is 1 + z + ... + z^(i-1), including entry zero.
fn sums(z: Cell) -> (Vec<Cell>, Cell) {
    let mut out = Vec::with_capacity(1025);
    let mut value = [0; 4];
    let mut p = [1, 0, 0, 0];
    let mut i = 0;
    while i < 1024 {
        out.push(value);
        value = gate_add(value, p);
        p = times(p, z);
        i += 1;
    }
    out.push(value);
    (out, p)
}

// The two halves have the same mask coefficient. Only the outputs
// receiving a negative sign survive subtraction of the previous state.
fn corrections(
    angles: &[usize; 728],
    table: &[Cell],
    scale: Cell,
    step: Cell,
    mut acc: Cell,
) -> Option<Cell> {
    let mut i = 728;
    while i > 1 {
        i -= 1;
        let e = angles[i];
        if e >= 2048 {
            return None;
        }
        let span = if e < 1024 {
            table[e]
        } else {
            gate_difference(table[1024], table[e - 1024])
        };
        acc = gate_product(step, acc, times(scale, span));
    }
    Some(acc)
}

/// Auxiliary block zero in the 2,983,641 registered public PBS equations.
/// The right mask has index 262330. The following row uses z^262332.
pub(crate) fn pbs(z: Cell, angles: &[usize; 728]) -> Option<Cell> {
    let (table, w) = sums(z);
    let w2 = times(w, w);
    let step = times(w2, w2);
    let pair = gate_add([1, 0, 0, 0], w);
    let tail = gate_difference(table[1024], power(z, 1752));
    let Some(acc) = corrections(angles, &table, gate_add(pair, pair), step, tail) else {
        return None;
    };
    // The initial accumulator is public. Only this first set of output
    // equations contributes a nonzero difference of state masks.
    let first = gate_difference([0; 4], times(times(pair, w2), table[1024]));
    Some(canonical_cell(times(
        power(z, 262332),
        gate_product(step, acc, first),
    )))
}

// Auxiliary coordinates of the same comparison equations as column().
// The top denominator has a positive pad, each product a negative pad.
fn aux_top(out: &mut SparseColumn, first: usize, slots: usize, z: Cell, mut p: Cell) -> Cell {
    let masks = first + 28 * slots;
    let mut i = 0;
    while i < slots {
        let q = times(p, z);
        let r = times(q, z);
        let off = masks + 20 * i;
        append_block(out, first + 28 * i + 20, p);
        append_block(out, off + 8, gate_difference([0; 4], p));
        append_block(out, off + 12, gate_difference([0; 4], q));
        append_block(out, off + 16, gate_difference([0; 4], r));
        append_block(out, off, r);
        append_block(out, off + 4, r);
        p = times(r, z);
        i += 1;
    }
    p
}

// The two end points use the same row weights. Emit both sets of
// coefficients together to avoid a second pass over the powers of alpha.
fn aux_pairs(
    out: &mut SparseColumn,
    addresses: (usize, usize),
    slots: usize,
    alpha: Cell,
    p: Cell,
    w: Cell,
    t: Cell,
) {
    let mut x = gate_difference([0; 4], p);
    let lo = gate_difference([1, 0, 0, 0], w);
    let mut i = 0;
    while i < slots {
        let a = addresses.0 + 28 * i;
        let b = addresses.1 + 28 * i;
        let y = times(x, alpha);
        append_block(out, a, times(x, lo));
        append_block(out, a + 4, times(x, w));
        append_block(out, a + 8, times(y, lo));
        append_block(out, a + 12, times(y, w));
        let cross = times(x, t);
        append_block(out, b + 16, cross);
        append_block(out, b + 20, cross);
        append_block(out, b + 24, times(y, t));
        x = times(y, alpha);
        i += 1;
    }
}

fn aux_blinds(
    out: &mut SparseColumn,
    base: usize,
    rho: &[Cell],
    scale: Cell,
    z: Cell,
    lo: Cell,
) -> usize {
    let v = gate_add(gate_add(lo, lo), z);
    append_block(out, base, times(scale, v));
    let mut i = 0;
    while i < rho.len() {
        let x = rho[i];
        let y = times(x, x);
        let off = base + 4 + 12 * i;
        append_block(out, off, times(scale, gate_product(z, x, lo)));
        append_block(out, off + 4, times(scale, gate_product(z, y, lo)));
        append_block(out, off + 8, times(scale, gate_product(z, times(y, x), lo)));
        i += 1;
    }
    base + 4 + 12 * i
}

fn aux_branch(
    out: &mut SparseColumn,
    shape: (usize, usize, usize),
    z: Cell,
    start: Cell,
    first: Cell,
    zk: Cell,
    layers: &[LayerProof],
) -> bool {
    let (top, slots, masks) = shape;
    let mut p = aux_top(out, top, slots, z, start);
    let mut prev = top;
    let mut fold = first;
    let mut off = masks;
    let mut lo = [1, 0, 0, 0];
    let step = times(z, z);
    let mut j = 0;
    while j < layers.len() {
        let Some(eq) = equality(first, layers, j) else {
            return false;
        };
        let layer = &layers[j];
        let next = top + 48 * slots + 28 * (j * slots);
        aux_pairs(out, (prev, next), slots, layer.alpha, p, fold, times(z, eq));
        off = aux_blinds(out, off, &layer.rho, times(p, zk), z, lo);
        p = times(p, step);
        prev = next;
        fold = layer.mu;
        lo = gate_add(lo, lo);
        j += 1;
    }
    true
}

/// Both GKR patches, with four coordinates per auxiliary block.
pub(crate) fn aux_comparisons(
    z: Cell,
    br: Cell,
    br_zk: Cell,
    rotation: &[LayerProof],
    ks: Cell,
    ks_zk: Cell,
    switching: &[LayerProof],
) -> Option<SparseColumn> {
    if rotation.len() != 20 || switching.len() != 10 {
        return None;
    }
    // Leave room for 4,049 further terms when completing this ledger.
    let mut out = Vec::with_capacity(21813);
    if !aux_branch(&mut out, (4138, 18, 1538), z, z, br, br_zk, rotation) {
        return None;
    }
    if !aux_branch(
        &mut out,
        (22463, 13, 21763),
        z,
        switching_start(z),
        ks,
        ks_zk,
        switching,
    ) {
        return None;
    }
    Some(out)
}

// Request repetitions reuse the power of their first distinct table.
fn mult_group(rot: bool, i: usize) -> usize {
    if rot {
        let k = i % 9;
        if k < 4 {
            0
        } else if k < 8 {
            1
        } else {
            2
        }
    } else if i == 0 {
        0
    } else if i < 6 {
        1
    } else if i == 6 {
        2
    } else if i < 12 {
        3
    } else {
        4
    }
}

fn mult_sums(out: &mut SparseColumn, rot: bool, first: usize, slots: usize, p: Cell, delta: Cell) {
    let a = times(gate_difference([0; 4], p), delta);
    let b = times(a, delta);
    let c = times(b, delta);
    let d = times(c, delta);
    let weights = [a, b, c, d, times(d, delta)];
    let mut i = 0;
    while i < slots {
        let g = mult_group(rot, i);
        append_block(out, first + 28 * i + 16, weights[g]);
        i += 1;
    }
}

fn mult_weights<const N: usize>(
    out: &mut SparseColumn,
    start: usize,
    p: Cell,
    weights: &[Cell; N],
) {
    let mut i = 0;
    while i < N {
        out.push((start + i, times(p, weights[i])));
        i += 1;
    }
    append_block(out, start + N, p);
}

/// Reuse the two short diagonals. Aliased sources shift the equation
/// number by four per duplicate, without changing the table order.
pub(crate) fn multiplicities(
    z: Cell,
    br: &[Cell; 1534],
    ks: &[Cell; 255],
    rot_delta: Cell,
    switch_delta: Cell,
    left_alias: usize,
    right_alias: usize,
) -> Option<SparseColumn> {
    if left_alias > 72 || right_alias > 100 {
        return None;
    }
    let mut out = Vec::with_capacity(1921);
    let p = power(z, 131 + left_alias);
    mult_sums(&mut out, true, 4138, 18, p, rot_delta);
    mult_weights(&mut out, 0, p, br);
    let q = power(z, 262230 + right_alias);
    mult_sums(&mut out, false, 22463, 13, q, switch_delta);
    mult_weights(&mut out, 21504, q, ks);
    Some(out)
}

// Every duplicate consumes four scalar equations before the per-slot
// terminal checks. Its source is the first equal digest in this bank.
fn alias_lanes(out: &mut SparseColumn, a: usize, b: usize, z: Cell, mut p: Cell) -> Cell {
    let mut j = 0;
    while j < 4 {
        out.push((a + j, gate_difference([0; 4], p)));
        out.push((b + j, p));
        p = times(p, z);
        j += 1;
    }
    p
}

fn alias_rows<const N: usize>(
    out: &mut SparseColumn,
    sources: &[usize; N],
    base: usize,
    z: Cell,
    mut p: Cell,
) -> Cell {
    let mut i = 0;
    while i < N {
        let j = sources[i];
        if j != i {
            p = alias_lanes(out, base + 4 * i, base + 4 * j, z, p);
        }
        i += 1;
    }
    p
}

fn alias_columns(
    z: Cell,
    rotation: &[usize; 18],
    switching: &[usize; 25],
) -> (SparseColumn, Cell, Cell) {
    // At most 43 groups of eight words, 31 groups of 16 child words
    // and (34 + 37) groups of four source words.
    let mut out = Vec::with_capacity(1124);
    let p = alias_rows(&mut out, rotation, 15082, z, power(z, 95));
    let q = alias_rows(&mut out, switching, 26727, z, power(z, 262204));
    (out, p, q)
}

// A source is a four-lane extension value. The affine constant in the
// ninth rotation column contributes no auxiliary coefficient.
fn rotation_terms(out: &mut SparseColumn, i: usize, y: Cell, p: Cell) {
    let side = i / 9;
    let j = i % 9;
    let off = 15082 + 32 * side;
    let flag = 15146 + 4 * side;
    if j < 8 {
        append_block(out, off + 4 * j, p);
        if j < 4 {
            append_block(out, flag, times(p, y));
        }
    } else {
        let neg = gate_difference([0; 4], p);
        append_block(out, off + 16, neg);
        append_block(out, off + 20, neg);
        append_block(out, off + 24, neg);
        append_block(out, off + 28, neg);
        append_block(out, flag, p);
    }
}

fn switching_terms(out: &mut SparseColumn, i: usize, y: Cell, p: Cell) {
    let off = 26727 + 4 * i;
    let q = times(p, y);
    append_block(out, off, p);
    if i == 0 {
        append_block(out, 26779, q);
    } else {
        append_block(out, off + 48, q);
        if i != 12 {
            append_block(out, off + 52, times(q, y));
        }
    }
}

fn terminal_fold(out: &mut SparseColumn, off: usize, lo: Cell, mu: Cell, p: Cell, q: Cell) {
    let a = gate_difference([0; 4], p);
    let b = gate_difference([0; 4], q);
    append_block(out, off, times(a, lo));
    append_block(out, off + 4, times(a, mu));
    append_block(out, off + 8, times(b, lo));
    append_block(out, off + 12, times(b, mu));
}

fn terminal_slots(
    out: &mut SparseColumn,
    layout: (bool, usize, usize),
    draws: &[(Cell, Cell)],
    mu: Cell,
    z: Cell,
    mut p: Cell,
) {
    let lo = gate_difference([1, 0, 0, 0], mu);
    let mut i = 0;
    while i < layout.1 {
        let q = times(p, z);
        terminal_fold(out, layout.2 + 28 * i, lo, mu, p, q);
        let y = draws[mult_group(layout.0, i)].0;
        if layout.0 {
            rotation_terms(out, i, y, q);
        } else {
            switching_terms(out, i, y, q);
        }
        p = times(q, z);
        i += 1;
    }
}

/// Terminal equations use the final fold coordinate and the table
/// challenges retained by each branch.
pub(crate) fn terminals(
    z: Cell,
    rotation: &[usize; 18],
    switching: &[usize; 25],
    br: &[(Cell, Cell)],
    ks: &[(Cell, Cell)],
    left: &[LayerProof],
    right: &[LayerProof],
) -> Option<SparseColumn> {
    if br.len() != 3 || ks.len() != 5 || left.len() != 20 || right.len() != 10 {
        return None;
    }
    let (mut out, p, q) = alias_columns(z, rotation, switching);
    terminal_slots(&mut out, (true, 18, 14578), br, left[19].mu, z, p);
    terminal_slots(&mut out, (false, 13, 26363), ks, right[9].mu, z, q);
    Some(out)
}

// Four *scalar* pad coefficients in the challenge basis 1, g, g², g³.
// The OTP at the end of a bank uses the extension basis instead.
fn geometric(out: &mut SparseColumn, off: usize, p: Cell, g: Cell) {
    let b = times(p, g);
    let c = times(b, g);
    let d = times(c, g);
    out.push((off, p));
    out.push((off + 1, b));
    out.push((off + 2, c));
    out.push((off + 3, d));
}

fn stage_mask<const N: usize>(out: &mut SparseColumn, off: usize, p: Cell, draws: &[Vec<u64>]) {
    let (gamma, weights) = super::bank_challenges::<N>(draws);
    append_block(out, off + 4 * N, p);
    let mut i = 0;
    while i < N {
        geometric(out, off + 4 * i, times(p, weights[i]), gamma);
        i += 1;
    }
}

/// Both final row checks after the alias and lift equations. The two
/// trailing DEEP draws of each stage do not participate in the masks.
pub(crate) fn stage_masks(z: Cell, left: &[Vec<u64>], right: &[Vec<u64>]) -> Option<SparseColumn> {
    if left.len() != 188 || right.len() != 27 {
        return None;
    }
    let mut out = Vec::with_capacity(852);
    stage_mask::<186>(&mut out, 29000, power(z, 204), left);
    stage_mask::<25>(&mut out, 30000, power(z, 262331), right);
    Some(out)
}

// Contract one column of the base-field multiplication matrix against
// 1, z, z^2, z^3. This is a polynomial in z, not an extension-field pad.
fn lift_entry(z: Cell, c: Cell) -> Cell {
    super::gate_next(
        &[
            [c[0], 0, 0, 0],
            [c[1], 0, 0, 0],
            [c[2], 0, 0, 0],
            [c[3], 0, 0, 0],
        ],
        z,
    )
}

fn lift_dual(z: Cell, c: Cell) -> [Cell; 4] {
    let e = super::terminal_basis();
    [
        lift_entry(z, times(c, e[0])),
        lift_entry(z, times(c, e[1])),
        lift_entry(z, times(c, e[2])),
        lift_entry(z, times(c, e[3])),
    ]
}

// Every representative uses the same final rotation point. Both halves
// of the eight high addresses agree and the fourth row is zero.
fn lift_weights(z: Cell, x: Cell, y: Cell) -> [[Cell; 4]; 3] {
    let u = gate_difference([1, 0, 0, 0], x);
    let v = gate_difference([1, 0, 0, 0], y);
    [
        lift_dual(z, times(u, v)),
        lift_dual(z, times(x, v)),
        lift_dual(z, times(u, y)),
    ]
}

fn lift_block(out: &mut SparseColumn, off: usize, p: Cell, w: &[Cell; 4]) {
    out.push((off, times(p, w[0])));
    out.push((off + 1, times(p, w[1])));
    out.push((off + 2, times(p, w[2])));
    out.push((off + 3, times(p, w[3])));
}

fn lift_slot(out: &mut SparseColumn, i: usize, z: Cell, p: Cell, weights: Option<&[[Cell; 4]; 3]>) {
    let neg = gate_difference([0; 4], p);
    if let Some(w) = weights {
        geometric(out, 15082 + 4 * i, neg, z);
        let j = 4 * super::rotation_base(i);
        lift_block(out, 29000 + j, p, &w[0]);
        lift_block(out, 29004 + j, p, &w[1]);
        lift_block(out, 29008 + j, p, &w[2]);
    } else {
        geometric(out, 26727 + 4 * i, neg, z);
        geometric(out, 30000 + 4 * i, p, z);
    }
}

fn lift_rows<const N: usize>(
    out: &mut SparseColumn,
    sources: &[usize; N],
    z: Cell,
    stride: Cell,
    mut p: Cell,
    weights: Option<&[[Cell; 4]; 3]>,
) {
    let mut i = 0;
    while i < N {
        if sources[i] == i {
            lift_slot(out, i, z, p, weights);
            p = times(p, stride);
        }
        i += 1;
    }
}

/// Lift each first occurrence in registry order. Each duplicate already
/// used four positions in the terminal alias checks.
pub(crate) fn lifts(
    z: Cell,
    left: &([usize; 18], usize),
    right: &([usize; 25], usize),
    layers: &[LayerProof],
) -> Option<SparseColumn> {
    if left.1 > 72 || right.1 > 100 || layers.len() != 20 {
        return None;
    }
    let rho = &layers[19].rho;
    if rho.len() != 20 {
        return None;
    }
    let w = lift_weights(z, rho[17], rho[18]);
    let square = times(z, z);
    let stride = times(square, square);
    let mut out = Vec::with_capacity(488);
    lift_rows(
        &mut out,
        &left.0,
        z,
        stride,
        power(z, 132 + left.1),
        Some(&w),
    );
    lift_rows(
        &mut out,
        &right.0,
        z,
        stride,
        power(z, 262231 + right.1),
        None,
    );
    Some(out)
}

/// Finish the auxiliary ledger at the linear challenge. Reuse the largest
/// allocation. The balancing term belongs to the last gate (index 1744).
pub(crate) fn complete(
    mut aux: SparseColumn,
    public: Cell,
    mult: &[(usize, Cell)],
    terminal: &[(usize, Cell)],
    masks: &[(usize, Cell)],
    lifts: &[(usize, Cell)],
) -> SparseColumn {
    append_block(&mut aux, 0, public);
    aux.extend_from_slice(mult);
    aux.extend_from_slice(terminal);
    aux.extend_from_slice(masks);
    aux.extend_from_slice(lifts);
    append_block(&mut aux, 6976, gate_difference([0; 4], [1, 0, 0, 0]));
    aux
}

// Public affine constants, indexed by absolute equation number.
// Skip zero intervals without dividing by the challenge. The common
// consecutive case takes one multiplication and one multiply-add.
pub(crate) fn public_constant(z: Cell, terms: &[(usize, Cell)]) -> Option<Cell> {
    let mut acc = [0; 4];
    let mut scale = [1, 0, 0, 0];
    let mut next = 0;
    let mut i = 0;
    while i < terms.len() {
        let (at, coefficient) = terms[i];
        if at >= 4194304 || at < next {
            return None;
        }
        let step = if at == next {
            z
        } else {
            power(z, at + 1 - next)
        };
        scale = times(scale, step);
        acc = gate_product(scale, coefficient, acc);
        next = at + 1;
        i += 1;
    }
    Some(acc)
}

// Read-only projections of the two replayed comparison branches.
// Draws stop at the registered mask prefix, before the later receipts.
pub(crate) struct PublicSide<'a, const N: usize> {
    pub first: Cell,
    pub zk: Cell,
    pub delta: Cell,
    pub layers: &'a [LayerProof],
    pub pairs: &'a [(Cell, Cell)],
    pub sources: &'a ([usize; N], usize),
    pub draws: &'a [Vec<u64>],
}

pub(crate) fn public_aux(
    lin: Cell,
    angles: &[usize; 728],
    l: &PublicSide<'_, 18>,
    r: &PublicSide<'_, 25>,
    br: &[Cell; 1534],
    ks: &[Cell; 255],
) -> Option<SparseColumn> {
    let Some(aux) = aux_comparisons(lin, l.first, l.zk, l.layers, r.first, r.zk, r.layers) else {
        return None;
    };
    let Some(w) = pbs(lin, angles) else {
        return None;
    };
    let Some(m) = multiplicities(lin, br, ks, l.delta, r.delta, l.sources.1, r.sources.1) else {
        return None;
    };
    let Some(t) = terminals(
        lin,
        &l.sources.0,
        &r.sources.0,
        l.pairs,
        r.pairs,
        l.layers,
        r.layers,
    ) else {
        return None;
    };
    let Some(g) = stage_masks(lin, l.draws, r.draws) else {
        return None;
    };
    let Some(q) = lifts(lin, l.sources, r.sources, l.layers) else {
        return None;
    };
    Some(complete(aux, w, &m, &t, &g, &q))
}

/// Recompute the two public columns and all three constants.
/// Inputs come from the registered decoder and replay, never an
/// unchecked proof field.
#[allow(clippy::too_many_arguments)]
pub(crate) fn public_columns(
    lin: Cell,
    z: &[Cell; 11],
    root: Cell,
    gates: &[super::Gate],
    constants: &[(usize, Cell)],
    angles: &[usize; 728],
    l: &PublicSide<'_, 18>,
    r: &PublicSide<'_, 25>,
    br: &[Cell; 1534],
    ks: &[Cell; 255],
    aux: &mut [Cell; 32768],
    gate: &mut [Cell; 32768],
) -> Option<[Cell; 3]> {
    let Some(c) = public_constant(lin, constants) else {
        return None;
    };
    let Some(a) = public_aux(lin, angles, l, r, br, ks) else {
        return None;
    };
    let Some(g) = column(lin, l.first, l.layers, r.first, r.layers) else {
        return None;
    };
    super::response_columns(gates, z, root, c, a, g, aux, gate)
}

/// Typed output of the registered circuit decoder, borrowed only for
/// this response. The constants are indexed before lin is sampled.
pub(crate) struct PublicCircuit<'a> {
    pub gates: &'a [super::Gate],
    pub constants: &'a [(usize, Cell)],
    pub angles: [usize; 728],
    pub left: PublicSide<'a, 18>,
    pub right: PublicSide<'a, 25>,
    pub br: &'a [Cell; 1534],
    pub ks: &'a [Cell; 255],
}

/// A decoder that retained the valid registered rows can evaluate the
/// weighted public constant from the two balanced ledger evaluations.
/// Both evaluations use the decoded rows. No submitted y or cross term
/// is used, even when a claim or an opening is malformed.
pub(crate) fn retained_constant(
    aux: &Auxiliary,
    gate: &Auxiliary,
    a: SparseColumn,
    g: SparseColumn,
) -> Option<(Cell, SparseColumn, SparseColumn)> {
    let expr = GateExpr {
        constant: gate_pad(aux, 32264),
        terms: a,
    };
    let Some(x) = gate_affine(aux, &expr) else {
        return None;
    };
    let Some((y, terms)) = claim(gate, g) else {
        return None;
    };
    let c = gate_difference(gate_difference([0; 4], x), y);
    Some((c, expr.terms, terms))
}

/// A decoder using its own registered rows. The borrowed public view
/// fixes the circuit data and the two multiplicity columns. The sparse
/// constants field is unused on this path.
pub(crate) struct RetainedCircuit<'a> {
    pub circuit: PublicCircuit<'a>,
    pub aux: &'a Auxiliary,
    pub gate: &'a Auxiliary,
}

pub(crate) fn retained_columns(
    lin: Cell,
    z: &[Cell; 11],
    root: Cell,
    source: &RetainedCircuit<'_>,
    aux: &mut [Cell; 32768],
    gate: &mut [Cell; 32768],
) -> Option<[Cell; 3]> {
    let Some(entry) = ledger_at(lin, source) else {
        return None;
    };
    super::response_columns(
        source.circuit.gates,
        z,
        root,
        entry.constant,
        entry.aux,
        entry.gate,
        aux,
        gate,
    )
}

/// The first challenge is bound to the recorded envelope and both
/// multiplicities. The sparse coefficients and the public constant
/// therefore stay fixed across all responses to this installation.
pub(crate) struct LedgerAt {
    pub lin: Cell,
    pub constant: Cell,
    pub aux: SparseColumn,
    pub gate: SparseColumn,
}

pub(crate) fn ledger_at(lin: Cell, source: &RetainedCircuit<'_>) -> Option<LedgerAt> {
    let view = &source.circuit;
    let l = &view.left;
    let r = &view.right;
    let Some(a) = public_aux(lin, &view.angles, l, r, view.br, view.ks) else {
        return None;
    };
    let Some(g) = column(lin, l.first, l.layers, r.first, r.layers) else {
        return None;
    };
    let Some((constant, aux, gate)) = retained_constant(source.aux, source.gate, a, g) else {
        return None;
    };
    Some(LedgerAt {
        lin,
        constant,
        aux,
        gate,
    })
}

fn copy_terms(terms: &SparseColumn) -> SparseColumn {
    let mut out = Vec::with_capacity(terms.len());
    let mut i = 0;
    while i < terms.len() {
        out.push(terms[i]);
        i += 1;
    }
    out
}

/// Only the first two columns are fixed. The challenge vector and
/// root belong to this candidate. Never reuse either across requests.
pub(crate) fn cached_columns(
    lin: Cell,
    z: &[Cell; 11],
    root: Cell,
    gates: &[super::Gate],
    stored: &LedgerAt,
    aux: &mut [Cell; 32768],
    gate: &mut [Cell; 32768],
) -> Option<[Cell; 3]> {
    if lin[0] != stored.lin[0]
        || lin[1] != stored.lin[1]
        || lin[2] != stored.lin[2]
        || lin[3] != stored.lin[3]
    {
        return None;
    }
    super::response_columns(
        gates,
        z,
        root,
        stored.constant,
        copy_terms(&stored.aux),
        copy_terms(&stored.gate),
        aux,
        gate,
    )
}
