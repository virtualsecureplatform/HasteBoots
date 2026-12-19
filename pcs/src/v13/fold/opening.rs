//! Quartic arithmetic after the folded opening matrix.
use super::super::veil::gate_product;
use super::{Cell, mask_coefficient};

// A short column has one block immediately after its histogram and
// another at its independent blind offset. Skip the zero interval.
fn add_short<const N: usize>(
    acc: Cell,
    power: Cell,
    column: &[Cell; N],
    blind: usize,
    i: usize,
) -> Cell {
    if i < N {
        return gate_product(power, column[i], acc);
    }
    let j = if i < N + 4 {
        i - N
    } else if blind <= i && i < blind + 4 {
        i - blind
    } else {
        return acc;
    };
    let mut unit = [0; 4];
    unit[j] = 1;
    gate_product(power, unit, acc)
}

// Combine in matrix order and evaluate the private polynomial in the
// same pass. Keep the fourth column intact until the last iteration.
pub(crate) fn batch(
    beta: Cell,
    aux: &mut [Cell; 32768],
    br: &[Cell; 1534],
    ks: &[Cell; 255],
    gate: &[Cell; 32768],
    mask: &[u64; 131072],
) -> Option<Cell> {
    let square = gate_product(beta, beta, [0; 4]);
    let cube = gate_product(square, beta, [0; 4]);
    let mut claim = [0; 4];
    let mut i = 0;
    while i < 32768 {
        let a = gate_product(cube, gate[i], aux[i]);
        let b = add_short(a, beta, br, 32268, i);
        let d = add_short(b, square, ks, 32272, i);
        aux[i] = d;
        let Some(word) = mask_coefficient(mask, i) else {
            return None;
        };
        claim = gate_product(word, d, claim);
        i += 1;
    }
    Some(claim)
}

// Horner order is the reverse of the transcript's column order.
fn weighted(beta: Cell, a: Cell, b: Cell, c: Cell, d: Cell) -> Cell {
    gate_product(beta, gate_product(beta, gate_product(beta, d, c), b), a)
}

// Reuse the two multiplicity claims and the terminal gate diagonal.
// The caller computes the first diagonal before overwriting its column.
pub(crate) fn claims(
    beta: Cell,
    aux: Cell,
    rotation: Cell,
    switching: Cell,
    y: Cell,
    root: Cell,
    terminal: Cell,
    cross: &[Cell; 12],
) -> [Cell; 4] {
    let gate = gate_product(root, terminal, y);
    [
        weighted(beta, aux, cross[0], cross[1], cross[2]),
        weighted(beta, cross[3], rotation, cross[4], cross[5]),
        weighted(beta, cross[6], cross[7], switching, cross[8]),
        weighted(beta, cross[9], cross[10], cross[11], gate),
    ]
}

// Each installed source contributes a base-field word. Defer reduction
// to the one extension-field multiply-add for the mask.
#[inline]
pub(crate) fn scaled_sum(acc: Cell, power: Cell, word: u64) -> Cell {
    [
        super::lane_mac(acc[0], power[0], word),
        super::lane_mac(acc[1], power[1], word),
        super::lane_mac(acc[2], power[2], word),
        super::lane_mac(acc[3], power[3], word),
    ]
}

pub(crate) fn sigma(eta: Cell, values: &[Cell; 4], mask: Cell) -> Cell {
    let tail = weighted(eta, values[1], values[2], values[3], mask);
    gate_product(eta, tail, values[0])
}

// The four base rows and the independent mask use powers zero to four.
pub(crate) fn mix(
    eta: Cell,
    aux: &[u64; 32768],
    rotation: &[u64; 32768],
    switching: &[u64; 32768],
    gate: &[u64; 32768],
    mask: &[u64; 131072],
    out: &mut [Cell; 32768],
) -> bool {
    let square = gate_product(eta, eta, [0; 4]);
    let cube = gate_product(square, eta, [0; 4]);
    let fourth = gate_product(square, square, [0; 4]);
    let mut i = 0;
    while i < 32768 {
        let Some(word) = mask_coefficient(mask, i) else {
            return false;
        };
        let a = scaled_sum([aux[i], 0, 0, 0], eta, rotation[i]);
        let b = scaled_sum(a, square, switching[i]);
        let d = scaled_sum(b, cube, gate[i]);
        out[i] = gate_product(fourth, word, d);
        i += 1;
    }
    true
}

// The endpoints of the honest polynomial sum to the current claim.
// Accumulate only the constant and quadratic terms over adjacent pairs.
pub(crate) fn quadratic(
    row: &[Cell; 32768],
    weights: &[Cell; 32768],
    half: usize,
    claim: Cell,
) -> Option<[Cell; 3]> {
    if half > 16384 {
        return None;
    }
    let mut c0 = [0; 4];
    let mut c2 = [0; 4];
    let mut i = 0;
    while i < half {
        let j = 2 * i;
        let a = row[j];
        let b = weights[j];
        let da = super::gate_difference(row[j + 1], a);
        let db = super::gate_difference(weights[j + 1], b);
        c0 = gate_product(a, b, c0);
        c2 = gate_product(da, db, c2);
        i += 1;
    }
    let end = super::gate_difference(claim, c2);
    let c1 = super::gate_difference(end, super::gate_add(c0, c0));
    Some([c0, c1, c2])
}

// Advance a single active prefix after absorbing the message and drawing
// alpha. Neither row nor weight needs a second allocation.
pub(crate) fn bind(row: &mut [Cell; 32768], half: usize, alpha: Cell) -> bool {
    if half > 16384 {
        return false;
    }
    let mut i = 0;
    while i < half {
        let j = 2 * i;
        row[i] = super::gate_line(row[j], row[j + 1], alpha);
        i += 1;
    }
    true
}

pub(crate) fn evaluate(poly: &[Cell; 3], alpha: Cell) -> Cell {
    gate_product(alpha, gate_product(alpha, poly[2], poly[1]), poly[0])
}

// Reserve the inactive part of the matrix for the OOD folds. The active
// coefficients remain live for the shift and the following sumchecks.
fn ood_layer(row: &mut [Cell; 32768], src: usize, half: usize, point: Cell) {
    let mut i = 0;
    while i < half {
        let j = src + 2 * i;
        row[8192 + i] = super::gate_line(row[j], row[j + 1], point);
        i += 1;
    }
}

// Evaluate the multilinear row at (z, z^2, z^4, ...).
pub(crate) fn ood(row: &mut [Cell; 32768], mut size: usize, mut point: Cell) -> Option<Cell> {
    if size > 8192 {
        return None;
    }
    let mut src = 0;
    while size > 1 {
        if size % 2 != 0 {
            return None;
        }
        size /= 2;
        ood_layer(row, src, size, point);
        if size == 1 {
            return Some(row[8192]);
        }
        src = 8192;
        point = gate_product(point, point, [0; 4]);
    }
    None
}

// Read the position in low-bit-first order. Squaring before the next
// bit computes the bit-reversed exponent without a 64-bit shift.
fn coset_power(mut position: usize, bits: usize, mut root: u64) -> Option<u64> {
    if bits > 32 {
        return None;
    }
    let mut n = bits;
    while n < 32 {
        root = super::lane_mac(0, root, root);
        n += 1;
    }
    let mut value = 1;
    let mut i = bits;
    while i > 0 {
        value = super::lane_mac(0, value, value);
        if position % 2 != 0 {
            value = super::lane_mac(0, value, root);
        }
        position /= 2;
        i -= 1;
    }
    if position != 0 {
        return None;
    }
    Some(super::canonical_cell([value, 0, 0, 0])[0])
}

// Use the same reversal and shrinking for both directions. In the
// verifier the reciprocal is public, so no field inversion is needed.
pub(crate) fn coset_point(position: usize, bits: usize) -> Option<u64> {
    coset_power(position, bits, 1753635133440165772)
}

pub(crate) fn inverse_point(position: usize, bits: usize) -> Option<u64> {
    coset_power(position, bits, 8554224884056360729)
}

// The smaller domain occupies the start of the next bit-reversed
// transform. A draw is one symbol, not a whole leaf of that tree.
pub(crate) fn response<const W: usize>(
    cells: &[[Cell; W]],
    bits: usize,
    position: usize,
) -> Option<(u64, Cell)> {
    let Some(x) = coset_point(position, bits) else {
        return None;
    };
    if W == 0 || position / W >= cells.len() {
        return None;
    }
    Some((x, cells[position / W][position % W]))
}

// Only the out-of-domain point needs a quartic multiplication. Every
// other point is in the base field, so use four independent lane products.
#[inline]
fn extend_weights(weights: &mut [Cell; 32768], width: usize, z: Cell, base: bool) {
    let mut i = 0;
    while i < width {
        let at = 8192 + i;
        let old = weights[at];
        let high = if base {
            super::gate_scale(old, z[0])
        } else {
            gate_product(old, z, [0; 4])
        };
        weights[at] = super::gate_difference(old, high);
        weights[at + width] = high;
        i += 1;
    }
}

fn add_weights(weights: &mut [Cell; 32768], size: usize) {
    let mut i = 0;
    while i < size {
        weights[i] = super::gate_add(weights[i], weights[8192 + i]);
        i += 1;
    }
}

// The active prefix has at most 8192 cells. Build the scaled Boolean
// weights just beyond it, then add them to the active prefix in place.
pub(crate) fn shift_one(
    weights: &mut [Cell; 32768],
    size: usize,
    power: Cell,
    mut point: Cell,
    base: bool,
) {
    weights[8192] = power;
    let mut width = 1;
    while width < size {
        extend_weights(weights, width, point, base);
        width *= 2;
        if width < size {
            point = gate_product(point, point, [0; 4]);
        }
    }
    add_weights(weights, size);
}

// Powers start at one for the out-of-domain answer. All draws contribute,
// in order, even if the opening for their leaf will be sent only once.
#[allow(clippy::too_many_arguments)]
pub(crate) fn shift<const T: usize, const W: usize>(
    weights: &mut [Cell; 32768],
    size: usize,
    mut claim: Cell,
    gamma: Cell,
    point: Cell,
    evaluation: Cell,
    cells: &[[Cell; W]],
    bits: usize,
    ordered: &[usize; T],
) -> Option<Cell> {
    if size > 8192 || size == 0 {
        return None;
    }
    let mut power = gamma;
    shift_one(weights, size, power, point, false);
    claim = gate_product(power, evaluation, claim);
    let mut i = 0;
    while i < T {
        let Some((x, y)) = response(cells, bits, ordered[i]) else {
            return None;
        };
        power = gate_product(power, gamma, [0; 4]);
        shift_one(weights, size, power, [x, 0, 0, 0], true);
        claim = gate_product(power, y, claim);
        i += 1;
    }
    Some(claim)
}

// The verifier has the two challenge vectors, but no prover-side
// equality table for their inner product.
pub(crate) fn gate_equality(r: &[Cell; 11], z: &[Cell; 11]) -> Cell {
    let one = [1, 0, 0, 0];
    let mut acc = one;
    let mut i = 0;
    while i < 11 {
        let y = z[i];
        let slope = super::gate_difference(super::gate_add(y, y), one);
        let factor = gate_product(r[i], slope, super::gate_difference(one, y));
        acc = gate_product(acc, factor, [0; 4]);
        i += 1;
    }
    acc
}

/// First diagonal of the opening matrix from public constants and
/// submitted messages. The gate verifier enforces nonzero rho.
/// Constants are ordered as ledger, first factor, second factor.
#[allow(clippy::too_many_arguments)]
pub(crate) fn gate_diagonal(
    fold: Cell,
    rho: Cell,
    equality: Cell,
    y: Cell,
    sent: &[Cell; 4],
    initial: Cell,
    terminal: Cell,
    constants: &[Cell; 3],
) -> Cell {
    let inv = super::lookup_inverse(rho);
    let product = gate_product(sent[0], sent[1], [0; 4]);
    let diff = super::gate_difference(product, super::gate_difference(sent[2], sent[3]));
    let residual = super::gate_difference(terminal, gate_product(equality, diff, [0; 4]));
    let eval = gate_product(residual, inv, [0; 4]);
    let sum = gate_product(initial, inv, [0; 4]);
    let a = super::gate_difference(sent[0], constants[1]);
    let b = super::gate_difference(sent[1], constants[2]);
    let first = super::gate_difference([0; 4], super::gate_add(constants[0], y));
    let tail = weighted(fold, b, sent[3], eval, sum);
    gate_product(fold, gate_product(fold, tail, a), first)
}

// Verifier counterpart of batch. It receives public columns and
// consumes the auxiliary buffer. Neither mask nor witness is read.
pub(crate) fn public_weights(
    beta: Cell,
    aux: &mut [Cell; 32768],
    br: &[Cell; 1534],
    ks: &[Cell; 255],
    gate: &[Cell; 32768],
) {
    let square = gate_product(beta, beta, [0; 4]);
    let cube = gate_product(square, beta, [0; 4]);
    let mut i = 0;
    while i < 32768 {
        let a = gate_product(cube, gate[i], aux[i]);
        let b = add_short(a, beta, br, 32268, i);
        aux[i] = add_short(b, square, ks, 32272, i);
        i += 1;
    }
}
