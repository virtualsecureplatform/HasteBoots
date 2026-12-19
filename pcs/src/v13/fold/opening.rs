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
