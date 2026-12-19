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
