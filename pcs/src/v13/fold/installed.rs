//! Multiplication gates after both registered comparison replies.
//! The replay header used the same addresses with blank messages.
use super::{Cell, Gate, GateExpr, chain::LayerProof, initial_addresses};

/// A borrowed view of the replies already absorbed by one branch.
#[derive(Clone, Copy)]
pub(crate) struct Branch<'a> {
    pub evals: &'a [[Cell; 4]],
    pub sums: &'a [Cell],
    pub dens: &'a [Cell],
    pub invs: &'a [Cell],
    pub layers: &'a [LayerProof],
}

fn shape(b: Branch<'_>, slots: usize, depth: usize) -> bool {
    if b.evals.len() != slots
        || b.sums.len() != slots
        || b.dens.len() != slots
        || b.invs.len() != slots
        || b.layers.len() != depth
    {
        return false;
    }
    let mut i = 0;
    while i < depth {
        if b.layers[i].children.len() != slots {
            return false;
        }
        i += 1;
    }
    true
}

// Each affine factor is the public masked value minus one auxiliary
// block. Lane i has the coefficient -X^i in the quartic basis.
fn operand(x: Cell, off: usize) -> GateExpr {
    let neg = 0xffff_ffff_0000_0000;
    let mut terms = Vec::with_capacity(4);
    terms.push((off, [neg, 0, 0, 0]));
    terms.push((off + 1, [0, neg, 0, 0]));
    terms.push((off + 2, [0, 0, neg, 0]));
    terms.push((off + 3, [0, 0, 0, neg]));
    GateExpr { constant: x, terms }
}

fn top(b: Branch<'_>, k: usize) -> (Cell, Cell) {
    let i = k / 5;
    let x = b.evals[i];
    match k % 5 {
        0 => (x[0], x[3]),
        1 => (x[1], x[2]),
        2 => (x[2], x[3]),
        3 => (b.dens[i], b.invs[i]),
        _ => (b.sums[i], b.dens[i]),
    }
}

fn inner(b: Branch<'_>, k: usize, slots: usize) -> (Cell, Cell) {
    let i = k / 3;
    let x = b.layers[i / slots].children[i % slots];
    match k % 3 {
        0 => (x[0], x[3]),
        1 => (x[1], x[2]),
        _ => (x[2], x[3]),
    }
}

fn inputs(l: Branch<'_>, r: Branch<'_>, i: usize) -> (Cell, Cell) {
    if i < 90 {
        top(l, i)
    } else if i < 1170 {
        inner(l, i - 90, 18)
    } else if i < 1235 {
        top(r, i - 1170)
    } else {
        inner(r, i - 1235, 13)
    }
}

fn at(l: Branch<'_>, r: Branch<'_>, i: usize) -> Gate {
    if let Some((a, b, offset)) = initial_addresses(i) {
        let (x, y) = inputs(l, r, i);
        Gate {
            a: operand(x, a),
            b: operand(y, b),
            offset,
        }
    } else {
        let a = GateExpr {
            constant: [0; 4],
            terms: Vec::new(),
        };
        let b = GateExpr {
            constant: [0; 4],
            terms: Vec::new(),
        };
        Gate {
            a,
            b,
            offset: 4 * i,
        }
    }
}

pub(crate) fn build(l: Branch<'_>, r: Branch<'_>) -> Option<Vec<Gate>> {
    if !shape(l, 18, 20) || !shape(r, 13, 10) {
        return None;
    }
    let mut out = Vec::with_capacity(1745);
    let mut i = 0;
    while i < 1745 {
        out.push(at(l, r, i));
        i += 1;
    }
    Some(out)
}
