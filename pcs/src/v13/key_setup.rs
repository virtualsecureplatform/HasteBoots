//! Coefficient storage for the registered evaluation key. Validate both
//! matrices before touching the transform or launching any worker.

use super::product::{Plan, Word};

fn fits<T>(rows: &[[Vec<T>; 2]], count: usize) -> bool {
    if rows.len() != count {
        return false;
    }
    let mut i = 0;
    while i < count {
        if rows[i][0].len() != 1024 || rows[i][1].len() != 1024 {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn dimensions<T>(blind: &[[Vec<T>; 2]], switch: &[[Vec<T>; 2]]) -> bool {
    fits(blind, 11648) && fits(switch, 13)
}

#[inline]
fn polynomial<T: Word, P: Plan<T>>(plan: &P, x: &mut [T]) {
    let mut i = 0;
    while i < 1024 {
        x[i] = T::small(x[i].canonical());
        i += 1;
    }
    plan.forward(x);
}

/// Both transforms operate in place on the worker's own row.
#[inline]
pub(crate) fn prepare<T: Word, P: Plan<T>>(plan: &P, row: &mut [Vec<T>; 2]) {
    polynomial(plan, &mut row[0]);
    polynomial(plan, &mut row[1]);
}
