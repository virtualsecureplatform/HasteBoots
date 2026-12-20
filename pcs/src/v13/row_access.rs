//! Access to the retained PBS trace and transformed key. The public
//! row geometry separates witness, blind-key and flag columns.

use super::accumulator::Word;
use super::pbs::{Step, Trace};
use super::{LookupTrace, RowSource, SwitchingTrace};

impl<T: Word> SwitchingTrace for Trace<T> {
    #[inline]
    fn nonce(&self, j: usize) -> u64 {
        self.nonce[0][j].to_word()
    }

    #[inline]
    fn increment(&self, half: usize, j: usize) -> u64 {
        self.increment[half][j].to_word()
    }
}

impl<T: Word> LookupTrace for Trace<T> {
    #[inline]
    fn delta(&self, round: usize, half: usize, column: usize) -> u64 {
        self.steps[round].delta[half][column].to_word()
    }

    #[inline]
    fn mask(&self, column: usize) -> u64 {
        self.nonce(column)
    }
}

#[inline]
fn cell<T: Word>(step: &Step<T>, j: usize, source: RowSource) -> T {
    match source {
        RowSource::Digit(h, level) => {
            T::from_word(super::gadget_digit(step.delta[h][j].to_word(), 8, level))
        }
        RowSource::Difference(h) => step.delta[h][j],
        RowSource::Flag(h) => T::from_word(super::top_flag(step.delta[h][j].to_word()) as u64),
        RowSource::Accumulator(h, kind) => {
            let a = step.before[h][j];
            let d = step.delta[h][j];
            let e = step.product[h][j];
            match kind {
                0 => e,
                1 => a,
                2 => d.plus(a),
                3 => d,
                _ => a.plus(e),
            }
        }
    }
}

#[inline]
pub(crate) fn witness<T: Word>(trace: &Trace<T>, row: usize, column: usize) -> T {
    let Some((i, j)) = super::row_position(row, column) else {
        return T::from_word(0);
    };
    cell(&trace.steps[i], j, super::row_source(row))
}

#[inline]
pub(crate) fn flags<T: Word>(trace: &Trace<T>, row: usize, column: usize) -> T {
    witness(trace, 180 + row, column)
}

#[inline]
pub(crate) fn blind<T: Word>(key: &[[Vec<T>; 2]], row: usize, column: usize) -> T {
    let Some((control, pos)) = super::row_position(row, column) else {
        return T::from_word(0);
    };
    let (entry, half) = super::blind_entry(control, row);
    key[entry][half][pos]
}

#[inline]
pub(crate) fn switching<T: Word>(key: &[[Vec<T>; 2]], row: usize, column: usize) -> T {
    let (half, pos) = super::switch_position(column);
    key[row][half][pos]
}
