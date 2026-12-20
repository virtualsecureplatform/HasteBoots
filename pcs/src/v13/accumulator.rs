//! Field-valued coefficient loops for the registered PBS. Keys and
//! inputs have passed the public shape and canonicality checks.

use super::Inputs;

pub(crate) trait Word: Copy {
    fn from_word(x: u64) -> Self;
    fn to_word(self) -> u64;
    fn plus(self, rhs: Self) -> Self;
    fn minus(self, rhs: Self) -> Self;
    fn negated(self) -> Self;
}

#[inline]
pub(crate) fn angle<T: Word>(words: &Inputs, i: usize) -> usize {
    let a = T::from_word(words[i]);
    let b = T::from_word(words[729 + i]);
    super::rotation(a.plus(b).to_word()) as usize
}

#[inline]
pub(crate) fn seed<T: Word>(scale: T, row: &mut [T], shift: usize) {
    let mut j = 0;
    while j < 1024 {
        let (source, negate) = super::rotation_source(j, shift);
        let value = if source < 768 { scale } else { scale.negated() };
        row[j] = if negate { value.negated() } else { value };
        j += 1;
    }
}

#[inline]
pub(crate) fn difference<T: Word>(before: &[T], shift: usize, delta: &mut [T]) {
    let mut j = 0;
    while j < 1024 {
        let (source, negate) = super::rotation_source(j, shift);
        let value = before[source];
        let signed = if negate { value.negated() } else { value };
        delta[j] = signed.minus(before[j]);
        j += 1;
    }
}

#[inline]
pub(crate) fn combine<T: Word>(before: &[T], product: &[T], after: &mut [T]) {
    let mut j = 0;
    while j < 1024 {
        after[j] = before[j].plus(product[j]);
        j += 1;
    }
}

#[inline]
pub(crate) fn nonce<T: Word>(mask: &[T], out: &mut [T]) {
    let mut j = 0;
    while j < 1024 {
        out[j] = mask[j].negated();
        j += 1;
    }
}

#[inline]
pub(crate) fn output<T: Word>(body: T, increment: &[Vec<T>; 2], i: usize) -> u64 {
    if i == 0 {
        increment[0][0].to_word()
    } else if i == 728 {
        body.plus(increment[1][0]).to_word()
    } else {
        increment[0][1024 - i].negated().to_word()
    }
}
