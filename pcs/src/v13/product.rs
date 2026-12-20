//! Shared digit and product loops for blind rotation and key switching.
//! The caller supplies a transformed key, zero output and one reusable
//! 1024-word workspace. All rows have the public profile length.

pub(crate) trait Word: Sized {
    fn canonical(&self) -> u64;
    fn small(value: u64) -> Self;
    fn plus_product(&self, a: &Self, b: &Self) -> Self;
}

pub(crate) trait Plan<T> {
    fn forward(&self, x: &mut [T]);
    fn inverse(&self, x: &mut [T]);
}

#[inline]
fn decompose<T: Word>(source: &[T], bits: usize, index: usize, digit: &mut [T]) {
    let mut i = 0;
    while i < 1024 {
        digit[i] = T::small(super::gadget_digit(source[i].canonical(), bits, index));
        i += 1;
    }
}

#[inline]
fn accumulate<T: Word>(result: &mut [T], digit: &[T], key: &[T]) {
    let mut i = 0;
    while i < 1024 {
        result[i] = result[i].plus_product(&digit[i], &key[i]);
        i += 1;
    }
}

#[inline]
fn add_row<T: Word>(result: &mut [Vec<T>; 2], digit: &[T], key: &[Vec<T>; 2]) {
    accumulate(&mut result[0], digit, &key[0]);
    accumulate(&mut result[1], digit, &key[1]);
}

pub(crate) fn multiply<T: Word, P: Plan<T>>(
    plan: &P,
    key: &[[Vec<T>; 2]],
    source: &[Vec<T>],
    bits: usize,
    levels: usize,
    mut result: [Vec<T>; 2],
    digit: &mut [T],
) -> [Vec<T>; 2] {
    let mut level = 0;
    while level < key.len() {
        let poly: &[T] = &source[level / levels];
        decompose(poly, bits, level % levels, digit);
        plan.forward(digit);
        add_row(&mut result, digit, &key[level]);
        level += 1;
    }
    plan.inverse(&mut result[0]);
    plan.inverse(&mut result[1]);
    result
}
