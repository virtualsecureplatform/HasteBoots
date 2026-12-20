//! Registered public PBS evaluation with optional trace retention.
//! The checked constructor provides complete transformed key slices.

use super::{Inputs, RotationRound, accumulator, product};

type Cipher<T> = [Vec<T>; 2];

pub(crate) trait Plan<T>: product::Plan<T> {
    fn zero_row(&self) -> Vec<T>;
}

pub(crate) struct Step<T> {
    pub(crate) before: Cipher<T>,
    pub(crate) delta: Cipher<T>,
    pub(crate) product: Cipher<T>,
}

pub(crate) struct Trace<T> {
    pub(crate) steps: Vec<Step<T>>,
    pub(crate) nonce: [Vec<T>; 1],
    pub(crate) increment: Cipher<T>,
    pub(crate) body: T,
}

impl<T: accumulator::Word> Trace<T> {
    /// Canonical LWE coefficients followed by the biased body.
    pub(crate) fn output(&self) -> [u64; 729] {
        let mut words = [0; 729];
        let mut i = 0;
        while i < 729 {
            words[i] = accumulator::output(self.body, &self.increment, i);
            i += 1;
        }
        words
    }
}

/// The two pre-bias polynomials in transcript order.
pub(crate) fn accumulator_words<T: accumulator::Word>(acc: &Cipher<T>) -> [u64; 2048] {
    let mut words = [0; 2048];
    let mut i = 0;
    while i < 2048 {
        let (half, pos) = super::switch_position(i);
        words[i] = acc[half][pos].to_word();
        i += 1;
    }
    words
}

struct State<T> {
    acc: Cipher<T>,
    steps: Vec<Step<T>>,
    digit: Vec<T>,
    spare: Option<Cipher<T>>,
}

struct Blind<'a, T, P> {
    plan: &'a P,
    rows: &'a [Cipher<T>],
    words: &'a Inputs,
    save: bool,
}

#[inline]
fn zero<T, P: Plan<T>>(plan: &P) -> Cipher<T> {
    [plan.zero_row(), plan.zero_row()]
}

#[inline]
fn initial<T: accumulator::Word, P: Plan<T>>(plan: &P, words: &Inputs, scale: T) -> Cipher<T> {
    let body = accumulator::angle::<T>(words, 728);
    let shift = super::inverse_rotation(body);
    let mut acc = zero(plan);
    accumulator::seed(scale, &mut acc[1], shift);
    acc
}

#[inline]
fn difference<T: accumulator::Word>(
    acc: &Cipher<T>,
    shift: usize,
    mut delta: Cipher<T>,
) -> Cipher<T> {
    accumulator::difference(&acc[0], shift, &mut delta[0]);
    accumulator::difference(&acc[1], shift, &mut delta[1]);
    delta
}

#[inline]
fn combine<T: accumulator::Word>(
    acc: &Cipher<T>,
    product: &Cipher<T>,
    mut next: Cipher<T>,
) -> Cipher<T> {
    accumulator::combine(&acc[0], &product[0], &mut next[0]);
    accumulator::combine(&acc[1], &product[1], &mut next[1]);
    next
}

#[inline]
fn selected<T>(rows: &[Cipher<T>], i: usize) -> &[Cipher<T>] {
    let offset = 16 * i;
    &rows[offset..offset + 16]
}

#[inline]
fn workspace<T, P: Plan<T>>(plan: &P, spare: Option<Cipher<T>>) -> Cipher<T> {
    match spare {
        Some(row) => row,
        None => zero(plan),
    }
}

impl<T: accumulator::Word + product::Word, P: Plan<T>> RotationRound<State<T>> for Blind<'_, T, P> {
    #[inline]
    fn advance(&self, i: usize, state: State<T>) -> State<T> {
        let State {
            acc,
            mut steps,
            mut digit,
            spare,
        } = state;
        let shift = accumulator::angle::<T>(self.words, i);
        let buf = workspace(self.plan, spare);
        let delta = difference(&acc, shift, buf);
        let product = product::multiply(
            self.plan,
            selected(self.rows, i),
            &delta,
            8,
            8,
            zero(self.plan),
            &mut digit,
        );
        if self.save {
            let next = combine(&acc, &product, zero(self.plan));
            steps.push(Step {
                before: acc,
                delta,
                product,
            });
            State {
                acc: next,
                steps,
                digit,
                spare: None,
            }
        } else {
            // The old difference and accumulator alternate across rounds.
            let next = combine(&acc, &product, delta);
            State {
                acc: next,
                steps,
                digit,
                spare: Some(acc),
            }
        }
    }
}

#[inline]
fn finish<T: accumulator::Word + product::Word, P: Plan<T>>(
    plan: &P,
    key: &[Cipher<T>],
    state: State<T>,
    scale: T,
) -> (Trace<T>, Cipher<T>) {
    let State {
        acc,
        steps,
        mut digit,
        ..
    } = state;
    let mut nonce = plan.zero_row();
    accumulator::nonce(&acc[0], &mut nonce);
    let source = [nonce];
    let increment = product::multiply(plan, key, &source, 5, 13, zero(plan), &mut digit);
    let body = acc[1][0].plus(scale);
    (
        Trace {
            steps,
            nonce: source,
            increment,
            body,
        },
        acc,
    )
}

#[inline]
pub(crate) fn evaluate<T: accumulator::Word + product::Word, P: Plan<T>>(
    plan: &P,
    blind: &[Cipher<T>],
    switch: &[Cipher<T>],
    words: &Inputs,
    save: bool,
) -> (Trace<T>, Cipher<T>) {
    let scale = T::from_word(18446744069414584321 / 8);
    let acc = initial(plan, words, scale);
    let steps = if save {
        Vec::with_capacity(728)
    } else {
        Vec::new()
    };
    let state = State {
        acc,
        steps,
        digit: plan.zero_row(),
        spare: None,
    };
    let round = Blind {
        plan,
        rows: blind,
        words,
        save,
    };
    let final_state = super::blind_rounds(&round, state);
    finish(plan, switch, final_state, scale)
}
