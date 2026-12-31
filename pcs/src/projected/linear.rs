//! Two representations of the same linear functional. The prover uses
//! a transposed FFT to obtain all coefficients for partial sumcheck.
//! The verifier evaluates only the residual weights at the terminal table.
use super::*;
use pcs::whir::{bit_reverse_index, fft_bit_reversed_ext};
use std::borrow::Cow;

pub(super) fn eq(point: &[E]) -> Vec<E> {
    let mut a = vec![E::one()];
    for &z in point {
        let half = a.len();
        a.resize(half * 2, E::zero());
        for j in 0..half {
            let t = a[j] * z;
            a[j + half] = t;
            a[j] -= t;
        }
    }
    a
}

// Row index bits occupy the high end of the flattened table.
// Within the row index, consume bits least significant first.
pub(super) fn fold_rows(values: &mut Vec<E>, k: usize, z: E) {
    let half = values.len() / 2;
    for j in 0..half {
        let a = j + j / k * k;
        values[j] = values[a] + z * (values[a + k] - values[a]);
    }
    values.truncate(half);
}

pub(super) fn polynomial(a: &[E], w: &[E], k: usize) -> [E; 2] {
    let mut c = E::zero();
    let mut quad = E::zero();
    for (x, y) in a.chunks_exact(2 * k).zip(w.chunks_exact(2 * k)) {
        c += E::dot_ext(&x[..k], &y[..k]);
        for j in 0..k {
            quad += (x[j + k] - x[j]) * (y[j + k] - y[j]);
        }
    }
    [c, quad]
}

pub(super) fn next(sum: E, [c, quad]: [E; 2], z: E) -> E {
    // g(0)+g(1)=sum determines the omitted linear coefficient.
    c + z * ((sum - c - c - quad) + z * quad)
}

pub(super) fn fold_base(a: &[F], k: usize, weights: &[E]) -> Vec<E> {
    let mut result = vec![E::zero(); k];
    for (&x, row) in weights.iter().zip(a.chunks_exact(k)) {
        for (v, &m) in result.iter_mut().zip(row) {
            *v += x * m;
        }
    }
    result
}

pub(super) struct Claims {
    pub value: E,
    pub points: Vec<Vec<E>>,
    pub ids: Vec<usize>,
    pub values: Vec<E>,
}
impl Claims {
    pub fn new(
        value: E,
        points: Vec<Vec<E>>,
        answers: &[E],
        fold: &[E],
        ids: Vec<usize>,
        queried: Vec<E>,
    ) -> Self {
        let mut values = answers
            .chunks_exact(fold.len())
            .map(|v| E::dot_ext(v, fold))
            .collect::<Vec<_>>();
        values.extend(queried);
        Self {
            value,
            points,
            ids,
            values,
        }
    }
    pub fn batch(&self, tape: &mut Tape) -> (E, Vec<E>) {
        let coeff = tape.draw(5, 1 + self.values.len());
        (
            coeff[0] * self.value + E::dot_ext(&coeff[1..], &self.values),
            coeff,
        )
    }

    // An orbit row is (1,x,...,x^(k-1)). Accumulate its scale at
    // exponent j before computing all k coordinates via one forward FFT.
    fn powers(&self, plan: &Plan, coeff: &[E], mut add: impl FnMut(usize, E)) {
        for (&j, &c) in self.ids.iter().zip(&coeff[1 + self.points.len()..]) {
            let (i, w, unit) = plan.window(j);
            assert!(unit);
            add(i, c);
            for (u, &x) in w.iter().enumerate() {
                add((i + u + 1) % plan.n, c * x);
            }
        }
    }
    pub fn materialize(&self, plan: &Plan, w: &mut [E], coeff: &[E]) {
        let mut a = vec![E::zero(); plan.n];
        self.powers(plan, coeff, |i, c| a[i] += c);
        let b = fft_bit_reversed_ext::<F, E>(&a, plan.n, plan.root);
        for (j, x) in w.iter_mut().enumerate() {
            *x = *x * coeff[0] + b[bit_reverse_index(j, plan.n.ilog2() as usize)];
        }
        for (p, &scale) in self.points.iter().zip(&coeff[1..]) {
            for (x, y) in w.iter_mut().zip(eq(p)) {
                *x += scale * y;
            }
        }
    }
}

struct Tensor {
    scale: E,
    // Factors for Boolean coordinates, low bit first.
    factors: Vec<[E; 2]>,
}

pub(super) struct Residual<'a> {
    explicit: Cow<'a, [E]>,
    scale: E,
    terms: Vec<Tensor>,
    // Base-field generator (1, x, x², ...) and extension-field scale.
    powers: Vec<(F, E)>,
}
impl<'a> Residual<'a> {
    pub fn new(weights: &'a [E]) -> Self {
        Self {
            explicit: Cow::Borrowed(weights),
            scale: E::one(),
            terms: vec![],
            powers: vec![],
        }
    }
    pub fn add(&mut self, c: &Claims, plan: &Plan, coeff: &[E]) {
        // A common scalar commutes with every subsequent linear fold.
        self.scale *= coeff[0];
        for t in &mut self.terms {
            t.scale *= coeff[0];
        }
        for (p, &scale) in c.points.iter().zip(&coeff[1..]) {
            self.terms.push(Tensor {
                scale,
                factors: p.iter().map(|&x| [E::one() - x, x]).collect(),
            });
        }
        for (_, scale) in &mut self.powers {
            *scale *= coeff[0];
        }
        c.powers(plan, coeff, |j, scale| {
            self.powers.push((power(plan.root, j), scale))
        });
    }
    pub fn fold(&mut self, k: usize, point: &[E]) {
        // Combine the row folds once, without copying the large input.
        // Column blocks are disjoint and read each source row contiguously.
        let rows = eq(point);
        assert_eq!(self.explicit.len(), k * rows.len());
        let mut out = vec![E::zero(); k];
        let block = 256;
        out.par_chunks_mut(block)
            .enumerate()
            .for_each(|(index, dst)| {
                let start = index * block;
                for (&weight, row) in rows.iter().zip(self.explicit.chunks_exact(k)) {
                    for (v, &x) in dst.iter_mut().zip(&row[start..]) {
                        *v += weight * x;
                    }
                }
            });
        self.explicit = Cow::Owned(out);
        for &mut (x, ref mut scale) in &mut self.powers {
            let mut y = power(x, k);
            for &z in point {
                *scale *= E::one() + z * (y - F::one());
                y *= y;
            }
        }
        let keep = k.ilog2() as usize;
        for term in &mut self.terms {
            for (&z, [lo, hi]) in point.iter().zip(term.factors.drain(keep..)) {
                term.scale *= lo + z * (hi - lo);
            }
        }
    }
    pub fn finish(self) -> Vec<E> {
        let mut out = self.explicit.into_owned();
        for v in &mut out {
            *v *= self.scale;
        }
        let mut tmp = vec![E::zero(); out.len()];
        for term in self.terms {
            tmp[0] = term.scale;
            for (j, [lo, hi]) in term.factors.into_iter().enumerate() {
                let half = 1 << j;
                for i in 0..half {
                    tmp[i + half] = tmp[i] * hi;
                    tmp[i] *= lo;
                }
            }
            for (x, &y) in out.iter_mut().zip(&tmp) {
                *x += y;
            }
        }
        // Group geometric progressions by worker, then add the partial
        // vectors. Each recurrence uses a base-field multiplier.
        let k = out.len();
        let partials = self
            .powers
            .par_chunks(256)
            .map(|chunk| {
                let mut sums = vec![E::zero(); k];
                for &(x, mut scale) in chunk {
                    for v in &mut sums {
                        *v += scale;
                        scale *= x;
                    }
                }
                sums
            })
            .collect::<Vec<_>>();
        for sums in partials {
            for (x, y) in out.iter_mut().zip(sums) {
                *x += y;
            }
        }
        out
    }
}

// In PBS, all source rows are opened at the same BatchFold point.
// Keep the equality tensor factored throughout, including on the first
// round. The dense verifier above remains the standalone reference.
#[cfg(feature = "projected-pbs")]
impl Residual<'static> {
    pub(super) fn at_point(point: &[E]) -> Self {
        let mut residual = Self::new(&[]);
        residual.terms.push(Tensor {
            scale: E::one(),
            factors: point.iter().map(|&x| [E::one() - x, x]).collect(),
        });
        residual
    }

    pub(super) fn fold_point(&mut self, k: usize, point: &[E]) {
        let keep = k.ilog2() as usize;
        for term in &mut self.terms {
            let high = &term.factors[keep..];
            debug_assert_eq!(high.len(), point.len());
            for (&z, &[lo, hi]) in point.iter().zip(high) {
                term.scale *= lo + z * (hi - lo);
            }
            term.factors.truncate(keep);
        }
        for (x, scale) in &mut self.powers {
            let mut high = power(*x, k);
            for &z in point {
                *scale *= E::one() + z * (high - F::one());
                high *= high;
            }
        }
    }

    pub(super) fn finish_point(mut self) -> Vec<E> {
        let k = 1usize << self.terms[0].factors.len();
        self.explicit = Cow::Owned(vec![E::zero(); k]);
        self.finish()
    }
}
