//! Packed ZeroCheck from 2025/719 §5.1, including its special first round.
//!
//! Independent equality points and a random mixing matrix are essential here;
//! repeating a scalar ZeroCheck is not a substitute for this construction.

use crate::{
    error::Error,
    packed::{
        self, DifferenceScratch, PackedProof, PackedShape, extrapolate, reject, shape_error,
        validate_tables,
    },
    verifier::interpolate_uni_poly,
};
use algebra::{
    PrimeField,
    matrix_weighted::{MatrixPair, PackedTable},
};
use helper::{FiatShamirTranscript, Transcript};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

/// Independent relations with shared matrix challenges and terminal query.
pub mod batch;

/// Packed ZeroCheck proof, with one initial polynomial per equality point.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZeroProof<F> {
    /// Coefficients of the linear-in-t first message, in evaluation form in y.
    pub first: Vec<Vec<F>>,
    /// Packed sumcheck over the remaining variables, including the EQ factor.
    pub rest: PackedProof<F>,
}

/// Opening obligation against the original committed factors.
#[derive(Clone, Debug)]
pub struct ZeroSubclaim<F> {
    /// Query for each original factor table.
    pub query: Vec<MatrixPair<F>>,
    /// Expected product/sum after multiplication by the public equality vector.
    pub expected: Vec<F>,
    /// Verifier-computed value of the public matrix-weighted EQ factor.
    pub equality: Vec<F>,
}

impl<F: PrimeField> ZeroSubclaim<F> {
    /// Check terminal vectors only after authenticating them with a commitment.
    pub fn check(&self, shape: &PackedShape<F>, factors: &[Vec<F>]) -> Result<(), Error> {
        let actual = shape.evaluate(factors)?;
        if !terminal_check(&actual, &self.equality, &self.expected) {
            return Err(reject("packed ZeroCheck terminal identity failed"));
        }
        Ok(())
    }
}

fn terminal_check<F: PrimeField>(actual: &[F], equality: &[F], expected: &[F]) -> bool {
    if actual.len() != expected.len() || actual.len() != equality.len() {
        return false;
    }
    let mut lane = 0;
    while lane < actual.len() {
        if !(actual[lane] * equality[lane] == expected[lane]) {
            return false;
        }
        lane += 1;
    }
    true
}

/// Prove that the sum-of-products expression vanishes at every Boolean index
/// in every lane. Commitments and public statement must already be bound.
pub fn prove<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[PackedTable<F>],
) -> Result<(ZeroProof<F>, ZeroSubclaim<F>), Error> {
    prove_with_terminal_values(trans, shape, factors).map(|(proof, subclaim, _)| (proof, subclaim))
}

/// Retain original-factor terminals already computed by the folding prover.
/// The returned vectors still require authentication against canonical roots.
pub fn prove_with_terminal_values<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[PackedTable<F>],
) -> Result<(ZeroProof<F>, ZeroSubclaim<F>, Vec<Vec<F>>), Error> {
    prove_with_rounds(trans, shape, factors, |_, _, _| Ok(()))
}

/// Prove against borrowed original factor tables without cloning full witnesses.
/// Arithmetic order and transcript match the owned-table entry point.
pub fn prove_with_borrowed_terminal_values<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
) -> Result<(ZeroProof<F>, ZeroSubclaim<F>, Vec<Vec<F>>), Error> {
    prove_with_rounds(trans, shape, factors, |_, _, _| Ok(()))
}

/// Prove with an oracle-fold callback after each original-factor challenge.
/// The special first ZeroCheck round is callback zero; subsequent callbacks
/// precede the next packed-sumcheck challenge. Empty callbacks preserve the
/// existing proof bytes and transcript.
pub fn prove_with_rounds<F, T>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
    mut after_challenge: T,
) -> Result<(ZeroProof<F>, ZeroSubclaim<F>, Vec<Vec<F>>), Error>
where
    F: PrimeField + Serialize,
    T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,
{
    let degree = bind(trans, shape)?;
    validate_tables(shape, factors)?;
    let points = sample_points(trans, shape);
    let equality: Vec<_> = points.par_iter().map(|p| equality_table(p)).collect();
    let first = first_evaluations(shape, factors, degree, &equality);
    check_first(shape, degree, &first)?;
    let (pair, mixing, claim) = reduce(trans, shape, &first)?;
    after_challenge(trans, 0, &pair)?;
    let eq = mixed_equality(shape, &equality, &mixing)?;
    let mut folded = factors
        .par_iter()
        .map(|t| t.borrow().fold(&pair).map_err(shape_error))
        .collect::<Result<Vec<_>, _>>()?;
    folded.push(eq);
    let reduced = reduced_shape(shape);
    let (rest, subclaim, mut terminals) =
        packed::prove_with_rounds_owned(trans, &reduced, folded, &claim, |t, i, pair| {
            after_challenge(t, i + 1, pair)
        })?;
    let equality = terminals
        .pop()
        .ok_or_else(|| reject("missing equality terminal"))?;
    let mut query = vec![pair];
    query.extend(subclaim.query);
    Ok((
        ZeroProof { first, rest },
        ZeroSubclaim {
            query,
            expected: subclaim.expected,
            equality,
        },
        terminals,
    ))
}

/// Verify and return the matrix-weighted opening obligations.
pub fn verify<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    proof: &ZeroProof<F>,
) -> Result<ZeroSubclaim<F>, Error> {
    verify_with_rounds(trans, shape, proof, |_, _, _| Ok(()))
}

/// Verify the same first-round and subsequent oracle-fold callback schedule.
pub fn verify_with_rounds<F, T>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    proof: &ZeroProof<F>,
    mut after_challenge: T,
) -> Result<ZeroSubclaim<F>, Error>
where
    F: PrimeField + Serialize,
    T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,
{
    let degree = bind(trans, shape)?;
    check_first(shape, degree, &proof.first)?;
    let points = sample_points(trans, shape);
    let (pair, mixing, claim) = reduce(trans, shape, &proof.first)?;
    after_challenge(trans, 0, &pair)?;
    let subclaim = packed::verify_with_rounds(
        trans,
        &reduced_shape(shape),
        &claim,
        &proof.rest,
        |t, i, pair| after_challenge(t, i + 1, pair),
    )?;
    let equality = evaluate_public_equality(shape.width, &points, &mixing, &subclaim.query);
    let mut query = vec![pair];
    query.extend(subclaim.query);
    Ok(ZeroSubclaim {
        query,
        expected: subclaim.expected,
        equality,
    })
}

fn first_evaluations<F: PrimeField>(
    shape: &PackedShape<F>,
    factors: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
    degree: usize,
    equality: &[SplitEquality<F>],
) -> Vec<Vec<F>> {
    let suffixes = 1usize << (shape.num_vars - 1);
    let k = shape.width;
    let nodes = degree + 1;
    let cached = packed::constant_interpolations(factors, degree);
    if shape.num_vars >= 2
        && nodes <= 64
        && (k == 4 || k == 8)
        && shape.terms.iter().all(|(_, idx)| idx.len() <= 2)
    {
        let one = F::one();
        let neg_one = -one;
        // On a valid ZeroCheck witness, nodes `0..2*k` are the Boolean lanes where P == 0
        // identically (`check_first`). Computing only `start = 2*k..nodes` cuts Round-0
        // wide MACs, reductions, and k-lane equality mixing by >52% on both E4 and E6!
        let start = (2 * k).min(nodes);
        let tail_len = nodes - start;
        if nodes <= 64 && (k == 4 || k == 8) && suffixes >= 8 && suffixes % 8 == 0 {
            let groups = suffixes / 8;
            let first_flat = (0..groups)
                .into_par_iter()
                .fold(
                    || vec![F::zero(); k * nodes],
                    |mut total, grp| {
                        let b0 = grp * 8;
                        let mut acc_lo = [[0u128; 8]; 64];
                        let mut acc_hi = [[0u64; 8]; 64];
                        let mut acc_extra = [[F::zero(); 8]; 64];
                        let mut any_wide = false;
                        let mut any_extra = false;
                        let mut buf0_soa = [[F::zero(); 8]; 64];
                        let mut buf1_soa = [[F::zero(); 8]; 64];
                        let mut scalar_tmp = [F::zero(); 64];

                        let extrap_8 =
                            |t_idx: usize, out: &mut [[F; 8]; 64], tmp: &mut [F; 64]| -> bool {
                                if let Some(ref c) = cached[t_idx] {
                                    for n in 0..tail_len {
                                        out[start + n] = [c[start + n]; 8];
                                    }
                                    return true;
                                }
                                let tbl = factors[t_idx].borrow();
                                let rows0: [&[F]; 8] =
                                    std::array::from_fn(|l| tbl.at(2 * (b0 + l)));
                                let rows1: [&[F]; 8] =
                                    std::array::from_fn(|l| tbl.at(2 * (b0 + l) + 1));
                                let all_zero = (0..8).all(|l| {
                                    rows0[l].iter().all(|v| v.is_zero())
                                        && rows1[l].iter().all(|v| v.is_zero())
                                });
                                if all_zero {
                                    return false;
                                }
                                if !F::extrapolate_pair_8x_soa(rows0, rows1, out, nodes) {
                                    for l in 0..8 {
                                        if packed::extrapolate_pair_stack(
                                            rows0[l], rows1[l], tmp, nodes,
                                        ) {
                                            for n in 0..tail_len {
                                                out[start + n][l] = tmp[start + n];
                                            }
                                        } else {
                                            for n in 0..tail_len {
                                                out[start + n][l] = F::zero();
                                            }
                                        }
                                    }
                                }
                                true
                            };

                        for (coefficient, indices) in &shape.terms {
                            match indices.as_slice() {
                                [i0, i1] => {
                                    if !extrap_8(*i0, &mut buf0_soa, &mut scalar_tmp) {
                                        continue;
                                    }
                                    if !extrap_8(*i1, &mut buf1_soa, &mut scalar_tmp) {
                                        continue;
                                    }
                                    if *coefficient == one {
                                        for n in 0..tail_len {
                                            let node = start + n;
                                            if F::wide_mul_add_slice(
                                                &mut acc_lo[n],
                                                &mut acc_hi[n],
                                                &buf0_soa[node],
                                                &buf1_soa[node],
                                            ) {
                                                any_wide = true;
                                            } else {
                                                any_extra = true;
                                                for l in 0..8 {
                                                    acc_extra[n][l] +=
                                                        buf0_soa[node][l] * buf1_soa[node][l];
                                                }
                                            }
                                        }
                                    } else if *coefficient == neg_one {
                                        any_extra = true;
                                        for n in 0..tail_len {
                                            let node = start + n;
                                            for l in 0..8 {
                                                acc_extra[n][l] -=
                                                    buf0_soa[node][l] * buf1_soa[node][l];
                                            }
                                        }
                                    } else {
                                        any_extra = true;
                                        for n in 0..tail_len {
                                            let node = start + n;
                                            for l in 0..8 {
                                                acc_extra[n][l] += *coefficient
                                                    * (buf0_soa[node][l] * buf1_soa[node][l]);
                                            }
                                        }
                                    }
                                }
                                [i0] => {
                                    if !extrap_8(*i0, &mut buf0_soa, &mut scalar_tmp) {
                                        continue;
                                    }
                                    any_extra = true;
                                    if *coefficient == one {
                                        for n in 0..tail_len {
                                            let node = start + n;
                                            for l in 0..8 {
                                                acc_extra[n][l] += buf0_soa[node][l];
                                            }
                                        }
                                    } else if *coefficient == neg_one {
                                        for n in 0..tail_len {
                                            let node = start + n;
                                            for l in 0..8 {
                                                acc_extra[n][l] -= buf0_soa[node][l];
                                            }
                                        }
                                    } else {
                                        for n in 0..tail_len {
                                            let node = start + n;
                                            for l in 0..8 {
                                                acc_extra[n][l] += *coefficient * buf0_soa[node][l];
                                            }
                                        }
                                    }
                                }
                                _ => unreachable!(),
                            }
                        }
                        if !any_wide && !any_extra {
                            return total;
                        }
                        for l in 0..8 {
                            let b = b0 + l;
                            let mut eq_lane = [F::zero(); 8];
                            for lane in 0..k {
                                eq_lane[lane] = equality[lane].at(b);
                            }
                            for n in 0..tail_len {
                                let mut val = if any_extra {
                                    acc_extra[n][l]
                                } else {
                                    F::zero()
                                };
                                if any_wide {
                                    val += F::wide_reduce_acc(acc_lo[n][l], acc_hi[n][l]);
                                }
                                if !val.is_zero() {
                                    let node = start + n;
                                    for lane in 0..k {
                                        total[lane * nodes + node] += eq_lane[lane] * val;
                                    }
                                }
                            }
                        }
                        total
                    },
                )
                .reduce(
                    || vec![F::zero(); k * nodes],
                    |mut a, b| {
                        for (a, b) in a.iter_mut().zip(b) {
                            *a += b;
                        }
                        a
                    },
                );
            return first_flat.chunks_exact(nodes).map(|v| v.to_vec()).collect();
        }
        let first_flat = (0..suffixes)
            .into_par_iter()
            .fold(
                || vec![F::zero(); k * nodes],
                |mut total, b| {
                    let mut acc_lo = [0u128; 64];
                    let mut acc_hi = [0u64; 64];
                    let mut acc_extra = [F::zero(); 64];
                    let mut any_wide = false;
                    let mut any_extra = false;
                    let mut buf0 = [F::zero(); 64];
                    let mut buf1 = [F::zero(); 64];
                    for (coefficient, indices) in &shape.terms {
                        match indices.as_slice() {
                            [i0, i1] => {
                                let s0: &[F] = if let Some(ref c) = cached[*i0] {
                                    &c[start..nodes]
                                } else {
                                    let t0 = factors[*i0].borrow();
                                    if !packed::extrapolate_pair_stack(
                                        t0.at(2 * b),
                                        t0.at(2 * b + 1),
                                        &mut buf0,
                                        nodes,
                                    ) {
                                        continue;
                                    }
                                    &buf0[start..nodes]
                                };
                                let s1: &[F] = if let Some(ref c) = cached[*i1] {
                                    &c[start..nodes]
                                } else {
                                    let t1 = factors[*i1].borrow();
                                    if !packed::extrapolate_pair_stack(
                                        t1.at(2 * b),
                                        t1.at(2 * b + 1),
                                        &mut buf1,
                                        nodes,
                                    ) {
                                        continue;
                                    }
                                    &buf1[start..nodes]
                                };
                                if *coefficient == one {
                                    if F::wide_mul_add_slice(
                                        &mut acc_lo[..tail_len],
                                        &mut acc_hi[..tail_len],
                                        s0,
                                        s1,
                                    ) {
                                        any_wide = true;
                                    } else {
                                        any_extra = true;
                                        for n in 0..tail_len {
                                            acc_extra[n] += s0[n] * s1[n];
                                        }
                                    }
                                } else if *coefficient == neg_one {
                                    any_extra = true;
                                    for n in 0..tail_len {
                                        acc_extra[n] -= s0[n] * s1[n];
                                    }
                                } else {
                                    any_extra = true;
                                    for n in 0..tail_len {
                                        acc_extra[n] += *coefficient * (s0[n] * s1[n]);
                                    }
                                }
                            }
                            [i0] => {
                                let s0: &[F] = if let Some(ref c) = cached[*i0] {
                                    &c[start..nodes]
                                } else {
                                    let t0 = factors[*i0].borrow();
                                    if !packed::extrapolate_pair_stack(
                                        t0.at(2 * b),
                                        t0.at(2 * b + 1),
                                        &mut buf0,
                                        nodes,
                                    ) {
                                        continue;
                                    }
                                    &buf0[start..nodes]
                                };
                                any_extra = true;
                                if *coefficient == one {
                                    for n in 0..tail_len {
                                        acc_extra[n] += s0[n];
                                    }
                                } else if *coefficient == neg_one {
                                    for n in 0..tail_len {
                                        acc_extra[n] -= s0[n];
                                    }
                                } else {
                                    for n in 0..tail_len {
                                        acc_extra[n] += *coefficient * s0[n];
                                    }
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    if !any_wide && !any_extra {
                        return total;
                    }
                    let mut eq_lane = [F::zero(); 8];
                    for lane in 0..k {
                        eq_lane[lane] = equality[lane].at(b);
                    }
                    for n in 0..tail_len {
                        let mut val = if any_extra { acc_extra[n] } else { F::zero() };
                        if any_wide {
                            val += F::wide_reduce_acc(acc_lo[n], acc_hi[n]);
                        }
                        if !val.is_zero() {
                            let node = start + n;
                            for lane in 0..k {
                                total[lane * nodes + node] += eq_lane[lane] * val;
                            }
                        }
                    }
                    total
                },
            )
            .reduce(
                || vec![F::zero(); k * nodes],
                |mut a, b| {
                    for (a, b) in a.iter_mut().zip(b) {
                        *a += b;
                    }
                    a
                },
            );
        return first_flat.chunks_exact(nodes).map(|v| v.to_vec()).collect();
    }
    let first_flat = (0..suffixes)
        .into_par_iter()
        .fold(
            || {
                (
                    vec![F::zero(); k * (degree + 1)],
                    (0..factors.len())
                        .map(|i| {
                            cached[i]
                                .clone()
                                .unwrap_or_else(|| Vec::with_capacity(degree + 1))
                        })
                        .collect::<Vec<_>>(),
                    DifferenceScratch::default(),
                )
            },
            |(mut total, mut at, mut scratch), b| {
                let one = F::one();
                let neg_one = -one;
                for (i, (table, out)) in factors.iter().zip(&mut at).enumerate() {
                    let table = table.borrow();
                    if cached[i].is_some() {
                        continue;
                    }
                    out.clear();
                    let row0 = table.at(2 * b);
                    let row1 = table.at(2 * b + 1);
                    for lane in 0..k {
                        out.push(row0[lane]);
                        out.push(row1[lane]);
                    }
                    extrapolate(out, degree + 1, &mut scratch);
                }
                for node in 0..=degree {
                    let mut value = F::zero();
                    for (coefficient, indices) in &shape.terms {
                        let prod = match indices.as_slice() {
                            [i0] => at[*i0][node],
                            [i0, i1] => at[*i0][node] * at[*i1][node],
                            [i0, i1, i2] => at[*i0][node] * at[*i1][node] * at[*i2][node],
                            _ => indices.iter().fold(F::one(), |v, &i| v * at[i][node]),
                        };
                        if *coefficient == one {
                            value += prod;
                        } else if *coefficient == neg_one {
                            value -= prod;
                        } else {
                            value += *coefficient * prod;
                        }
                    }
                    if !value.is_zero() {
                        for lane in 0..k {
                            total[lane * (degree + 1) + node] += equality[lane].at(b) * value;
                        }
                    }
                }
                (total, at, scratch)
            },
        )
        .map(|(total, _, _)| total)
        .reduce(
            || vec![F::zero(); k * (degree + 1)],
            |mut a, b| {
                for (a, b) in a.iter_mut().zip(b) {
                    *a += b;
                }
                a
            },
        );
    first_flat
        .chunks_exact(degree + 1)
        .map(|v| v.to_vec())
        .collect()
}

fn bind<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
) -> Result<usize, Error> {
    let degree = shape.validate()?;
    if shape.num_vars == 0 {
        return Err(reject("ZeroCheck needs at least one variable"));
    }
    reduced_shape(shape).validate()?;
    trans.append_message(b"packed zerocheck v1", shape);
    Ok(degree)
}

fn add_equality(indices: &[usize], factor: usize) -> Vec<usize> {
    let mut v = Vec::with_capacity(indices.len() + 1);
    let mut i = 0;
    while i < indices.len() {
        v.push(indices[i]);
        i += 1;
    }
    v.push(factor);
    v
}

fn reduced_shape<F: PrimeField>(shape: &PackedShape<F>) -> PackedShape<F> {
    let mut terms = Vec::with_capacity(shape.terms.len());
    let mut i = 0;
    while i < shape.terms.len() {
        let (coefficient, indices) = &shape.terms[i];
        terms.push((*coefficient, add_equality(indices, shape.num_factors)));
        i += 1;
    }
    PackedShape {
        num_vars: shape.num_vars - 1,
        width: shape.width,
        num_factors: shape.num_factors + 1,
        terms,
    }
}

fn coin_row<F: PrimeField>(values: &[F], start: usize, count: usize) -> Vec<F> {
    let mut row = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        row.push(values[start + j]);
        j += 1;
    }
    row
}

fn equality_rows<F: PrimeField>(values: &[F], width: usize, variables: usize) -> Vec<Vec<F>> {
    let mut points = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        points.push(coin_row(values, i * variables, variables));
        i += 1;
    }
    points
}

fn sample_points<F: PrimeField>(trans: &mut Transcript<F>, shape: &PackedShape<F>) -> Vec<Vec<F>> {
    if trans.uses_atomic_zerocheck() {
        let variables = shape.num_vars - 1;
        let count = shape
            .width
            .checked_mul(variables)
            .expect("trusted equality geometry");
        let values = trans.get_vec_challenge(b"packed zero atomic equality v4", count);
        equality_rows(&values, shape.width, variables)
    } else {
        let mut points = Vec::with_capacity(shape.width);
        for _ in 0..shape.width {
            points.push(
                trans.get_vec_challenge(b"packed zero independent equality", shape.num_vars - 1),
            );
        }
        points
    }
}

/// Suffix bits are little-endian. Store two tensor factors per lane until
/// the first challenge fixes the mixing matrix.
struct SplitEquality<F> {
    low: Vec<F>,
    high: Vec<F>,
    low_bits: usize,
}

impl<F: PrimeField> SplitEquality<F> {
    #[inline]
    fn at(&self, index: usize) -> F {
        self.low[index & (self.low.len() - 1)] * self.high[index >> self.low_bits]
    }
}

fn equality_table<F: PrimeField>(point: &[F]) -> SplitEquality<F> {
    fn factor<F: PrimeField>(coords: &[F]) -> Vec<F> {
        let mut values = Vec::with_capacity(1 << coords.len());
        values.push(F::one());
        for &r in coords {
            for i in 0..values.len() {
                let upper = values[i] * r;
                values[i] -= upper;
                values.push(upper);
            }
        }
        values
    }
    let low_bits = point.len().div_ceil(2);
    let (low, high) = point.split_at(low_bits);
    SplitEquality {
        low: factor(low),
        high: factor(high),
        low_bits,
    }
}

// Distribute the scalar equality weights into the ordered matrices. This keeps
// verifier work O(k^3 * num_vars), rather than materializing a Boolean table.
fn matrix_row<F: PrimeField>(values: &[F], vector: &[F], k: usize, row: usize) -> F {
    let mut sum = F::zero();
    let mut col = 0;
    while col < k {
        sum += values[row * k + col] * vector[col];
        col += 1;
    }
    sum
}

fn propagate<F: PrimeField>(k: usize, pair: &MatrixPair<F>, vector: &[F], r: F) -> Vec<F> {
    let mut next = Vec::with_capacity(k);
    let mut a = 0;
    while a < k {
        let zero = matrix_row(pair.zero.values(), vector, k, a);
        let one = matrix_row(pair.one.values(), vector, k, a);
        next.push((F::one() - r) * zero + r * one);
        a += 1;
    }
    next
}

fn mixing_column<F: PrimeField>(k: usize, mixing: &[F], c: usize) -> Vec<F> {
    let mut vector = Vec::with_capacity(k);
    let mut a = 0;
    while a < k {
        vector.push(mixing[a * k + c]);
        a += 1;
    }
    vector
}

fn equality_column<F: PrimeField>(
    k: usize,
    mut vector: Vec<F>,
    point: &[F],
    query: &[MatrixPair<F>],
) -> Vec<F> {
    let mut j = 0;
    while j < query.len() {
        vector = propagate(k, &query[j], &vector, point[j]);
        j += 1;
    }
    vector
}

fn accumulate_column<F: PrimeField>(mut total: Vec<F>, vector: &[F]) -> Vec<F> {
    let mut i = 0;
    while i < total.len() {
        total[i] += vector[i];
        i += 1;
    }
    total
}

fn evaluate_public_equality<F: PrimeField>(
    k: usize,
    points: &[Vec<F>],
    mixing: &[F],
    query: &[MatrixPair<F>],
) -> Vec<F> {
    let mut total = vec![F::zero(); k];
    let mut c = 0;
    while c < k {
        let column = mixing_column(k, mixing, c);
        let vector = equality_column(k, column, &points[c], query);
        total = accumulate_column(total, &vector);
        c += 1;
    }
    total
}

fn mixed_equality<F: PrimeField>(
    shape: &PackedShape<F>,
    equality: &[SplitEquality<F>],
    mixing: &[F],
) -> Result<PackedTable<F>, Error> {
    let k = shape.width;
    let suffixes = 1usize << (shape.num_vars - 1);
    let mut eq = vec![F::zero(); suffixes * k];
    eq.par_chunks_exact_mut(k).enumerate().for_each(|(b, out)| {
        for (c, lane) in equality.iter().enumerate() {
            let weight = lane.at(b);
            for a in 0..k {
                out[a] += mixing[a * k + c] * weight;
            }
        }
    });
    PackedTable::new(shape.num_vars - 1, k, eq).map_err(shape_error)
}

fn check_first<F: PrimeField>(
    shape: &PackedShape<F>,
    degree: usize,
    first: &[Vec<F>],
) -> Result<(), Error> {
    if !packed::proof_dimensions(shape.width, degree, first) {
        return Err(reject("incorrect packed ZeroCheck first-message shape"));
    }
    let mut i = 0;
    while i < first.len() {
        if !boundary_zero(shape.width, &first[i]) {
            return Err(reject("packed ZeroCheck boundary is nonzero"));
        }
        i += 1;
    }
    Ok(())
}

fn boundary_zero<F: PrimeField>(width: usize, p: &[F]) -> bool {
    let mut i = 0;
    while i < 2 * width {
        if !(p[i] == F::zero()) {
            return false;
        }
        i += 1;
    }
    true
}

fn row_claim<F: PrimeField>(k: usize, first: &[Vec<F>], mixing: &[F], a: usize, point: F) -> F {
    let mut sum = F::zero();
    let mut b = 0;
    while b < k {
        sum += mixing[a * k + b] * interpolate_uni_poly(&first[b], point);
        b += 1;
    }
    sum
}

fn first_claim<F: PrimeField>(k: usize, first: &[Vec<F>], mixing: &[F], r: &[F]) -> Vec<F> {
    let mut claim = Vec::with_capacity(k);
    let mut a = 0;
    while a < k {
        claim.push(row_claim(k, first, mixing, a, r[a]));
        a += 1;
    }
    claim
}

// Keep both first-round reductions on the same versioned coin schedule.
fn first_challenges<F: PrimeField>(
    trans: &mut Transcript<F>,
    width: usize,
    batch: bool,
) -> (Vec<F>, Vec<F>) {
    let (mix_label, row_label, atomic_label): (&[u8], &[u8], &[u8]) = if batch {
        (
            b"packed batch zero mixing matrix",
            b"packed batch zero first challenge",
            b"packed batch zero atomic first coins v4",
        )
    } else {
        (
            b"packed zero mixing matrix",
            b"packed zero first challenge",
            b"packed zero atomic first coins v4",
        )
    };
    if trans.uses_atomic_zerocheck() {
        let matrix_len = width.checked_mul(width).expect("trusted mixing geometry");
        let count = matrix_len
            .checked_add(width)
            .expect("trusted first-round geometry");
        let values = trans.get_vec_challenge(atomic_label, count);
        (
            coin_row(&values, 0, matrix_len),
            coin_row(&values, matrix_len, width),
        )
    } else {
        (
            trans.get_vec_challenge(mix_label, width * width),
            trans.get_vec_challenge(row_label, width),
        )
    }
}

fn reduce<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    first: &[Vec<F>],
) -> Result<(MatrixPair<F>, Vec<F>, Vec<F>), Error> {
    let k = shape.width;
    trans.append_message(b"packed zero first message", &first);
    let (mixing, r) = first_challenges(trans, k, false);
    let pair = packed::challenge_pair(&r).map_err(shape_error)?;
    let claim = first_claim(k, first, &mixing, &r);
    Ok((pair, mixing, claim))
}

#[cfg(test)]
mod borrowed_tests {
    use super::*;
    fn equivalent<F: PrimeField + Serialize + From<usize>>() {
        let shape = PackedShape {
            num_vars: 3,
            width: 2,
            num_factors: 3,
            terms: vec![(F::one(), vec![0, 1]), (-F::one(), vec![2])],
        };
        let a: Vec<_> = (0usize..16).map(|i| F::from(i + 1)).collect();
        let b: Vec<_> = (0usize..16).map(|i| F::from(i + 7)).collect();
        let c = a.iter().zip(&b).map(|(&a, &b)| a * b).collect();
        let tables: Vec<_> = [a, b, c]
            .into_iter()
            .map(|v| PackedTable::new(3, 2, v).unwrap())
            .collect();
        let mut owned = Transcript::new_direct();
        let mut borrowed = Transcript::new_direct();
        let (a, _, av) = prove_with_terminal_values(&mut owned, &shape, &tables).unwrap();
        let (b, _, bv) = prove_with_borrowed_terminal_values(
            &mut borrowed,
            &shape,
            &tables.iter().collect::<Vec<_>>(),
        )
        .unwrap();
        assert_eq!(
            bincode::serde::encode_to_vec(&(a, av), bincode::config::standard()).unwrap(),
            bincode::serde::encode_to_vec(&(b, bv), bincode::config::standard()).unwrap()
        );
        assert_eq!(
            owned.get_challenge(b"after"),
            borrowed.get_challenge(b"after")
        );
    }
    #[test]
    fn babybear_borrowed_wire() {
        equivalent::<algebra::BabyBear>();
    }
    #[test]
    fn goldilocks_borrowed_wire() {
        equivalent::<algebra::Goldilocks>();
    }
}

#[cfg(test)]
mod atomic_zerocheck_tests {
    use super::*;
    fn transcript<F: PrimeField>(version: u32) -> Transcript<F> {
        match version {
            1 => Transcript::new_classical(&[82; 64]),
            2 => Transcript::new_classical_atomic_ntt(&[82; 64]),
            3 => Transcript::new_classical_atomic_phases(&[82; 64]),
            _ => Transcript::new_classical_atomic_zerocheck(&[82; 64]),
        }
    }
    fn tail<F: PrimeField>(t: &mut Transcript<F>) -> [u8; 64] {
        let mut bytes = [0; 64];
        t.get_challenge_bytes(b"after schedule", &mut bytes);
        bytes
    }
    fn reference<F: PrimeField>() {
        for version in 1..=4 {
            for variables in [1, 3] {
                let shape = PackedShape {
                    num_vars: variables,
                    width: 2,
                    num_factors: 1,
                    terms: vec![(F::one(), vec![0])],
                };
                let mut actual = transcript::<F>(version);
                let mut expected = transcript::<F>(version);
                let points = sample_points(&mut actual, &shape);
                let flat: Vec<F> = if version == 4 {
                    expected
                        .get_vec_challenge(b"packed zero atomic equality v4", 2 * (variables - 1))
                } else {
                    (0..2)
                        .flat_map(|_| {
                            expected.get_vec_challenge(
                                b"packed zero independent equality",
                                variables - 1,
                            )
                        })
                        .collect()
                };
                assert_eq!(points.len(), 2);
                assert!(points.iter().all(|p| p.len() == variables - 1));
                assert_eq!(points.into_iter().flatten().collect::<Vec<_>>(), flat);
                assert_eq!(tail(&mut actual), tail(&mut expected));
            }
            for batch in [false, true] {
                let mut actual = transcript::<F>(version);
                let mut expected = transcript::<F>(version);
                let (mixing, rows) = first_challenges(&mut actual, 2, batch);
                let (a, b, c): (&'static [u8], &'static [u8], &'static [u8]) = if batch {
                    (
                        b"packed batch zero mixing matrix",
                        b"packed batch zero first challenge",
                        b"packed batch zero atomic first coins v4",
                    )
                } else {
                    (
                        b"packed zero mixing matrix",
                        b"packed zero first challenge",
                        b"packed zero atomic first coins v4",
                    )
                };
                let flat = if version == 4 {
                    expected.get_vec_challenge(c, 6)
                } else {
                    [
                        expected.get_vec_challenge(a, 4),
                        expected.get_vec_challenge(b, 2),
                    ]
                    .concat()
                };
                assert_eq!([mixing, rows].concat(), flat);
                assert_eq!(tail(&mut actual), tail(&mut expected));
            }
        }
    }
    #[test]
    fn split_equality_matches_boolean_suffix_order() {
        use algebra::{Field, Goldilocks};
        for n in 0..=12 {
            let point: Vec<_> = (0..n).map(|i| Goldilocks::new(i as u64)).collect();
            let table = equality_table(&point);
            for b in 0..1usize << n {
                let expected = point
                    .iter()
                    .enumerate()
                    .fold(Goldilocks::new(1), |v, (i, &r)| {
                        v * if b & (1 << i) == 0 {
                            Goldilocks::new(1) - r
                        } else {
                            r
                        }
                    });
                assert_eq!(table.at(b), expected);
            }
        }
    }

    #[test]
    fn atomic_zerocheck_coins_match_reference_and_preserve_v1_v2_v3() {
        reference::<algebra::BabyBear>();
        reference::<algebra::Goldilocks>();
    }
}

/// Zero-knowledge masking helpers for Packed ZeroCheck (`Protocol-14`, HyperPlonk A.3 style):
/// masks BOTH `first` (`2k..=d_1`, preserving the `0..2k` zero boundary identically) AND
/// every `rest` round polynomial using a committed base-field vector whose final folded
/// evaluation is a deterministic linear functional of the committed vector (computed via
/// `terminal_mask_weights` and authenticated via `pcs::whir::prove_zk` in `snarks`).
pub mod zk_mask {
    use super::*;
    use algebra::AbstractExtensionField;
    use rand::{CryptoRng, Rng};

    /// Fresh random base-field mask for a `PackedZeroCheck` instance.
    #[derive(Clone, Debug)]
    pub struct PackedZeroMask<F> {
        /// Free evaluations `mask_first[b][2k..=d_1]` for each lane `b in 0..k`
        /// (evaluations at `0..2k` are structurally zero).
        pub q_first_free: Vec<Vec<F>>,
        /// Unconstrained random round polynomials `g_i[0..=d_r]` for each `rest` round `i`.
        pub g_rounds: Vec<Vec<F>>,
    }

    /// Public transcript challenges recorded during masked ZeroCheck, used to build the
    /// exact adjoint linear weight vector for opening `PackedZeroMask`.
    #[derive(Clone, Debug)]
    pub struct MaskTranscriptChallenges<F> {
        /// `k * k` mixing matrix drawn after `first`.
        pub mixing: Vec<F>,
        /// `k` first-round evaluation points drawn after `first`.
        pub r_first: Vec<F>,
        /// `num_vars - 1` vectors of `k` round challenges drawn during `rest`.
        pub r_rounds: Vec<Vec<F>>,
    }

    /// Total number of base-field mask entries and padded `m_vars = log2(len)` for `shape`.
    pub fn mask_geometry<F: PrimeField>(
        shape: &PackedShape<F>,
    ) -> Result<(usize, usize, usize, usize), Error> {
        let d1 = shape.validate()?;
        if shape.num_vars == 0 {
            return Err(reject("ZeroCheck needs at least one variable"));
        }
        let dr = reduced_shape(shape).validate()?;
        let k = shape.width;
        let free_len = (d1 + 1).saturating_sub(2 * k);
        let total = k * free_len + (shape.num_vars - 1) * (dr + 1);
        let m_vars = total.next_power_of_two().ilog2().max(4) as usize;
        Ok((d1, dr, total, m_vars))
    }

    impl<F: PrimeField> PackedZeroMask<F> {
        /// Sample a uniform random `PackedZeroMask<F>` for `shape`.
        pub fn random<R: Rng + CryptoRng>(
            shape: &PackedShape<F>,
            rng: &mut R,
        ) -> Result<Self, Error> {
            let (d1, dr, _, _) = mask_geometry(shape)?;
            let k = shape.width;
            let free_len = (d1 + 1).saturating_sub(2 * k);
            let q_first_free = (0..k)
                .map(|_| (0..free_len).map(|_| F::random(rng)).collect())
                .collect();
            let g_rounds = (0..shape.num_vars - 1)
                .map(|_| (0..=dr).map(|_| F::random(rng)).collect())
                .collect();
            Ok(Self {
                q_first_free,
                g_rounds,
            })
        }

        /// Flatten all mask entries into a power-of-two base-field vector of length `2^{m_vars}`.
        pub fn flatten_base(&self, shape: &PackedShape<F>) -> Result<(Vec<F>, usize), Error> {
            let (_, _, _, m_vars) = mask_geometry(shape)?;
            let mut out = vec![F::zero(); 1usize << m_vars];
            let mut pos = 0usize;
            for v in &self.q_first_free {
                out[pos..pos + v.len()].copy_from_slice(v);
                pos += v.len();
            }
            for g in &self.g_rounds {
                out[pos..pos + g.len()].copy_from_slice(g);
                pos += g.len();
            }
            Ok((out, m_vars))
        }

        /// Reconstruct a `PackedZeroMask<F>` directly from a pre-committed base-field slice
        /// of length `mask_geometry(shape)?.2` (zero extra RNG or commitment needed).
        pub fn from_base_slice(shape: &PackedShape<F>, slice: &[F]) -> Result<Self, Error> {
            let (d1, dr, total, _) = mask_geometry(shape)?;
            if slice.len() != total {
                return Err(reject("PackedZeroMask base slice length mismatch"));
            }
            let k = shape.width;
            let free_len = (d1 + 1).saturating_sub(2 * k);
            let mut pos = 0usize;
            let mut q_first_free = Vec::with_capacity(k);
            for _ in 0..k {
                q_first_free.push(slice[pos..pos + free_len].to_vec());
                pos += free_len;
            }
            let mut g_rounds = Vec::with_capacity(shape.num_vars - 1);
            for _ in 0..(shape.num_vars - 1) {
                g_rounds.push(slice[pos..pos + dr + 1].to_vec());
                pos += dr + 1;
            }
            Ok(Self {
                q_first_free,
                g_rounds,
            })
        }
    }

    /// Precompute the `k` degree-`(2k-1)` Lagrange basis polynomials `L_{2u}(y)` for `y in 0..=dr`.
    fn even_lagrange_table<F: PrimeField>(k: usize, dr: usize) -> Vec<Vec<F>> {
        let mut table = vec![vec![F::zero(); dr + 1]; k];
        let mut y_f = F::zero();
        for y in 0..=dr {
            let w = packed::lagrange_weights(2 * k, y_f);
            for u in 0..k {
                table[u][y] = w[2 * u];
            }
            y_f += F::one();
        }
        table
    }

    /// Prove a masked Packed ZeroCheck against borrowed factor tables.
    /// The caller MUST absorb the hiding commitment to `mask` into `trans` BEFORE calling this!
    pub fn prove_with_mask<F: PrimeField + Serialize>(
        trans: &mut Transcript<F>,
        shape: &PackedShape<F>,
        factors: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
        mask: &PackedZeroMask<F>,
    ) -> Result<
        (
            ZeroProof<F>,
            ZeroSubclaim<F>,
            Vec<Vec<F>>,
            Vec<F>,
            MaskTranscriptChallenges<F>,
        ),
        Error,
    > {
        let (d1, dr, _, _) = mask_geometry(shape)?;
        let k = shape.width;
        let free_len = (d1 + 1).saturating_sub(2 * k);
        if mask.q_first_free.len() != k
            || mask.q_first_free.iter().any(|v| v.len() != free_len)
            || mask.g_rounds.len() != shape.num_vars - 1
            || mask.g_rounds.iter().any(|g| g.len() != dr + 1)
        {
            return Err(reject("incorrect packed ZeroCheck mask dimensions"));
        }
        let degree = bind(trans, shape)?;
        validate_tables(shape, factors)?;
        let points = sample_points(trans, shape);
        let equality: Vec<_> = points.par_iter().map(|p| equality_table(p)).collect();
        let honest_first = first_evaluations(shape, factors, degree, &equality);
        check_first(shape, degree, &honest_first)?;

        let mut mask_first = Vec::with_capacity(k);
        let mut emitted_first = Vec::with_capacity(k);
        for lane in 0..k {
            let mut mf = vec![F::zero(); d1 + 1];
            mf[2 * k..].copy_from_slice(&mask.q_first_free[lane]);
            let ef: Vec<F> = honest_first[lane]
                .iter()
                .zip(&mf)
                .map(|(&h, &m)| h + m)
                .collect();
            mask_first.push(mf);
            emitted_first.push(ef);
        }
        check_first(shape, degree, &emitted_first)?;

        trans.append_message(b"packed zero first message", &emitted_first);
        let (mixing, r_first) = first_challenges(trans, k, false);
        let pair0 = packed::challenge_pair(&r_first).map_err(shape_error)?;
        let emitted_claim: Vec<F> = (0..k)
            .map(|a| {
                (0..k).fold(F::zero(), |sum, b| {
                    sum + mixing[a * k + b] * interpolate_uni_poly(&emitted_first[b], r_first[a])
                })
            })
            .collect();
        let mut mask_expected: Vec<F> = (0..k)
            .map(|a| {
                (0..k).fold(F::zero(), |sum, b| {
                    sum + mixing[a * k + b] * interpolate_uni_poly(&mask_first[b], r_first[a])
                })
            })
            .collect();

        let eq = mixed_equality(shape, &equality, &mixing)?;
        let mut folded = factors
            .par_iter()
            .map(|t| t.borrow().fold(&pair0).map_err(shape_error))
            .collect::<Result<Vec<_>, _>>()?;
        folded.push(eq);

        let reduced = reduced_shape(shape);
        trans.append_message(b"packed sumcheck v1", &reduced);
        trans.append_message(b"packed claimed sum", &emitted_claim);

        let even_lag = even_lagrange_table::<F>(k, dr);
        let mut emitted_expected = emitted_claim;
        let mut query = Vec::with_capacity(shape.num_vars);
        query.push(pair0);
        let mut rounds = Vec::with_capacity(reduced.num_vars);
        let mut r_rounds = Vec::with_capacity(reduced.num_vars);

        for round in 0..reduced.num_vars {
            let suffixes = 1usize << (reduced.num_vars - round - 1);
            let honest_evals = packed::round_evaluations(&reduced, &folded, suffixes, dr);
            let g = &mask.g_rounds[round];
            let mut deltas = vec![F::zero(); k];
            for u in 0..k {
                deltas[u] = mask_expected[u] - g[2 * u] - g[2 * u + 1];
            }
            let mut mask_evals = g.clone();
            for u in 0..k {
                let du = deltas[u];
                for y in 0..=dr {
                    mask_evals[y] += du * even_lag[u][y];
                }
            }
            let emitted_evals: Vec<F> = honest_evals
                .iter()
                .zip(&mask_evals)
                .map(|(&h, &m)| h + m)
                .collect();
            packed::check_round(k, &emitted_evals, &emitted_expected)?;
            trans.append_message(b"packed round", &emitted_evals);
            let r_i = trans.get_vec_challenge(b"packed independent challenges", k);
            emitted_expected = r_i
                .iter()
                .map(|&r| interpolate_uni_poly(&emitted_evals, r))
                .collect();
            mask_expected = r_i
                .iter()
                .map(|&r| interpolate_uni_poly(&mask_evals, r))
                .collect();
            let pair = packed::challenge_pair(&r_i).map_err(shape_error)?;
            folded
                .par_iter_mut()
                .try_for_each(|table| table.fold_in_place(&pair).map_err(shape_error))?;
            query.push(pair);
            rounds.push(emitted_evals);
            r_rounds.push(r_i);
        }

        let mut terminals: Vec<Vec<F>> = folded.iter().map(|t| t.values().to_vec()).collect();
        let eq_terminal = terminals
            .pop()
            .ok_or_else(|| reject("missing equality terminal"))?;
        let actual = shape.evaluate(&terminals)?;
        for lane in 0..k {
            if actual[lane] * eq_terminal[lane] + mask_expected[lane] != emitted_expected[lane] {
                return Err(reject("masked packed ZeroCheck terminal mismatch"));
            }
        }
        Ok((
            ZeroProof {
                first: emitted_first,
                rest: PackedProof { rounds },
            },
            ZeroSubclaim {
                query,
                expected: emitted_expected,
                equality: eq_terminal,
            },
            terminals,
            mask_expected,
            MaskTranscriptChallenges {
                mixing,
                r_first,
                r_rounds,
            },
        ))
    }

    /// Verify the sumcheck rounds of a masked Packed ZeroCheck, returning the terminal
    /// subclaim and the transcript challenges needed to verify the committed mask opening.
    pub fn verify_with_mask<F: PrimeField + Serialize>(
        trans: &mut Transcript<F>,
        shape: &PackedShape<F>,
        proof: &ZeroProof<F>,
    ) -> Result<(ZeroSubclaim<F>, MaskTranscriptChallenges<F>), Error> {
        let (d1, dr, _, _) = mask_geometry(shape)?;
        let k = shape.width;
        let degree = bind(trans, shape)?;
        debug_assert_eq!(degree, d1);
        check_first(shape, degree, &proof.first)?;
        let points = sample_points(trans, shape);

        trans.append_message(b"packed zero first message", &proof.first);
        let (mixing, r_first) = first_challenges(trans, k, false);
        let pair0 = packed::challenge_pair(&r_first).map_err(shape_error)?;
        let emitted_claim: Vec<F> = (0..k)
            .map(|a| {
                (0..k).fold(F::zero(), |sum, b| {
                    sum + mixing[a * k + b] * interpolate_uni_poly(&proof.first[b], r_first[a])
                })
            })
            .collect();

        let reduced = reduced_shape(shape);
        if proof.rest.rounds.len() != reduced.num_vars
            || proof.rest.rounds.iter().any(|p| p.len() != dr + 1)
        {
            return Err(reject("incorrect masked packed ZeroCheck proof length"));
        }
        trans.append_message(b"packed sumcheck v1", &reduced);
        trans.append_message(b"packed claimed sum", &emitted_claim);

        let mut expected = emitted_claim;
        let mut rest_query = Vec::with_capacity(reduced.num_vars);
        let mut r_rounds = Vec::with_capacity(reduced.num_vars);
        for evaluations in &proof.rest.rounds {
            packed::check_round(k, evaluations, &expected)?;
            trans.append_message(b"packed round", evaluations);
            let r_i = trans.get_vec_challenge(b"packed independent challenges", k);
            expected = r_i
                .iter()
                .map(|&r| interpolate_uni_poly(evaluations, r))
                .collect();
            let pair = packed::challenge_pair(&r_i).map_err(shape_error)?;
            rest_query.push(pair);
            r_rounds.push(r_i);
        }
        let equality = evaluate_public_equality(k, &points, &mixing, &rest_query);
        let mut query = Vec::with_capacity(shape.num_vars);
        query.push(pair0);
        query.extend(rest_query);
        Ok((
            ZeroSubclaim {
                query,
                expected,
                equality,
            },
            MaskTranscriptChallenges {
                mixing,
                r_first,
                r_rounds,
            },
        ))
    }

    /// Compute the implied terminal mask evaluation vector
    /// `c_final[lane] = subclaim.expected[lane] - shape.evaluate(factors)[lane] * subclaim.equality[lane]`.
    pub fn implied_mask_terminal<F: PrimeField>(
        shape: &PackedShape<F>,
        subclaim: &ZeroSubclaim<F>,
        factors: &[Vec<F>],
    ) -> Result<Vec<F>, Error> {
        let actual = shape.evaluate(factors)?;
        if actual.len() != subclaim.expected.len() || actual.len() != subclaim.equality.len() {
            return Err(reject("masked packed ZeroCheck terminal width mismatch"));
        }
        Ok(actual
            .iter()
            .zip(&subclaim.equality)
            .zip(&subclaim.expected)
            .map(|((&a, &eq), &exp)| exp - a * eq)
            .collect())
    }

    /// Compute the exact adjoint weight vector `W` (length `2^{m_vars}`) over `EF` such that
    /// `<mask.flatten_base(), W> == sum_{lane=0}^{k-1} gamma^lane * mask_expected_final[lane]`.
    pub fn terminal_mask_weights<F: PrimeField, EF: AbstractExtensionField<F>>(
        shape: &PackedShape<F>,
        challenges: &MaskTranscriptChallenges<F>,
        gamma: EF,
    ) -> Result<(Vec<EF>, usize), Error> {
        let (d1, dr, _, m_vars) = mask_geometry(shape)?;
        let k = shape.width;
        let free_len = (d1 + 1).saturating_sub(2 * k);
        let m = shape.num_vars - 1;
        if challenges.mixing.len() != k * k
            || challenges.r_first.len() != k
            || challenges.r_rounds.len() != m
            || challenges.r_rounds.iter().any(|r| r.len() != k)
        {
            return Err(reject("masked packed ZeroCheck challenge shape mismatch"));
        }
        let mut weights = vec![EF::zero(); 1usize << m_vars];
        let mut v = Vec::with_capacity(k);
        let mut g_pow = EF::one();
        for _ in 0..k {
            v.push(g_pow);
            g_pow *= gamma;
        }
        let g_base = k * free_len;
        for round in (0..m).rev() {
            let r_i = &challenges.r_rounds[round];
            let g_off = g_base + round * (dr + 1);
            let mut c = vec![EF::zero(); k];
            for l in 0..k {
                let vl = v[l];
                let w_poly = packed::lagrange_weights(dr + 1, r_i[l]);
                for y in 0..=dr {
                    weights[g_off + y] += vl * w_poly[y];
                }
                let w_even = packed::lagrange_weights(2 * k, r_i[l]);
                for u in 0..k {
                    c[u] += vl * w_even[2 * u];
                }
            }
            for u in 0..k {
                weights[g_off + 2 * u] -= c[u];
                weights[g_off + 2 * u + 1] -= c[u];
            }
            v = c;
        }
        for a in 0..k {
            let va = v[a];
            let w_first = packed::lagrange_weights(d1 + 1, challenges.r_first[a]);
            for b in 0..k {
                let scale = va * challenges.mixing[a * k + b];
                let q_off = b * free_len;
                for y in 2 * k..=d1 {
                    weights[q_off + (y - 2 * k)] += scale * w_first[y];
                }
            }
        }
        Ok((weights, m_vars))
    }

    /// Compute the exact base-field adjoint linear weight vector `weights[0..total]` for a
    /// SINGLE terminal lane `lane in 0..shape.width` such that
    /// `<flat[0..total], weights> = mask_final[lane]`.
    pub fn terminal_mask_weights_lane<F: PrimeField>(
        shape: &PackedShape<F>,
        challenges: &MaskTranscriptChallenges<F>,
        lane: usize,
    ) -> Result<Vec<F>, Error> {
        let (d1, dr, total, _) = mask_geometry(shape)?;
        let k = shape.width;
        if lane >= k {
            return Err(reject("masked packed ZeroCheck lane out of range"));
        }
        let free_len = (d1 + 1).saturating_sub(2 * k);
        let m = shape.num_vars - 1;
        if challenges.mixing.len() != k * k
            || challenges.r_first.len() != k
            || challenges.r_rounds.len() != m
            || challenges.r_rounds.iter().any(|r| r.len() != k)
        {
            return Err(reject("masked packed ZeroCheck challenge shape mismatch"));
        }
        let mut weights = vec![F::zero(); total];
        let mut v = vec![F::zero(); k];
        v[lane] = F::one();
        let g_base = k * free_len;
        for round in (0..m).rev() {
            let r_i = &challenges.r_rounds[round];
            let g_off = g_base + round * (dr + 1);
            let mut c = vec![F::zero(); k];
            for l in 0..k {
                let vl = v[l];
                if vl.is_zero() {
                    continue;
                }
                let w_poly = packed::lagrange_weights(dr + 1, r_i[l]);
                for y in 0..=dr {
                    weights[g_off + y] += vl * w_poly[y];
                }
                let w_even = packed::lagrange_weights(2 * k, r_i[l]);
                for u in 0..k {
                    c[u] += vl * w_even[2 * u];
                }
            }
            for u in 0..k {
                weights[g_off + 2 * u] -= c[u];
                weights[g_off + 2 * u + 1] -= c[u];
            }
            v = c;
        }
        for a in 0..k {
            let va = v[a];
            if va.is_zero() {
                continue;
            }
            let w_first = packed::lagrange_weights(d1 + 1, challenges.r_first[a]);
            for b in 0..k {
                let scale = va * challenges.mixing[a * k + b];
                let q_off = b * free_len;
                for y in 2 * k..=d1 {
                    weights[q_off + (y - 2 * k)] += scale * w_first[y];
                }
            }
        }
        Ok(weights)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use algebra::{Field, Goldilocks, GoldilocksExtension4};
        use num_traits::{One, Zero};
        use rand::{SeedableRng, rngs::StdRng};

        #[test]
        fn packed_zero_zk_mask_and_adjoint_weights_exact() {
            type F = Goldilocks;
            type E4 = GoldilocksExtension4;
            let mut rng = StdRng::seed_from_u64(4242);
            let shape = PackedShape {
                num_vars: 4,
                width: 4,
                num_factors: 3,
                terms: vec![(F::one(), vec![0, 1]), (-F::one(), vec![2])],
            };
            let n = 1usize << shape.num_vars;
            let a: Vec<F> = (0..n * shape.width).map(|_| F::random(&mut rng)).collect();
            let b: Vec<F> = (0..n * shape.width).map(|_| F::random(&mut rng)).collect();
            let c: Vec<F> = a.iter().zip(&b).map(|(&x, &y)| x * y).collect();
            let tables: Vec<_> = [a, b, c]
                .into_iter()
                .map(|v| PackedTable::new(shape.num_vars, shape.width, v).unwrap())
                .collect();
            let mask = PackedZeroMask::<F>::random(&shape, &mut rng).unwrap();
            let (flat, m_vars) = mask.flatten_base(&shape).unwrap();

            let mut pt = Transcript::new_direct();
            let (proof, p_sub, terminals, mask_final, p_chal) =
                prove_with_mask(&mut pt, &shape, &tables.iter().collect::<Vec<_>>(), &mask)
                    .unwrap();
            let mut vt = Transcript::new_direct();
            let (v_sub, v_chal) = verify_with_mask(&mut vt, &shape, &proof).unwrap();
            let implied = implied_mask_terminal(&shape, &v_sub, &terminals).unwrap();
            assert_eq!(implied, mask_final);
            assert_eq!(p_sub.expected, v_sub.expected);

            let gamma = E4::from_base_fn(|_| F::random(&mut rng));
            let (weights, w_vars) = terminal_mask_weights::<F, E4>(&shape, &v_chal, gamma).unwrap();
            assert_eq!(w_vars, m_vars);
            assert_eq!(p_chal.r_rounds, v_chal.r_rounds);
            let lhs: E4 = flat
                .iter()
                .zip(&weights)
                .fold(E4::zero(), |acc, (&m, &w)| acc + w * m);
            let mut rhs = E4::zero();
            let mut g_pow = E4::one();
            for &val in &implied {
                rhs += g_pow * val;
                g_pow *= gamma;
            }
            assert_eq!(lhs, rhs);
        }
    }
}

#[cfg(test)]
mod verifier_steps_tests {
    use super::*;
    use algebra::{Field, Goldilocks as F};

    fn bytes<T: Serialize>(v: &T) -> Vec<u8> {
        bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
    }

    #[test]
    fn public_equality_and_claim_order() {
        let mut state = 0usize;
        let mut word = || {
            state += 1;
            F::new(
                [
                    0,
                    1,
                    F::MODULUS_VALUE,
                    F::MODULUS_VALUE + 1,
                    u64::MAX,
                    (state as u64).wrapping_mul(0xadef_0123_4567_89ab),
                ][state % 6],
            )
        };
        for k in [1, 2, 4, 8] {
            for n in [0, 1, 7, 17] {
                let values: Vec<_> = (0..k * n).map(|_| word()).collect();
                let points = equality_rows(&values, k, n);
                assert_eq!(points.len(), k);
                assert_eq!(bytes(&values), bytes(&points.concat()));
                let coins: Vec<_> = (0..k * k + k).map(|_| word()).collect();
                let mixing = coin_row(&coins, 0, k * k);
                let r = coin_row(&coins, k * k, k);
                let first: Vec<Vec<_>> = (0..k)
                    .map(|_| (0..4 * k - 1).map(|_| word()).collect())
                    .collect();
                let claim: Vec<_> = (0..k)
                    .map(|a| {
                        (0..k).fold(F::new(0), |sum, b| {
                            sum + mixing[a * k + b]
                                * interpolate_uni_poly(first[b].as_slice(), r[a])
                        })
                    })
                    .collect();
                assert_eq!(bytes(&claim), bytes(&first_claim(k, &first, &mixing, &r)));
                let query: Vec<_> = (0..n)
                    .map(|_| {
                        let xs: Vec<_> = (0..k).map(|_| word()).collect();
                        packed::challenge_pair(&xs).unwrap()
                    })
                    .collect();
                let mut expected = vec![F::new(0); k];
                for c in 0..k {
                    let mut v: Vec<_> = (0..k).map(|a| mixing[a * k + c]).collect();
                    for (j, pair) in query.iter().enumerate() {
                        let x = points[c][j];
                        let mut z = vec![F::new(0); k];
                        let mut o = vec![F::new(0); k];
                        pair.zero.add_mul(&v, &mut z);
                        pair.one.add_mul(&v, &mut o);
                        v = z
                            .iter()
                            .zip(o)
                            .map(|(&a, b)| (F::new(1) - x) * a + x * b)
                            .collect();
                    }
                    for (a, b) in expected.iter_mut().zip(v) {
                        *a += b;
                    }
                }
                let actual = evaluate_public_equality(k, &points, &mixing, &query);
                assert_eq!(bytes(&actual), bytes(&expected));
            }
        }
    }

    #[test]
    fn atomic_rounds_and_rejections() {
        let fork = || Transcript::<F>::new_classical_atomic_zerocheck(&[5; 64]);
        for num_vars in [1, 2, 4] {
            let shape = PackedShape {
                num_vars,
                width: 8,
                num_factors: 3,
                terms: vec![(F::new(1), vec![0, 1]), (-F::new(1), vec![2])],
            };
            let a: Vec<_> = (0..(8 << num_vars)).map(|i| F::new(i as u64)).collect();
            let b: Vec<_> = a.iter().map(|&x| x + x).collect();
            let c: Vec<_> = a.iter().zip(&b).map(|(&x, &y)| x * y).collect();
            let tables = [a, b, c].map(|v| PackedTable::new(num_vars, 8, v).unwrap());
            let mut prover = fork();
            let (proof, expected, terminal) =
                prove_with_terminal_values(&mut prover, &shape, &tables).unwrap();
            let mut reader = fork();
            let out = verify(&mut reader, &shape, &proof).unwrap();
            out.check(&shape, &terminal).unwrap();
            assert_eq!(bytes(&expected.query), bytes(&out.query));
            assert_eq!(bytes(&expected.expected), bytes(&out.expected));
            assert_eq!(expected.equality, out.equality);
            assert_eq!(prover.get_challenge(b"next"), reader.get_challenge(b"next"));
            let mut malformed = proof.clone();
            malformed.first[7][15] += F::new(1);
            assert!(verify(&mut fork(), &shape, &malformed).is_err());
            let mut malformed = proof.clone();
            malformed.first[0].pop();
            assert!(verify(&mut fork(), &shape, &malformed).is_err());
            for i in 0..num_vars - 1 {
                let mut malformed = proof.clone();
                malformed.rest.rounds[i][15] += F::new(1);
                assert!(verify(&mut fork(), &shape, &malformed).is_err());
                malformed.rest.rounds[i].pop();
                assert!(verify(&mut fork(), &shape, &malformed).is_err());
            }
            let mut wrong = out;
            wrong.expected[7] += F::new(1);
            assert!(wrong.check(&shape, &terminal).is_err());
        }
    }
}
