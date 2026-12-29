//! Packed sumcheck (2025/719, §3.2), using base-field matrix challenges.
//!
//! Verification returns an opening obligation, not acceptance of the witness.
//! Callers must authenticate every factor at the returned matrix-weighted query.

use crate::error::Error;
use crate::verifier::interpolate_uni_poly;
use algebra::{
    Field, PrimeField,
    matrix_weighted::{Matrix, MatrixPair, PackedTable, ShapeError},
};
use helper::{FiatShamirTranscript, Transcript};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

/// Public structure of a sum of products, shared across all packed lanes.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PackedShape<F> {
    /// Number of Boolean variables.
    pub num_vars: usize,
    /// Number of packed coordinates.
    pub width: usize,
    /// Number of committed factor tables.
    pub num_factors: usize,
    /// Scalar coefficient and factor indices for each product.
    pub terms: Vec<(F, Vec<usize>)>,
}

/// Sum of consecutive factor pairs minus the final output factor.
/// For each i the input slots are 2*i and 2*i+1. The output occupies 2*count.
pub fn paired_products<F: PrimeField>(
    num_vars: usize,
    width: usize,
    count: usize,
) -> PackedShape<F> {
    let mut terms = Vec::with_capacity(count + 1);
    let mut i = 0;
    while i < count {
        let mut indices = Vec::with_capacity(2);
        indices.push(2 * i);
        indices.push(2 * i + 1);
        terms.push((F::one(), indices));
        i += 1;
    }
    let mut output = Vec::with_capacity(1);
    output.push(2 * count);
    terms.push((-F::one(), output));
    PackedShape {
        num_vars,
        width,
        num_factors: 2 * count + 1,
        terms,
    }
}

fn round_degree<F>(width: usize, terms: &[(F, Vec<usize>)]) -> Option<usize> {
    let Some(doubled) = width.checked_mul(2) else {
        return None;
    };
    let Some(per_factor) = doubled.checked_sub(1) else {
        return None;
    };
    per_factor.checked_mul(max_degree(terms))
}

impl<F: PrimeField> PackedShape<F> {
    /// Validate dimensions and the interpolation degree against the field.
    pub fn validate(&self) -> Result<usize, Error> {
        if self.width == 0
            || self.num_factors == 0
            || self.terms.is_empty()
            || self.num_vars >= usize::BITS as usize
        {
            return Err(reject("empty or oversized packed shape"));
        }
        if self.terms.iter().any(|(_, factors)| {
            factors.is_empty() || factors.iter().any(|&i| i >= self.num_factors)
        }) {
            return Err(reject("invalid packed product indices"));
        }
        let round_degree =
            round_degree(self.width, &self.terms).ok_or_else(|| reject("degree overflow"))?;
        // Avoid converting field moduli through floating point, or narrowing them.
        let characteristic = F::MODULUS_VALUE
            .to_string()
            .parse::<u128>()
            .map_err(|_| reject("unsupported field characteristic"))?;
        if round_degree as u128 + 1 >= characteristic {
            return Err(reject("field too small for packed interpolation"));
        }
        Ok(round_degree)
    }

    /// Evaluate the sum of products on authenticated factor vectors.
    pub fn evaluate(&self, factors: &[Vec<F>]) -> Result<Vec<F>, Error> {
        self.validate()?;
        if factors.len() != self.num_factors || factors.iter().any(|v| v.len() != self.width) {
            return Err(reject("incorrect terminal factor dimensions"));
        }
        Ok(evaluate_terms(self.width, &self.terms, factors))
    }
}

fn term_value<F: Field>(coefficient: F, indices: &[usize], factors: &[Vec<F>], lane: usize) -> F {
    let mut acc = coefficient;
    let mut i = 0;
    while i < indices.len() {
        acc *= factors[indices[i]][lane];
        i += 1;
    }
    acc
}

fn lane_value<F: Field>(terms: &[(F, Vec<usize>)], factors: &[Vec<F>], lane: usize) -> F {
    let mut sum = F::zero();
    let mut i = 0;
    while i < terms.len() {
        sum += term_value(terms[i].0, &terms[i].1, factors, lane);
        i += 1;
    }
    sum
}

fn evaluate_terms<F: Field>(width: usize, terms: &[(F, Vec<usize>)], factors: &[Vec<F>]) -> Vec<F> {
    let mut output = Vec::with_capacity(width);
    let mut lane = 0;
    while lane < width {
        output.push(lane_value(terms, factors, lane));
        lane += 1;
    }
    output
}

fn larger_arity(degree: usize, arity: usize) -> usize {
    if degree < arity { arity } else { degree }
}

fn max_degree<F>(terms: &[(F, Vec<usize>)]) -> usize {
    let mut degree = 0;
    let mut i = 0;
    while i < terms.len() {
        degree = larger_arity(degree, terms[i].1.len());
        i += 1;
    }
    degree
}

/// Round polynomials represented by evaluations at consecutive field elements.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PackedProof<F> {
    /// One degree-bounded univariate per Boolean variable.
    pub rounds: Vec<Vec<F>>,
}

/// Obligation that must be discharged by matrix-weighted commitment openings.
#[derive(Clone, Debug)]
pub struct PackedSubclaim<F> {
    /// Matrix-pair query in least-significant-variable-first order.
    pub query: Vec<MatrixPair<F>>,
    /// Expected sum of products of the authenticated factor vectors.
    pub expected: Vec<F>,
}

/// Build Lagrange weights for nodes `0..count`, using one inverse per node.
pub fn lagrange_weights<F: PrimeField>(count: usize, point: F) -> Vec<F> {
    let mut nodes = Vec::with_capacity(count);
    let mut node = F::zero();
    let mut i = 0;
    while i < count {
        if point == node {
            let mut result = vec![F::zero(); count];
            result[i] = F::one();
            return result;
        }
        nodes.push(node);
        node += F::one();
        i += 1;
    }
    let mut weights = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        weights.push(lagrange_coefficient(&nodes, point, i));
        i += 1;
    }
    weights
}

fn lagrange_coefficient<F: PrimeField>(nodes: &[F], point: F, i: usize) -> F {
    let mut numerator = F::one();
    let mut denominator = F::one();
    let mut j = 0;
    while j < nodes.len() {
        if i != j {
            numerator *= point - nodes[j];
            denominator *= nodes[i] - nodes[j];
        }
        j += 1;
    }
    numerator / denominator
}

/// Matrix pair induced by one independent challenge for each packed lane.
pub fn challenge_pair<F: PrimeField>(challenges: &[F]) -> Result<MatrixPair<F>, ShapeError> {
    let k = challenges.len();
    let mut zero = Vec::with_capacity(k * k);
    let mut one = Vec::with_capacity(k * k);
    let mut i = 0;
    while i < k {
        let weights = lagrange_weights(2 * k, challenges[i]);
        let mut lane = 0;
        while lane < k {
            zero.push(weights[2 * lane]);
            one.push(weights[2 * lane + 1]);
            lane += 1;
        }
        i += 1;
    }
    Ok(MatrixPair {
        zero: Matrix::new(k, zero)?,
        one: Matrix::new(k, one)?,
    })
}

/// Prove a packed sumcheck. The caller must bind the statement and commitments
/// to `trans` before calling this function.
pub fn prove<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[PackedTable<F>],
    claimed_sum: &[F],
) -> Result<(PackedProof<F>, PackedSubclaim<F>), Error> {
    prove_with_terminal_values(trans, shape, factors, claimed_sum)
        .map(|(proof, subclaim, _)| (proof, subclaim))
}

/// Prove the same protocol and retain the already-folded factor values.
/// These are prover outputs, not authenticated verifier obligations by themselves.
pub fn prove_with_terminal_values<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[PackedTable<F>],
    claimed_sum: &[F],
) -> Result<(PackedProof<F>, PackedSubclaim<F>, Vec<Vec<F>>), Error> {
    prove_with_rounds(trans, shape, factors, claimed_sum, |_, _, _| Ok(()))
}

/// Prove with an authenticated-oracle callback after each fresh matrix challenge
/// and before the next round message/challenge. Callback messages belong to the
/// transcript; the verifier must execute the identical callback schedule.
pub fn prove_with_rounds<F, T>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[PackedTable<F>],
    claimed_sum: &[F],
    after_challenge: T,
) -> Result<(PackedProof<F>, PackedSubclaim<F>, Vec<Vec<F>>), Error>
where
    F: PrimeField + Serialize,
    T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,
{
    prove_with_rounds_owned(trans, shape, factors.to_vec(), claimed_sum, after_challenge)
}

/// Prove with owned factor tables, avoiding an upfront full-table clone.
pub fn prove_with_rounds_owned<F, T>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    mut tables: Vec<PackedTable<F>>,
    claimed_sum: &[F],
    mut after_challenge: T,
) -> Result<(PackedProof<F>, PackedSubclaim<F>, Vec<Vec<F>>), Error>
where
    F: PrimeField + Serialize,
    T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,
{
    let degree = shape.validate()?;
    validate_tables(shape, &tables)?;
    bind(trans, shape, claimed_sum)?;
    let mut expected = claimed_sum.to_vec();
    let mut query = Vec::with_capacity(shape.num_vars);
    let mut rounds = Vec::with_capacity(shape.num_vars);
    for round in 0..shape.num_vars {
        let suffixes = 1usize << (shape.num_vars - round - 1);
        let evaluations = round_evaluations(shape, &tables, suffixes, degree);
        check_round(shape.width, &evaluations, &expected)?;
        trans.append_message(b"packed round", &evaluations);
        let r = trans.get_vec_challenge(b"packed independent challenges", shape.width);
        expected = r
            .iter()
            .map(|&r| interpolate_uni_poly(&evaluations, r))
            .collect();
        let pair = challenge_pair(&r).map_err(shape_error)?;
        tables
            .par_iter_mut()
            .try_for_each(|table| table.fold_in_place(&pair).map_err(shape_error))?;
        after_challenge(trans, round, &pair)?;
        query.push(pair);
        rounds.push(evaluations);
    }
    let terminal: Vec<Vec<F>> = tables.iter().map(|t| t.values().to_vec()).collect();
    if shape.evaluate(&terminal)? != expected {
        return Err(reject("false packed terminal claim"));
    }
    Ok((
        PackedProof { rounds },
        PackedSubclaim { query, expected },
        terminal,
    ))
}

/// Verify round consistency and return the remaining commitment obligation.
pub fn verify<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    claimed_sum: &[F],
    proof: &PackedProof<F>,
) -> Result<PackedSubclaim<F>, Error> {
    verify_with_rounds(trans, shape, claimed_sum, proof, |_, _, _| Ok(()))
}

/// Verify with the same per-challenge authenticated-oracle schedule as proving.
pub fn verify_with_rounds<F, T>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    claimed_sum: &[F],
    proof: &PackedProof<F>,
    after_challenge: T,
) -> Result<PackedSubclaim<F>, Error>
where
    F: PrimeField + Serialize,
    T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,
{
    let degree = shape.validate()?;
    if !proof_dimensions(shape.num_vars, degree, &proof.rounds) {
        return Err(reject("incorrect packed proof length"));
    }
    bind(trans, shape, claimed_sum)?;
    verify_rounds(
        trans,
        shape.width,
        claimed_sum.to_vec(),
        &proof.rounds,
        after_challenge,
    )
}

pub(crate) fn proof_dimensions<F>(variables: usize, degree: usize, rounds: &[Vec<F>]) -> bool {
    if rounds.len() != variables {
        return false;
    }
    let mut i = 0;
    while i < variables {
        if rounds[i].len() != degree + 1 {
            return false;
        }
        i += 1;
    }
    true
}

fn round_values<F: PrimeField>(evaluations: &[F], points: &[F]) -> Vec<F> {
    let mut values = Vec::with_capacity(points.len());
    let mut i = 0;
    while i < points.len() {
        values.push(interpolate_uni_poly(evaluations, points[i]));
        i += 1;
    }
    values
}

fn verify_rounds<F, T>(
    trans: &mut Transcript<F>,
    width: usize,
    mut expected: Vec<F>,
    rounds: &[Vec<F>],
    mut after_challenge: T,
) -> Result<PackedSubclaim<F>, Error>
where
    F: PrimeField + Serialize,
    T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,
{
    let mut query = Vec::with_capacity(rounds.len());
    let mut round = 0;
    while round < rounds.len() {
        let evaluations = &rounds[round];
        check_round(width, evaluations, &expected)?;
        trans.append_message(b"packed round", evaluations);
        let r = trans.get_vec_challenge(b"packed independent challenges", width);
        expected = round_values(evaluations, &r);
        let pair = challenge_pair(&r).map_err(shape_error)?;
        after_challenge(trans, round, &pair)?;
        query.push(pair);
        round += 1;
    }
    Ok(PackedSubclaim { query, expected })
}

/// Compute an honest hypercube sum, useful for constructing claims and fixtures.
pub fn sum<F: PrimeField>(
    shape: &PackedShape<F>,
    factors: &[PackedTable<F>],
) -> Result<Vec<F>, Error> {
    shape.validate()?;
    validate_tables(shape, factors)?;
    let mut total = vec![F::zero(); shape.width];
    for b in 0..(1usize << shape.num_vars) {
        for (coefficient, indices) in &shape.terms {
            for lane in 0..shape.width {
                total[lane] += indices
                    .iter()
                    .fold(*coefficient, |acc, &i| acc * factors[i].at(b)[lane]);
            }
        }
    }
    Ok(total)
}

pub(crate) fn validate_tables<F: PrimeField>(
    shape: &PackedShape<F>,
    tables: &[impl std::borrow::Borrow<PackedTable<F>>],
) -> Result<(), Error> {
    if tables.len() != shape.num_factors {
        return Err(reject("incorrect packed factor count"));
    }
    for table in tables {
        let table = table.borrow();
        table.validate().map_err(shape_error)?;
        if table.num_vars() != shape.num_vars || table.width() != shape.width {
            return Err(reject("incorrect packed factor shape"));
        }
    }
    Ok(())
}

fn bind<F: PrimeField + Serialize>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    claim: &[F],
) -> Result<(), Error> {
    if claim.len() != shape.width {
        return Err(reject("incorrect packed claim width"));
    }
    trans.append_message(b"packed sumcheck v1", shape);
    trans.append_message(b"packed claimed sum", &claim);
    Ok(())
}

pub(crate) fn check_round<F: Field>(
    width: usize,
    evaluations: &[F],
    expected: &[F],
) -> Result<(), Error> {
    let mut lane = 0;
    while lane < width {
        if !(evaluations[2 * lane] + evaluations[2 * lane + 1] == expected[lane]) {
            return Err(reject("packed round inconsistent with claim"));
        }
        lane += 1;
    }
    Ok(())
}

pub(crate) fn reject(message: &str) -> Error {
    Error::Reject(Some(message.into()))
}
pub(crate) fn shape_error(error: ShapeError) -> Error {
    reject(&error.to_string())
}

// Forward differences extrapolate the degree-(2k-1) lane interpolation with
// additions only, instead of multiplying by a dense basis at every node.
#[derive(Default)]
pub(crate) struct DifferenceScratch<F> {
    differences: Vec<F>,
    diagonal: Vec<F>,
}

pub(crate) fn extrapolate<F: Field>(
    values: &mut Vec<F>,
    output_len: usize,
    scratch: &mut DifferenceScratch<F>,
) {
    if output_len <= values.len() {
        return;
    }
    if values.len() == 8 {
        let mut d = [
            values[0], values[1], values[2], values[3], values[4], values[5], values[6], values[7],
        ];
        let mut diag = [F::zero(); 8];
        diag[0] = d[7];
        for order in 1..8 {
            let end = 8 - order;
            for i in 0..end {
                d[i] = d[i + 1] - d[i];
            }
            diag[order] = d[end - 1];
        }
        let extra = output_len - 8;
        values.reserve(extra);
        for _ in 0..extra {
            diag[6] += diag[7];
            diag[5] += diag[6];
            diag[4] += diag[5];
            diag[3] += diag[4];
            diag[2] += diag[3];
            diag[1] += diag[2];
            diag[0] += diag[1];
            values.push(diag[0]);
        }
        return;
    }
    if values.len() == 16 {
        let mut d = [
            values[0], values[1], values[2], values[3], values[4], values[5], values[6], values[7],
            values[8], values[9], values[10], values[11], values[12], values[13], values[14],
            values[15],
        ];
        let mut diag = [F::zero(); 16];
        diag[0] = d[15];
        for order in 1..16 {
            let end = 16 - order;
            for i in 0..end {
                d[i] = d[i + 1] - d[i];
            }
            diag[order] = d[end - 1];
        }
        let extra = output_len - 16;
        values.reserve(extra);
        for _ in 0..extra {
            for i in (0..15).rev() {
                diag[i] += diag[i + 1];
            }
            values.push(diag[0]);
        }
        return;
    }
    let differences = &mut scratch.differences;
    let diagonal = &mut scratch.diagonal;
    differences.clear();
    differences.extend_from_slice(values);
    diagonal.clear();
    diagonal.push(*values.last().unwrap());
    for order in 1..values.len() {
        for i in 0..values.len() - order {
            differences[i] = differences[i + 1] - differences[i];
        }
        diagonal.push(differences[values.len() - order - 1]);
    }
    while values.len() < output_len {
        for i in (0..diagonal.len() - 1).rev() {
            let next = diagonal[i + 1];
            diagonal[i] += next;
        }
        values.push(diagonal[0]);
    }
}

// Cell-constant factors have the same 2k interpolation inputs for every
// suffix. Cache their evaluations once, without reordering product arithmetic.
pub(crate) fn constant_interpolations<F: Field>(
    tables: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
    degree: usize,
) -> Vec<Option<Vec<F>>> {
    tables
        .par_iter()
        .map(|table| {
            let table = table.borrow();
            if table
                .constant_lanes()
                .expect("validated packed factor")
                .is_none()
            {
                return None;
            }
            let mut values = Vec::with_capacity(degree + 1);
            for lane in 0..table.width() {
                values.push(table.at(0)[lane]);
                values.push(table.at(1)[lane]);
            }
            extrapolate(&mut values, degree + 1, &mut DifferenceScratch::default());
            Some(values)
        })
        .collect()
}

/// Stack-allocated forward-difference extrapolation for `width` in `{4, 8}` (`nodes <= 64`).
/// Returns `false` if both `row0` and `row1` are identically zero.
#[inline]
pub(crate) fn extrapolate_pair_stack<F: Field>(
    row0: &[F],
    row1: &[F],
    out: &mut [F; 64],
    output_len: usize,
) -> bool {
    let k = row0.len();
    debug_assert!(output_len <= 64);
    if row0.iter().all(|v| v.is_zero()) && row1.iter().all(|v| v.is_zero()) {
        return false;
    }
    if k == 4 {
        let mut d = [
            row0[0], row1[0], row0[1], row1[1], row0[2], row1[2], row0[3], row1[3],
        ];
        out[..8].copy_from_slice(&d);
        if output_len <= 8 {
            return true;
        }
        let mut diag = [F::zero(); 8];
        diag[0] = d[7];
        for order in 1..8 {
            let end = 8 - order;
            for i in 0..end {
                d[i] = d[i + 1] - d[i];
            }
            diag[order] = d[end - 1];
        }
        for slot in &mut out[8..output_len] {
            diag[6] += diag[7];
            diag[5] += diag[6];
            diag[4] += diag[5];
            diag[3] += diag[4];
            diag[2] += diag[3];
            diag[1] += diag[2];
            diag[0] += diag[1];
            *slot = diag[0];
        }
        return true;
    }
    if k == 8 {
        let mut d = [
            row0[0], row1[0], row0[1], row1[1], row0[2], row1[2], row0[3], row1[3], row0[4],
            row1[4], row0[5], row1[5], row0[6], row1[6], row0[7], row1[7],
        ];
        out[..16].copy_from_slice(&d);
        if output_len <= 16 {
            return true;
        }
        let mut diag = [F::zero(); 16];
        diag[0] = d[15];
        for order in 1..16 {
            let end = 16 - order;
            for i in 0..end {
                d[i] = d[i + 1] - d[i];
            }
            diag[order] = d[end - 1];
        }
        for slot in &mut out[16..output_len] {
            for i in (0..15).rev() {
                diag[i] += diag[i + 1];
            }
            *slot = diag[0];
        }
        return true;
    }
    unreachable!("extrapolate_pair_stack only called for width in {{4, 8}}")
}

pub(crate) fn round_evaluations<F: PrimeField>(
    shape: &PackedShape<F>,
    tables: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
    suffixes: usize,
    degree: usize,
) -> Vec<F> {
    let cached = constant_interpolations(tables, degree);
    // Factor out any shared trailing factor (e.g. ZeroCheck's `eq` polynomial, which
    // appears as the last factor of every term in `reduced_shape`) so we multiply by it
    // ONCE per node instead of once per term.
    let shared_last = shape.terms.first().and_then(|(_, idx)| {
        let last = *idx.last()?;
        if shape
            .terms
            .iter()
            .all(|(_, t)| t.len() >= 2 && t.last() == Some(&last))
        {
            Some(last)
        } else {
            None
        }
    });
    let one = F::one();
    let neg_one = -one;
    let nodes = degree + 1;
    // Fast streaming L1-stack + 160-bit lazy-reduction path (`refs/2026-587.pdf`):
    // skips zero factors/suffixes, avoids 33-vector heap allocation, and reduces once per node.
    if let Some(eq_idx) = shared_last {
        if nodes <= 64
            && (shape.width == 4 || shape.width == 8)
            && shape.terms.iter().all(|(_, idx)| idx.len() <= 3)
        {
            if suffixes >= 8 && suffixes % 8 == 0 {
                // 8-suffix AVX-512 batched SoA path: runs forward-difference extrapolation
                // across 8 suffixes simultaneously in `__m512i` registers + 160-bit lazy MACs!
                let groups = suffixes / 8;
                return (0..groups)
                    .into_par_iter()
                    .fold(
                        || [F::zero(); 64],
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

                            let extrap_8 = |t_idx: usize,
                                            out: &mut [[F; 8]; 64],
                                            tmp: &mut [F; 64]|
                             -> bool {
                                if let Some(ref c) = cached[t_idx] {
                                    for n in 0..nodes {
                                        out[n] = [c[n]; 8];
                                    }
                                    return true;
                                }
                                let tbl = tables[t_idx].borrow();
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
                                        if extrapolate_pair_stack(rows0[l], rows1[l], tmp, nodes) {
                                            for n in 0..nodes {
                                                out[n][l] = tmp[n];
                                            }
                                        } else {
                                            for n in 0..nodes {
                                                out[n][l] = F::zero();
                                            }
                                        }
                                    }
                                }
                                true
                            };

                            for (coefficient, indices) in &shape.terms {
                                let prefix = &indices[..indices.len() - 1];
                                match prefix {
                                    [i0, i1] => {
                                        if !extrap_8(*i0, &mut buf0_soa, &mut scalar_tmp) {
                                            continue;
                                        }
                                        if !extrap_8(*i1, &mut buf1_soa, &mut scalar_tmp) {
                                            continue;
                                        }
                                        if *coefficient == one {
                                            for n in 0..nodes {
                                                if F::wide_mul_add_slice(
                                                    &mut acc_lo[n],
                                                    &mut acc_hi[n],
                                                    &buf0_soa[n],
                                                    &buf1_soa[n],
                                                ) {
                                                    any_wide = true;
                                                } else {
                                                    any_extra = true;
                                                    for l in 0..8 {
                                                        acc_extra[n][l] +=
                                                            buf0_soa[n][l] * buf1_soa[n][l];
                                                    }
                                                }
                                            }
                                        } else if *coefficient == neg_one {
                                            any_extra = true;
                                            for n in 0..nodes {
                                                for l in 0..8 {
                                                    acc_extra[n][l] -=
                                                        buf0_soa[n][l] * buf1_soa[n][l];
                                                }
                                            }
                                        } else {
                                            any_extra = true;
                                            for n in 0..nodes {
                                                for l in 0..8 {
                                                    acc_extra[n][l] += *coefficient
                                                        * (buf0_soa[n][l] * buf1_soa[n][l]);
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
                                            for n in 0..nodes {
                                                for l in 0..8 {
                                                    acc_extra[n][l] += buf0_soa[n][l];
                                                }
                                            }
                                        } else if *coefficient == neg_one {
                                            for n in 0..nodes {
                                                for l in 0..8 {
                                                    acc_extra[n][l] -= buf0_soa[n][l];
                                                }
                                            }
                                        } else {
                                            for n in 0..nodes {
                                                for l in 0..8 {
                                                    acc_extra[n][l] +=
                                                        *coefficient * buf0_soa[n][l];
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
                            if !extrap_8(eq_idx, &mut buf0_soa, &mut scalar_tmp) {
                                return total;
                            }
                            for n in 0..nodes {
                                let mut node_sum = F::zero();
                                for l in 0..8 {
                                    let mut val = if any_extra {
                                        acc_extra[n][l]
                                    } else {
                                        F::zero()
                                    };
                                    if any_wide {
                                        val += F::wide_reduce_acc(acc_lo[n][l], acc_hi[n][l]);
                                    }
                                    if !val.is_zero() {
                                        node_sum += val * buf0_soa[n][l];
                                    }
                                }
                                total[n] += node_sum;
                            }
                            total
                        },
                    )
                    .reduce(
                        || [F::zero(); 64],
                        |mut left, right| {
                            for n in 0..nodes {
                                left[n] += right[n];
                            }
                            left
                        },
                    )[..nodes]
                    .to_vec();
            }
            return (0..suffixes)
                .into_par_iter()
                .fold(
                    || [F::zero(); 64],
                    |mut total, b| {
                        let mut acc_lo = [0u128; 64];
                        let mut acc_hi = [0u64; 64];
                        let mut acc_extra = [F::zero(); 64];
                        let mut any_wide = false;
                        let mut any_extra = false;
                        let mut buf0 = [F::zero(); 64];
                        let mut buf1 = [F::zero(); 64];
                        for (coefficient, indices) in &shape.terms {
                            let prefix = &indices[..indices.len() - 1];
                            match prefix {
                                [i0, i1] => {
                                    let s0: &[F] = if let Some(ref c) = cached[*i0] {
                                        &c[..nodes]
                                    } else {
                                        let t0 = tables[*i0].borrow();
                                        if !extrapolate_pair_stack(
                                            t0.at(2 * b),
                                            t0.at(2 * b + 1),
                                            &mut buf0,
                                            nodes,
                                        ) {
                                            continue;
                                        }
                                        &buf0[..nodes]
                                    };
                                    let s1: &[F] = if let Some(ref c) = cached[*i1] {
                                        &c[..nodes]
                                    } else {
                                        let t1 = tables[*i1].borrow();
                                        if !extrapolate_pair_stack(
                                            t1.at(2 * b),
                                            t1.at(2 * b + 1),
                                            &mut buf1,
                                            nodes,
                                        ) {
                                            continue;
                                        }
                                        &buf1[..nodes]
                                    };
                                    if *coefficient == one {
                                        if F::wide_mul_add_slice(
                                            &mut acc_lo[..nodes],
                                            &mut acc_hi[..nodes],
                                            s0,
                                            s1,
                                        ) {
                                            any_wide = true;
                                        } else {
                                            any_extra = true;
                                            for n in 0..nodes {
                                                acc_extra[n] += s0[n] * s1[n];
                                            }
                                        }
                                    } else if *coefficient == neg_one {
                                        any_extra = true;
                                        for n in 0..nodes {
                                            acc_extra[n] -= s0[n] * s1[n];
                                        }
                                    } else {
                                        any_extra = true;
                                        for n in 0..nodes {
                                            acc_extra[n] += *coefficient * (s0[n] * s1[n]);
                                        }
                                    }
                                }
                                [i0] => {
                                    let s0: &[F] = if let Some(ref c) = cached[*i0] {
                                        &c[..nodes]
                                    } else {
                                        let t0 = tables[*i0].borrow();
                                        if !extrapolate_pair_stack(
                                            t0.at(2 * b),
                                            t0.at(2 * b + 1),
                                            &mut buf0,
                                            nodes,
                                        ) {
                                            continue;
                                        }
                                        &buf0[..nodes]
                                    };
                                    any_extra = true;
                                    if *coefficient == one {
                                        for n in 0..nodes {
                                            acc_extra[n] += s0[n];
                                        }
                                    } else if *coefficient == neg_one {
                                        for n in 0..nodes {
                                            acc_extra[n] -= s0[n];
                                        }
                                    } else {
                                        for n in 0..nodes {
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
                        let eq_slice: &[F] = if let Some(ref c) = cached[eq_idx] {
                            &c[..nodes]
                        } else {
                            let teq = tables[eq_idx].borrow();
                            if !extrapolate_pair_stack(
                                teq.at(2 * b),
                                teq.at(2 * b + 1),
                                &mut buf0,
                                nodes,
                            ) {
                                return total;
                            }
                            &buf0[..nodes]
                        };
                        for n in 0..nodes {
                            let mut val = if any_extra { acc_extra[n] } else { F::zero() };
                            if any_wide {
                                val += F::wide_reduce_acc(acc_lo[n], acc_hi[n]);
                            }
                            if !val.is_zero() {
                                total[n] += val * eq_slice[n];
                            }
                        }
                        total
                    },
                )
                .reduce(
                    || [F::zero(); 64],
                    |mut left, right| {
                        for n in 0..nodes {
                            left[n] += right[n];
                        }
                        left
                    },
                )[..nodes]
                .to_vec();
        }
    }
    (0..suffixes)
        .into_par_iter()
        .fold(
            || {
                (
                    vec![F::zero(); degree + 1],
                    (0..tables.len())
                        .map(|i| {
                            cached[i]
                                .clone()
                                .unwrap_or_else(|| Vec::with_capacity(degree + 1))
                        })
                        .collect::<Vec<_>>(),
                    DifferenceScratch::default(),
                )
            },
            |(mut total, mut interpolated, mut scratch), b| {
                for (i, (table, values)) in tables.iter().zip(&mut interpolated).enumerate() {
                    let table = table.borrow();
                    if cached[i].is_some() {
                        continue;
                    }
                    values.clear();
                    let row0 = table.at(2 * b);
                    let row1 = table.at(2 * b + 1);
                    for lane in 0..shape.width {
                        values.push(row0[lane]);
                        values.push(row1[lane]);
                    }
                    extrapolate(values, degree + 1, &mut scratch);
                }
                if let Some(eq_idx) = shared_last {
                    let eq_vals = &interpolated[eq_idx];
                    for (node, out) in total.iter_mut().enumerate() {
                        let mut acc = F::zero();
                        for (coefficient, indices) in &shape.terms {
                            let prefix = &indices[..indices.len() - 1];
                            let prod = match prefix {
                                [i0] => interpolated[*i0][node],
                                [i0, i1] => interpolated[*i0][node] * interpolated[*i1][node],
                                [i0, i1, i2] => {
                                    interpolated[*i0][node]
                                        * interpolated[*i1][node]
                                        * interpolated[*i2][node]
                                }
                                _ => prefix
                                    .iter()
                                    .fold(F::one(), |v, &i| v * interpolated[i][node]),
                            };
                            if *coefficient == one {
                                acc += prod;
                            } else if *coefficient == neg_one {
                                acc -= prod;
                            } else {
                                acc += *coefficient * prod;
                            }
                        }
                        if !acc.is_zero() {
                            *out += acc * eq_vals[node];
                        }
                    }
                } else {
                    for (coefficient, indices) in &shape.terms {
                        for (node, out) in total.iter_mut().enumerate() {
                            let prod = match indices.as_slice() {
                                [i0] => interpolated[*i0][node],
                                [i0, i1] => interpolated[*i0][node] * interpolated[*i1][node],
                                [i0, i1, i2] => {
                                    interpolated[*i0][node]
                                        * interpolated[*i1][node]
                                        * interpolated[*i2][node]
                                }
                                _ => indices
                                    .iter()
                                    .fold(F::one(), |v, &i| v * interpolated[i][node]),
                            };
                            if *coefficient == one {
                                *out += prod;
                            } else if *coefficient == neg_one {
                                *out -= prod;
                            } else {
                                *out += *coefficient * prod;
                            }
                        }
                    }
                }
                (total, interpolated, scratch)
            },
        )
        .map(|(total, _, _)| total)
        .reduce(
            || vec![F::zero(); degree + 1],
            |mut left, right| {
                for (a, b) in left.iter_mut().zip(right) {
                    *a += b;
                }
                left
            },
        )
}

#[cfg(test)]
mod constant_tests {
    use super::*;
    use algebra::{BabyBear, Goldilocks};
    fn check<F: PrimeField + From<usize>>() {
        for k in [1, 3, 8] {
            let n = 3;
            let dense = PackedTable::new(
                n,
                k,
                (0..(1 << n) * k).map(|i| F::from(i * 7 + 3)).collect(),
            )
            .unwrap();
            let constant = PackedTable::new(
                n,
                k,
                (0..1 << n)
                    .flat_map(|_| (0..k).map(|i| F::from(i * 3 + 5)))
                    .collect(),
            )
            .unwrap();
            let zero = PackedTable::new(n, k, vec![F::zero(); (1 << n) * k]).unwrap();
            let tables = vec![dense, constant, zero];
            let shape = PackedShape {
                num_vars: n,
                width: k,
                num_factors: 3,
                terms: vec![
                    (F::one(), vec![0, 1, 1]),
                    (F::from(2), vec![1]),
                    (F::one(), vec![0, 2]),
                ],
            };
            let degree = shape.validate().unwrap();
            let cached = constant_interpolations(&tables, degree);
            assert!(cached[0].is_none());
            assert!(cached[1].is_some());
            assert!(cached[2].is_some());
            let actual = round_evaluations(&shape, &tables, 1 << (n - 1), degree);
            let mut expected = vec![F::zero(); degree + 1];
            for (node, out) in expected.iter_mut().enumerate() {
                // Direct interpolation from the 2k Boolean/lane values uses
                // multiplication/division, independently of forward differences.
                let weights = lagrange_weights(2 * k, F::from(node));
                for b in 0..1 << (n - 1) {
                    let at: Vec<_> = tables
                        .iter()
                        .map(|table| {
                            (0..k).fold(F::zero(), |s, lane| {
                                s + weights[2 * lane] * table.at(2 * b)[lane]
                                    + weights[2 * lane + 1] * table.at(2 * b + 1)[lane]
                            })
                        })
                        .collect();
                    for (coefficient, indices) in &shape.terms {
                        *out += indices.iter().fold(*coefficient, |v, &i| v * at[i]);
                    }
                }
            }
            assert_eq!(actual, expected);
        }
        let original = vec![F::from(2), F::from(7), F::from(11)];
        let mut values = original.clone();
        extrapolate(
            &mut values,
            original.len(),
            &mut DifferenceScratch::default(),
        );
        assert_eq!(values, original);
    }
    #[test]
    fn cached_rounds_match_direct_interpolation() {
        check::<BabyBear>();
        check::<Goldilocks>();
    }
}

#[cfg(test)]
mod interpolation_tests {
    use super::{challenge_pair, interpolate_uni_poly};
    use algebra::{Field, Goldilocks as F};

    // Compare serialized representatives to the original iterator evaluation.
    fn original(p: &[F], x: F) -> F {
        let zero = F::new(0);
        let one = F::new(1);
        let mut differences = vec![x];
        let mut product = x;
        let mut node = zero;
        for i in 1..p.len() {
            if x == node {
                return p[i - 1];
            }
            node += one;
            differences.push(x - node);
            product *= x - node;
        }
        if x == node {
            return p[p.len() - 1];
        }
        let mut up = (1..p.len()).fold(one, |acc, i| acc * F::new(i as u64));
        let mut down = one;
        let mut remaining = one;
        let mut sum = zero;
        for i in (0..p.len()).rev() {
            sum += p[i] * product * down / (up * differences[i]);
            if i != 0 {
                up *= -remaining;
                down *= node;
                node -= one;
                remaining += one;
            }
        }
        sum
    }

    fn weights(x: F, n: usize) -> Vec<F> {
        let nodes: Vec<_> = (0..n).map(|i| F::new(i as u64)).collect();
        if let Some(i) = nodes.iter().position(|&node| x == node) {
            let mut v = vec![F::new(0); n];
            v[i] = F::new(1);
            return v;
        }
        (0..n)
            .map(|i| {
                let (mut top, mut bottom) = (F::new(1), F::new(1));
                for j in 0..n {
                    if i != j {
                        top *= x - nodes[j];
                        bottom *= nodes[i] - nodes[j];
                    }
                }
                top / bottom
            })
            .collect()
    }

    #[test]
    fn consecutive_nodes_and_raw_field_words() {
        let p = F::MODULUS_VALUE;
        for n in [1, 2, 4, 8, 16, 31, 46, 128] {
            let xs: Vec<_> = (0..n)
                .map(|i| F::new([p, u64::MAX, 1, p - 1, i as u64][i % 5]))
                .collect();
            for x in (0..n as u64).chain([n as u64, p - 1, p, p + 1, u64::MAX, 1 << 63]) {
                let r = F::new(x);
                assert_eq!(
                    bincode::serde::encode_to_vec(
                        &interpolate_uni_poly(&xs, r),
                        bincode::config::standard()
                    )
                    .unwrap(),
                    bincode::serde::encode_to_vec(&original(&xs, r), bincode::config::standard())
                        .unwrap()
                );
            }
            let rows: Vec<_> = xs.iter().map(|&x| weights(x, 2 * n)).collect();
            let pair = challenge_pair(&xs).unwrap();
            for (bit, matrix) in [pair.zero, pair.one].iter().enumerate() {
                let expected: Vec<_> = rows
                    .iter()
                    .flat_map(|r| r.iter().skip(bit).step_by(2))
                    .collect();
                assert_eq!(
                    bincode::serde::encode_to_vec(matrix.values(), bincode::config::standard())
                        .unwrap(),
                    bincode::serde::encode_to_vec(&expected, bincode::config::standard()).unwrap()
                );
            }
        }
    }
}
