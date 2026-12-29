//! Accumulator additions, active-round continuity, endpoints and digit-input links.
//!
//! Canonical roots are supplied by the caller. No shifted/duplicated witness
//! view is committed: deterministic matrix-query maps authenticate those views.
//! Monomial multiplication, key binding and construction of the public initial
//! accumulator remain obligations of the enclosing complete PBS protocol.
use crate::packed_oracle::{
    CanonicalProverOracle, CanonicalVerifierOracle, ProverOracle, VerifierOracle,
};
use algebra::{
    PrimeField,
    matrix_weighted::{Matrix, MatrixPair, PackedTable},
};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    matrix_weighted::{BatchOpening, Parameters, backend::CanonicalPcs},
    utils::{code::RowCode, hash::Hash},
};
use serde::{Deserialize, Serialize};
use sumcheck::packed::challenge_pair;

/// Index of the concatenated input accumulator halves.
pub const INPUT_ACC: usize = 0;
/// Index of the concatenated monomial-times-accumulator halves.
pub const MONOMIAL_PRODUCT: usize = 1;
/// Index of the concatenated external-product input halves.
pub const EXTERNAL_INPUT: usize = 2;
/// Index of the concatenated output accumulator halves.
pub const OUTPUT_ACC: usize = 3;
/// Index of the existing Hadamard sum-product coefficient source.
pub const SUM_PRODUCT: usize = 4;
/// Index of the existing duplicated-a input used by canonical decomposition.
pub const DECOMPOSITION_A: usize = 5;
/// Index of the existing duplicated-b input used by canonical decomposition.
pub const DECOMPOSITION_B: usize = 6;
const SOURCES: usize = 7;
/// False relation, incompatible trusted layout, or rejected canonical opening.
#[derive(Debug, thiserror::Error)]
#[error("packed accumulator linkage: {0}")]
pub struct Error(pub String);
/// Trusted native polynomial and active round dimensions.
#[derive(Clone, Debug, Serialize)]
pub struct Shape {
    polynomial_size: usize,
    rounds: usize,
    padded_rounds: usize,
}
impl Shape {
    /// Configure concatenated a||b tables with consecutive polynomial rows.
    pub fn new(polynomial_size: usize, rounds: usize) -> Result<Self, Error> {
        if !polynomial_size.is_power_of_two() || rounds == 0 {
            return Err(error("polynomial size or active rounds"));
        }
        let padded_rounds = crate::virtual_queries::padded_rows(rounds)
            .ok_or_else(|| error("round padding overflow"))?;
        polynomial_size
            .checked_mul(padded_rounds)
            .and_then(|n| n.checked_mul(2))
            .ok_or_else(|| error("scalar length overflow"))?;
        Ok(Self {
            polynomial_size,
            rounds,
            padded_rounds,
        })
    }
    /// Coefficients per polynomial.
    pub fn polynomial_size(&self) -> usize {
        self.polynomial_size
    }
    /// Actual blind-rotation rounds (padding is not a public iteration).
    pub fn rounds(&self) -> usize {
        self.rounds
    }
    /// Power-of-two row domain for each ciphertext half.
    pub fn padded_rounds(&self) -> usize {
        self.padded_rounds
    }
    /// Exact query counts for INPUT_ACC through DECOMPOSITION_B, before
    /// any other protocol uses the same owners. Shift branches are retained.
    pub fn opening_counts(&self, width: usize) -> Result<[usize; 7], Error> {
        self.coefficient_variables(width)?;
        Ok([self.row_variables() + 3, 1, 3, 2, 1, 1, 1])
    }
    fn coefficient_variables(&self, width: usize) -> Result<usize, Error> {
        if !width.is_power_of_two() || width > self.polynomial_size {
            return Err(error("packing does not divide polynomial size"));
        }
        Ok((self.polynomial_size / width).ilog2() as usize)
    }
    fn row_variables(&self) -> usize {
        self.padded_rounds.ilog2() as usize
    }
    fn validate_dimensions(&self, num_vars: usize, width: usize) -> Result<(), Error> {
        let expected = self.coefficient_variables(width)? + self.row_variables() + 1;
        if num_vars != expected {
            return Err(error("canonical table layout differs from native shape"));
        }
        Ok(())
    }
}
/// Authentic source values for all fixed query maps and one opening per root.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CanonicalProof<F, P> {
    /// Per-source, per-query terminal vectors. Counts derive from trusted shape.
    pub values: Vec<Vec<Vec<F>>>,
    /// Shared-column openings; no view commitment is accepted.
    pub openings: Vec<P>,
}
/// Legacy Brakedown wire spelling.
pub type Proof<F, O> = CanonicalProof<F, BatchOpening<F, O>>;
/// Prove linkage against caller-supplied initial/final a||b polynomials.
pub fn prove<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[&ProverOracle<'_, F, H, C>],
) -> Result<Proof<F, H::Output>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    prove_inner::<F, H, Parameters<C>>(trans, shape, initial, final_acc, &public, &tables, &states)
}
/// Prove using the original tables retained by the selected canonical backend.
pub fn prove_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<CanonicalProof<F, P::BatchProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    prove_inner::<F, H, P>(trans, shape, initial, final_acc, &public, &tables, &states)
}
fn prove_inner<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    tables: &[&PackedTable<F>],
    states: &[&P::State],
) -> Result<CanonicalProof<F, P::BatchProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES || tables.len() != SOURCES || states.len() != SOURCES {
        return Err(error("source count"));
    }
    let initial = sources[0].parameters.normalize_values(initial.to_vec());
    let final_acc = sources[0].parameters.normalize_values(final_acc.to_vec());
    let (base, queries) =
        bind_queries_backend::<F, H, P>(trans, shape, &initial, &final_acc, sources)?;
    let mut values = Vec::with_capacity(SOURCES);
    for ((source, table), queries) in sources.iter().zip(tables).zip(&queries) {
        table.validate().map_err(convert)?;
        if table.width() != source.parameters.width()
            || table.num_vars() != source.parameters.num_vars()
        {
            return Err(error("private source shape"));
        }
        values.push(
            evaluate_many(table, queries)?
                .into_iter()
                .map(|v| source.parameters.normalize_values(v))
                .collect(),
        );
    }
    check(shape, &initial, &final_acc, &base, &values)?;
    let openings = sources
        .iter()
        .zip(states)
        .zip(&queries)
        .zip(&values)
        .map(|(((s, state), q), v)| {
            s.parameters
                .open_many(trans, s.commitment, state, q, v)
                .map_err(convert)
        })
        .collect::<Result<_, _>>()?;
    Ok(CanonicalProof { values, openings })
}
/// Verify legacy arithmetic, endpoints, continuity and canonical roots.
pub fn verify<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[VerifierOracle<'_, H::Output, C>],
    proof: &Proof<F, H::Output>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    verify_canonical::<F, H, Parameters<C>>(trans, shape, initial, final_acc, sources, proof)
}
/// Verify all linkage equations against caller-derived sources and endpoints.
pub fn verify_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &CanonicalProof<F, P::BatchProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let initial = sources[0].parameters.normalize_values(initial.to_vec());
    let final_acc = sources[0].parameters.normalize_values(final_acc.to_vec());
    let (base, queries) =
        bind_queries_backend::<F, H, P>(trans, shape, &initial, &final_acc, sources)?;
    if proof.values.len() != SOURCES
        || proof.openings.len() != SOURCES
        || proof.values.iter().zip(&queries).any(|(v, q)| {
            v.len() != q.len() || v.iter().any(|v| v.len() != sources[0].parameters.width())
        })
    {
        return Err(error("source proof counts or widths"));
    }
    for (s, values) in sources.iter().zip(&proof.values) {
        for value in values {
            s.parameters.validate_values(value).map_err(convert)?;
        }
    }
    check(shape, &initial, &final_acc, &base, &proof.values)?;
    for (((source, q), values), opening) in sources
        .iter()
        .zip(&queries)
        .zip(&proof.values)
        .zip(&proof.openings)
    {
        source
            .parameters
            .verify_many(trans, source.commitment, q, values, opening)
            .map_err(convert)?;
    }
    Ok(())
}

/// Multi-root batched accumulator linkage proof opening all 7 Role-0 tables in ONE
/// LiftWHIR multi-root proof (eliminating 6 redundant Role-0 WHIR proofs).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedCanonicalProof<F, M> {
    /// Per-source responses on the deduplicated union of accumulator queries (`[7][Q_union][width]`).
    pub values_per_root: Vec<Vec<Vec<F>>>,
    /// Single multi-root opening across all 7 canonical sources.
    pub opening: M,
}

fn deduplicated_queries<F: PrimeField>(
    per_source: &[Vec<Vec<MatrixPair<F>>>],
) -> (Vec<Vec<MatrixPair<F>>>, Vec<Vec<usize>>) {
    let mut unique: Vec<Vec<MatrixPair<F>>> = Vec::new();
    let mut mapping: Vec<Vec<usize>> = Vec::with_capacity(per_source.len());
    for qs in per_source {
        let mut idx_list = Vec::with_capacity(qs.len());
        for q in qs {
            if let Some(pos) = unique.iter().position(|u| u == q) {
                idx_list.push(pos);
            } else {
                let pos = unique.len();
                unique.push(q.clone());
                idx_list.push(pos);
            }
        }
        mapping.push(idx_list);
    }
    (unique, mapping)
}

/// Prove all 7 accumulator linkage sources in ONE batched multi-root PCS opening.
pub fn prove_batched_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<BatchedCanonicalProof<F, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use rayon::prelude::*;
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    let (base, queries) =
        bind_queries_backend::<F, H, P>(trans, shape, &initial, &final_acc, &public)?;
    for (source, table) in public.iter().zip(&tables) {
        table.validate().map_err(convert)?;
        if table.width() != source.parameters.width()
            || table.num_vars() != source.parameters.num_vars()
        {
            return Err(error("private source shape"));
        }
    }
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_refs: Vec<&[MatrixPair<F>]> = unique_queries.iter().map(Vec::as_slice).collect();
    let per_source_vals: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .into_par_iter()
        .map(|s| {
            PackedTable::evaluate_many_slices(
                tables[s].num_vars(),
                tables[s].width(),
                tables[s].values(),
                &q_refs,
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut values_per_root = Vec::with_capacity(SOURCES);
    for (s, vals) in per_source_vals.into_iter().enumerate() {
        let norm: Vec<_> = vals
            .into_iter()
            .map(|v| public[s].parameters.normalize_values(v))
            .collect();
        values_per_root.push(norm);
    }
    let checked_values: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .map(|s| {
            mapping[s]
                .iter()
                .map(|&qi| values_per_root[s][qi].clone())
                .collect()
        })
        .collect();
    check(shape, &initial, &final_acc, &base, &checked_values)?;
    let roots: Vec<_> = sources.iter().map(|s| s.commitment).collect();
    let opening = pp0
        .open_multi_root(trans, &roots, &states, &unique_queries, &values_per_root)
        .map_err(convert)?;
    Ok(BatchedCanonicalProof {
        values_per_root,
        opening,
    })
}

/// Verify all 7 accumulator linkage sources from ONE batched multi-root PCS opening.
pub fn verify_batched_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &BatchedCanonicalProof<F, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    let (base, queries) =
        bind_queries_backend::<F, H, P>(trans, shape, &initial, &final_acc, sources)?;
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_count = unique_queries.len();
    if proof.values_per_root.len() != SOURCES
        || proof
            .values_per_root
            .iter()
            .any(|v| v.len() != q_count || v.iter().any(|x| x.len() != pp0.width()))
    {
        return Err(error("batched accumulator proof counts or widths"));
    }
    for (s, values) in sources.iter().zip(&proof.values_per_root) {
        for value in values {
            s.parameters.validate_values(value).map_err(convert)?;
        }
    }
    let checked_values: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .map(|s| {
            mapping[s]
                .iter()
                .map(|&qi| proof.values_per_root[s][qi].clone())
                .collect()
        })
        .collect();
    check(shape, &initial, &final_acc, &base, &checked_values)?;
    let roots: Vec<_> = sources.iter().map(|s| s.commitment).collect();
    pp0.verify_multi_root(
        trans,
        &roots,
        &unique_queries,
        &proof.values_per_root,
        &proof.opening,
    )
    .map_err(convert)
}

/// Deferred opening payload `(queries, values_per_root)` for all 7 accumulator sources.
pub type DeferredClaims<F> = (Vec<Vec<MatrixPair<F>>>, Vec<Vec<Vec<F>>>);

/// Virtual-CMux accumulator linkage proof (`Protocol-16`):
/// Eliminates the 5 algebraically redundant committed Role-0 tables (`MONOMIAL_PRODUCT`,
/// `EXTERNAL_INPUT`, `OUTPUT_ACC`, `DECOMPOSITION_A`, `DECOMPOSITION_B`), authenticating ONLY
/// the 2 independent committed sources `[INPUT_ACC = ac[0], SUM_PRODUCT = co[2d]]` via
/// `OUTPUT_ACC := INPUT_ACC + SUM_PRODUCT`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualCmuxProof<F> {
    /// `INPUT_ACC` (`ac[0]`) evaluated at `[q_base, q_init, q_final, q_shift_0, ..., q_shift_r]`.
    pub input_acc_values: Vec<Vec<F>>,
    /// `SUM_PRODUCT` (`co[2d]`) evaluated ONLY at `[q_base, q_final]`.
    pub sum_product_values: [Vec<F>; 2],
}

/// Deferred claims emitted by `VirtualCmuxProof`:
/// `(input_acc_claims, sum_product_claims, base_query)`.
pub type VirtualCmuxDeferredClaims<F> = (
    DeferredClaims<F>,
    DeferredClaims<F>,
    Vec<MatrixPair<F>>,
);

fn bind_virtual_cmux_backend<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>; 2],
) -> Result<Vec<MatrixPair<F>>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if initial.len() != 2 * shape.polynomial_size || final_acc.len() != initial.len() {
        return Err(error("virtual-cmux public endpoint lengths"));
    }
    let pp = sources[0].parameters;
    shape.validate_dimensions(pp.num_vars(), pp.width())?;
    if sources[1].parameters.width() != pp.width()
        || sources[1].parameters.num_vars() != pp.num_vars()
    {
        return Err(error("incompatible virtual-cmux source dimensions"));
    }
    let p: u128 = F::MODULUS_VALUE.to_string().parse().map_err(convert)?;
    if 2 * pp.width() as u128 >= p {
        return Err(error("field too small for lane interpolation"));
    }
    let contexts = [
        (
            sources[0].parameters.context().map_err(convert)?,
            sources[0].commitment,
        ),
        (
            sources[1].parameters.context().map_err(convert)?,
            sources[1].commitment,
        ),
    ];
    trans.append_message(
        b"HasteBoots virtual-cmux accumulator v16",
        &(P::ACCUMULATOR_DOMAIN, shape, initial, final_acc, contexts),
    );
    crate::virtual_queries::point(
        trans,
        pp.num_vars(),
        pp.width(),
        b"accumulator independent lane challenges",
    )
    .map_err(convert)
}

fn virtual_cmux_queries<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
) -> Result<(Vec<Vec<MatrixPair<F>>>, Vec<Vec<MatrixPair<F>>>), Error> {
    let q_init = select_row(shape, width, base, 0)?;
    let q_final = select_row(shape, width, base, shape.rounds - 1)?;
    let mut states = Vec::with_capacity(4 + shape.row_variables());
    states.push(base.to_vec());
    states.push(q_init);
    states.push(q_final.clone());
    let states = append_shifts(shape, width, base, states)?;
    let mut products = Vec::with_capacity(2);
    products.push(base.to_vec());
    products.push(q_final);
    Ok((states, products))
}

fn endpoint_halves<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
    endpoint: &[F],
) -> Result<(Vec<F>, Vec<F>), Error> {
    let c = shape.coefficient_variables(width)?;
    let query = &base[..c];
    let (left, right) = endpoint.split_at(shape.polynomial_size);
    let a = PackedTable::new(c, width, left.to_vec()).map_err(convert)?;
    let b = PackedTable::new(c, width, right.to_vec()).map_err(convert)?;
    let u = crate::virtual_queries::evaluate(&a, query).map_err(convert)?;
    let v = crate::virtual_queries::evaluate(&b, query).map_err(convert)?;
    Ok((u, v))
}

fn weighted_halves<F: PrimeField>(
    base: &[MatrixPair<F>],
    halves: &(Vec<F>, Vec<F>),
    weight: &Matrix<F>,
) -> Result<Vec<F>, Error> {
    let a = weight.mul_vector(&halves.0).map_err(convert)?;
    let b = weight.mul_vector(&halves.1).map_err(convert)?;
    base[base.len() - 1].combine(&a, &b).map_err(convert)
}

fn sum_shifts<F: PrimeField>(states: &[Vec<F>], lane: usize) -> F {
    let mut shifted = F::zero();
    let mut i = 3;
    while i < states.len() {
        shifted += states[i][lane];
        i += 1;
    }
    shifted
}

fn check_virtual_cmux<F: PrimeField>(
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    base: &[MatrixPair<F>],
    ac0_vals: &[Vec<F>],
    sp_vals: &[Vec<F>; 2],
) -> Result<(), Error> {
    let width = ac0_vals[0].len();
    let init = endpoint_halves(shape, width, base, initial)?;
    let end = endpoint_halves(shape, width, base, final_acc)?;
    let identity = Matrix::identity(width).map_err(convert)?;
    let expected_initial = weighted_halves(base, &init, &identity)?;
    let expected_final = weighted_halves(base, &end, &identity)?;
    let correction_initial = weighted_halves(
        base,
        &init,
        &row_weight(shape, width, base, shape.padded_rounds - 1)?,
    )?;
    let correction_final = weighted_halves(
        base,
        &end,
        &row_weight(shape, width, base, shape.rounds - 1)?,
    )?;
    let mut lane = 0;
    loop {
        if lane == width {
            return Ok(());
        }
        let out_base = ac0_vals[0][lane] + sp_vals[0][lane];
        let out_final = ac0_vals[2][lane] + sp_vals[1][lane];
        if ac0_vals[1][lane] != expected_initial[lane] || out_final != expected_final[lane] {
            return Err(error("false virtual-cmux accumulator endpoint identity"));
        }
        let shifted = sum_shifts(ac0_vals, lane);
        if shifted - out_base != correction_initial[lane] - correction_final[lane] {
            return Err(error("false virtual-cmux accumulator round continuity"));
        }
        lane += 1;
    }
}

/// Prove accumulator round continuity & endpoints using ONLY `[ac[0], co[2d]]` (`Protocol-16` Virtual-CMux).
pub fn prove_virtual_cmux_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
) -> Result<(VirtualCmuxProof<F>, VirtualCmuxDeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public = [sources[0].verifier(), sources[1].verifier()];
    let tables = [sources[0].table(), sources[1].table()];
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    let base = bind_virtual_cmux_backend::<F, H, P>(trans, shape, &initial, &final_acc, &public)?;
    for (source, table) in public.iter().zip(&tables) {
        table.validate().map_err(convert)?;
        if table.width() != source.parameters.width()
            || table.num_vars() != source.parameters.num_vars()
        {
            return Err(error("private virtual-cmux source shape"));
        }
    }
    let (ac0_qs, sp_qs) = virtual_cmux_queries(shape, pp0.width(), &base)?;
    let (ac0_res, sp_res) = rayon::join(
        || {
            let q_refs: Vec<&[MatrixPair<F>]> = ac0_qs.iter().map(Vec::as_slice).collect();
            PackedTable::evaluate_many_slices(
                tables[0].num_vars(),
                tables[0].width(),
                tables[0].values(),
                &q_refs,
            )
            .map_err(convert)
        },
        || {
            let q_refs: [&[MatrixPair<F>]; 2] = [sp_qs[0].as_slice(), sp_qs[1].as_slice()];
            PackedTable::evaluate_many_slices(
                tables[1].num_vars(),
                tables[1].width(),
                tables[1].values(),
                &q_refs,
            )
            .map_err(convert)
        },
    );
    let input_acc_values: Vec<Vec<F>> = ac0_res?
        .into_iter()
        .map(|v| public[0].parameters.normalize_values(v))
        .collect();
    let mut sp_vec = sp_res?
        .into_iter()
        .map(|v| public[1].parameters.normalize_values(v));
    let sum_product_values = [sp_vec.next().unwrap(), sp_vec.next().unwrap()];
    check_virtual_cmux(
        shape,
        &initial,
        &final_acc,
        &base,
        &input_acc_values,
        &sum_product_values,
    )?;
    trans.append_message(
        b"virtual-cmux accumulator terminal values v16",
        &(&input_acc_values, &sum_product_values),
    );
    let ac0_claims = (ac0_qs, vec![input_acc_values.clone()]);
    let sp_claims = (
        sp_qs,
        vec![vec![
            sum_product_values[0].clone(),
            sum_product_values[1].clone(),
        ]],
    );
    Ok((
        VirtualCmuxProof {
            input_acc_values,
            sum_product_values,
        },
        (ac0_claims, sp_claims, base),
    ))
}

fn cmux_public<F, H, P>(
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>; 2],
    initial: &[F],
    final_acc: &[F],
) -> (usize, Vec<F>, Vec<F>)
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let pp = sources[0].parameters;
    let initial = pp.normalize_values(initial.to_vec());
    let final_acc = pp.normalize_values(final_acc.to_vec());
    (pp.width(), initial, final_acc)
}

fn matching_width<F>(values: &[Vec<F>], width: usize) -> bool {
    let mut i = 0;
    while i < values.len() {
        if values[i].len() != width {
            return false;
        }
        i += 1;
    }
    true
}

fn accepted_cmux<F, H, P>(
    shape: &Shape,
    endpoints: &(usize, Vec<F>, Vec<F>),
    base: Vec<MatrixPair<F>>,
    proof: &VirtualCmuxProof<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>; 2],
) -> Result<VirtualCmuxDeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let width = endpoints.0;
    let (states, products) = virtual_cmux_queries(shape, width, &base)?;
    if proof.input_acc_values.len() != states.len()
        || proof.sum_product_values[0].len() != width
        || proof.sum_product_values[1].len() != width
    {
        return Err(error("virtual-cmux accumulator proof counts or widths"));
    }
    if !matching_width(&proof.input_acc_values, width) {
        return Err(error("virtual-cmux accumulator proof counts or widths"));
    }
    for v in &proof.input_acc_values {
        sources[0].parameters.validate_values(v).map_err(convert)?;
    }
    for v in &proof.sum_product_values {
        sources[1].parameters.validate_values(v).map_err(convert)?;
    }
    check_virtual_cmux(
        shape,
        &endpoints.1,
        &endpoints.2,
        &base,
        &proof.input_acc_values,
        &proof.sum_product_values,
    )?;
    let mut input = Vec::with_capacity(1);
    input.push(proof.input_acc_values.clone());
    let mut sums = Vec::with_capacity(2);
    sums.push(proof.sum_product_values[0].clone());
    sums.push(proof.sum_product_values[1].clone());
    let mut output = Vec::with_capacity(1);
    output.push(sums);
    Ok(((states, input), (products, output), base))
}

/// Verify Virtual-CMux accumulator round continuity & endpoints (`Protocol-16`), returning deferred claims
/// for `ac[0]` (`r + 4` queries) and `co[2d]` (`2` queries) plus `base`.
pub fn verify_virtual_cmux_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: [CanonicalVerifierOracle<'_, H::Output, P>; 2],
    proof: &VirtualCmuxProof<F>,
) -> Result<VirtualCmuxDeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let endpoints = cmux_public::<F, H, P>(&sources, initial, final_acc);
    let base =
        bind_virtual_cmux_backend::<F, H, P>(trans, shape, &endpoints.1, &endpoints.2, &sources)?;
    let claims = accepted_cmux::<F, H, P>(shape, &endpoints, base, proof, &sources)?;
    trans.append_message(
        b"virtual-cmux accumulator terminal values v16",
        &(&proof.input_acc_values, &proof.sum_product_values),
    );
    Ok(claims)
}

/// Prove all 7 accumulator linkage sources WITHOUT executing the PCS opening yet.
pub fn prove_deferred_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<(BatchedCanonicalProof<F, ()>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use rayon::prelude::*;
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    let (base, queries) =
        bind_queries_backend::<F, H, P>(trans, shape, &initial, &final_acc, &public)?;
    for (source, table) in public.iter().zip(&tables) {
        table.validate().map_err(convert)?;
        if table.width() != source.parameters.width()
            || table.num_vars() != source.parameters.num_vars()
        {
            return Err(error("private source shape"));
        }
    }
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_refs: Vec<&[MatrixPair<F>]> = unique_queries.iter().map(Vec::as_slice).collect();
    let per_source_vals: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .into_par_iter()
        .map(|s| {
            PackedTable::evaluate_many_slices(
                tables[s].num_vars(),
                tables[s].width(),
                tables[s].values(),
                &q_refs,
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut values_per_root = Vec::with_capacity(SOURCES);
    for (s, vals) in per_source_vals.into_iter().enumerate() {
        let norm: Vec<_> = vals
            .into_iter()
            .map(|v| public[s].parameters.normalize_values(v))
            .collect();
        values_per_root.push(norm);
    }
    let checked_values: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .map(|s| {
            mapping[s]
                .iter()
                .map(|&qi| values_per_root[s][qi].clone())
                .collect()
        })
        .collect();
    check(shape, &initial, &final_acc, &base, &checked_values)?;
    Ok((
        BatchedCanonicalProof {
            values_per_root: values_per_root.clone(),
            opening: (),
        },
        (unique_queries, values_per_root),
    ))
}

/// Verify accumulator linkage equations and return `(unique_queries, values_per_root)`
/// for deferred PCS opening.
pub fn verify_deferred_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &BatchedCanonicalProof<F, ()>,
) -> Result<DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    let (base, queries) =
        bind_queries_backend::<F, H, P>(trans, shape, &initial, &final_acc, sources)?;
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_count = unique_queries.len();
    if proof.values_per_root.len() != SOURCES
        || proof
            .values_per_root
            .iter()
            .any(|v| v.len() != q_count || v.iter().any(|x| x.len() != pp0.width()))
    {
        return Err(error("batched accumulator proof counts or widths"));
    }
    for (s, values) in sources.iter().zip(&proof.values_per_root) {
        for value in values {
            s.parameters.validate_values(value).map_err(convert)?;
        }
    }
    let checked_values: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .map(|s| {
            mapping[s]
                .iter()
                .map(|&qi| proof.values_per_root[s][qi].clone())
                .collect()
        })
        .collect();
    check(shape, &initial, &final_acc, &base, &checked_values)?;
    Ok((unique_queries, proof.values_per_root.clone()))
}
/// Accumulator linkage proof with a **hidden** committed `final_accumulator` handoff
/// (`Protocol-14` ZK): never puts the 2048-element intermediate RLWE ciphertext on the wire;
/// instead binds its Role-2 hiding commitment root and passes the two random-point evaluations
/// `[eval(a_final, base[..c]), eval(b_final, base[..c])]` to be authenticated in `role2_opening`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HiddenFinalProof<F, M> {
    /// Claimed evaluations `[eval(a_final, base[..c]), eval(b_final, base[..c])]` (`2` width-`w` vectors).
    pub final_acc_evals: [Vec<F>; 2],
    /// Per-source responses on the deduplicated union of accumulator queries (`[7][Q_union][width]`).
    pub values_per_root: Vec<Vec<Vec<F>>>,
    /// Single multi-root opening across all 7 canonical sources.
    pub opening: M,
}

/// Prove all 7 accumulator linkage sources with a hidden committed `final_accumulator` handoff.
/// Returns `(proof, deferred_role0_claims, base_coeff_query)` where `base_coeff_query = base[..c]`
/// is passed to Key Switching to authenticate `final_acc_evals` against the Role-2 commitment.
pub fn prove_deferred_hidden_final_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    final_acc_root: &pcs::matrix_weighted::Commitment<H::Output>,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<(HiddenFinalProof<F, ()>, DeferredClaims<F>, Vec<MatrixPair<F>>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use rayon::prelude::*;
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    if final_acc.len() != 2 * shape.polynomial_size {
        return Err(error("hidden final accumulator length mismatch"));
    }
    let (base, queries) = bind_queries_hidden_final_backend::<F, H, P>(
        trans,
        shape,
        &initial,
        final_acc_root,
        &public,
    )?;
    for (source, table) in public.iter().zip(&tables) {
        table.validate().map_err(convert)?;
        if table.width() != source.parameters.width()
            || table.num_vars() != source.parameters.num_vars()
        {
            return Err(error("private source shape"));
        }
    }
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_refs: Vec<&[MatrixPair<F>]> = unique_queries.iter().map(Vec::as_slice).collect();
    let per_source_vals: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .into_par_iter()
        .map(|s| {
            PackedTable::evaluate_many_slices(
                tables[s].num_vars(),
                tables[s].width(),
                tables[s].values(),
                &q_refs,
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut values_per_root = Vec::with_capacity(SOURCES);
    for (s, vals) in per_source_vals.into_iter().enumerate() {
        let norm: Vec<_> = vals
            .into_iter()
            .map(|v| public[s].parameters.normalize_values(v))
            .collect();
        values_per_root.push(norm);
    }
    let checked_values: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .map(|s| {
            mapping[s]
                .iter()
                .map(|&qi| values_per_root[s][qi].clone())
                .collect()
        })
        .collect();
    let end_vec = coefficient_values(shape, pp0.width(), &base, &final_acc)?;
    let final_acc_evals = [
        pp0.normalize_values(end_vec[0].clone()),
        pp0.normalize_values(end_vec[1].clone()),
    ];
    check_with_end_evals(shape, &initial, &final_acc_evals, &base, &checked_values)?;
    trans.append_message(
        b"accumulator hidden-final terminal evals v1",
        &(&final_acc_evals, &values_per_root),
    );
    let c = shape.coefficient_variables(pp0.width())?;
    let base_coeff_query = base[..c].to_vec();
    Ok((
        HiddenFinalProof {
            final_acc_evals,
            values_per_root: values_per_root.clone(),
            opening: (),
        },
        (unique_queries, values_per_root),
        base_coeff_query,
    ))
}

/// Verify accumulator linkage equations with a hidden committed `final_accumulator` handoff.
/// Returns `(deferred_role0_claims, base_coeff_query)` for Role-0 and Role-2 verification.
pub fn verify_deferred_hidden_final_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc_root: &pcs::matrix_weighted::Commitment<H::Output>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &HiddenFinalProof<F, ()>,
) -> Result<(DeferredClaims<F>, Vec<MatrixPair<F>>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let (base, queries) = bind_queries_hidden_final_backend::<F, H, P>(
        trans,
        shape,
        &initial,
        final_acc_root,
        sources,
    )?;
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_count = unique_queries.len();
    if proof.values_per_root.len() != SOURCES
        || proof
            .values_per_root
            .iter()
            .any(|v| v.len() != q_count || v.iter().any(|x| x.len() != pp0.width()))
        || proof.final_acc_evals[0].len() != pp0.width()
        || proof.final_acc_evals[1].len() != pp0.width()
    {
        return Err(error("hidden-final accumulator proof counts or widths"));
    }
    for eval in &proof.final_acc_evals {
        pp0.validate_values(eval).map_err(convert)?;
    }
    for (s, values) in sources.iter().zip(&proof.values_per_root) {
        for value in values {
            s.parameters.validate_values(value).map_err(convert)?;
        }
    }
    let checked_values: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .map(|s| {
            mapping[s]
                .iter()
                .map(|&qi| proof.values_per_root[s][qi].clone())
                .collect()
        })
        .collect();
    check_with_end_evals(shape, &initial, &proof.final_acc_evals, &base, &checked_values)?;
    trans.append_message(
        b"accumulator hidden-final terminal evals v1",
        &(&proof.final_acc_evals, &proof.values_per_root),
    );
    let c = shape.coefficient_variables(pp0.width())?;
    Ok(((unique_queries, proof.values_per_root.clone()), base[..c].to_vec()))
}

fn emit_hvzk_end_eval_equations<F, EF>(
    shape: &Shape,
    initial: &[F],
    end_slots: &[crate::zk_aux::BaseOtpSlot<F>; 2],
    base: &[MatrixPair<F>],
    checked_slots: &[Vec<&crate::zk_aux::BaseOtpSlot<F>>],
    push_eq: &mut dyn FnMut(crate::zk_aux::AuxExpr<EF>),
) -> Result<(), Error>
where
    F: PrimeField,
    EF: algebra::AbstractExtensionField<F>,
{
    use crate::zk_aux::AuxExpr;
    let width = checked_slots[INPUT_ACC][0].masked.len();
    let init = coefficient_values(shape, width, base, initial)?;
    let identity = Matrix::identity(width).map_err(convert)?;
    let expected_initial = mix_halves(base, &init, &identity)?;
    let correction_initial = mix_halves(
        base,
        &init,
        &row_weight(shape, width, base, shape.padded_rounds - 1)?,
    )?;
    let half = base.last().ok_or_else(|| error("half query missing"))?;
    // `expected_final = half.zero * end[0] + half.one * end[1]`
    let exp_m0 = half.zero.values();
    let exp_m1 = half.one.values();
    // `correction_final = (half.zero * rw) * end[0] + (half.one * rw) * end[1]`
    let rw_final = row_weight(shape, width, base, shape.rounds - 1)?;
    let corr_m0 = half.zero.mul(&rw_final).map_err(convert)?;
    let corr_m1 = half.one.mul(&rw_final).map_err(convert)?;
    let corr_m0_vals = corr_m0.values();
    let corr_m1_vals = corr_m1.values();

    for lane in 0..width {
        // 1. EXTERNAL_INPUT[0] - MONOMIAL_PRODUCT[0] + INPUT_ACC[0] == 0
        let mut e1 = AuxExpr::zero();
        e1.add_unmasked_base(
            EF::one(),
            checked_slots[EXTERNAL_INPUT][0].masked[lane],
            checked_slots[EXTERNAL_INPUT][0].offset + lane,
        );
        e1.add_unmasked_base(
            -EF::one(),
            checked_slots[MONOMIAL_PRODUCT][0].masked[lane],
            checked_slots[MONOMIAL_PRODUCT][0].offset + lane,
        );
        e1.add_unmasked_base(
            EF::one(),
            checked_slots[INPUT_ACC][0].masked[lane],
            checked_slots[INPUT_ACC][0].offset + lane,
        );
        push_eq(e1);

        // 2. OUTPUT_ACC[0] - INPUT_ACC[0] - SUM_PRODUCT[0] == 0
        let mut e2 = AuxExpr::zero();
        e2.add_unmasked_base(
            EF::one(),
            checked_slots[OUTPUT_ACC][0].masked[lane],
            checked_slots[OUTPUT_ACC][0].offset + lane,
        );
        e2.add_unmasked_base(
            -EF::one(),
            checked_slots[INPUT_ACC][0].masked[lane],
            checked_slots[INPUT_ACC][0].offset + lane,
        );
        e2.add_unmasked_base(
            -EF::one(),
            checked_slots[SUM_PRODUCT][0].masked[lane],
            checked_slots[SUM_PRODUCT][0].offset + lane,
        );
        push_eq(e2);

        // 3. EXTERNAL_INPUT[1] - DECOMPOSITION_A[0] == 0
        let mut e3 = AuxExpr::zero();
        e3.add_unmasked_base(
            EF::one(),
            checked_slots[EXTERNAL_INPUT][1].masked[lane],
            checked_slots[EXTERNAL_INPUT][1].offset + lane,
        );
        e3.add_unmasked_base(
            -EF::one(),
            checked_slots[DECOMPOSITION_A][0].masked[lane],
            checked_slots[DECOMPOSITION_A][0].offset + lane,
        );
        push_eq(e3);

        // 4. EXTERNAL_INPUT[2] - DECOMPOSITION_B[0] == 0
        let mut e4 = AuxExpr::zero();
        e4.add_unmasked_base(
            EF::one(),
            checked_slots[EXTERNAL_INPUT][2].masked[lane],
            checked_slots[EXTERNAL_INPUT][2].offset + lane,
        );
        e4.add_unmasked_base(
            -EF::one(),
            checked_slots[DECOMPOSITION_B][0].masked[lane],
            checked_slots[DECOMPOSITION_B][0].offset + lane,
        );
        push_eq(e4);

        // 5. INPUT_ACC[1] - expected_initial == 0
        let mut e5 = AuxExpr::constant(-EF::from_base(expected_initial[lane]));
        e5.add_unmasked_base(
            EF::one(),
            checked_slots[INPUT_ACC][1].masked[lane],
            checked_slots[INPUT_ACC][1].offset + lane,
        );
        push_eq(e5);

        // 6. OUTPUT_ACC[1] - expected_final(end[0], end[1]) == 0
        let mut e6 = AuxExpr::zero();
        e6.add_unmasked_base(
            EF::one(),
            checked_slots[OUTPUT_ACC][1].masked[lane],
            checked_slots[OUTPUT_ACC][1].offset + lane,
        );
        for col in 0..width {
            e6.add_unmasked_base(
                -EF::from_base(exp_m0[lane * width + col]),
                end_slots[0].masked[col],
                end_slots[0].offset + col,
            );
            e6.add_unmasked_base(
                -EF::from_base(exp_m1[lane * width + col]),
                end_slots[1].masked[col],
                end_slots[1].offset + col,
            );
        }
        push_eq(e6);

        // 7. sum_{t>=2} INPUT_ACC[t] - OUTPUT_ACC[0] - correction_initial + correction_final == 0
        let mut e7 = AuxExpr::constant(-EF::from_base(correction_initial[lane]));
        for slot in &checked_slots[INPUT_ACC][2..] {
            e7.add_unmasked_base(EF::one(), slot.masked[lane], slot.offset + lane);
        }
        e7.add_unmasked_base(
            -EF::one(),
            checked_slots[OUTPUT_ACC][0].masked[lane],
            checked_slots[OUTPUT_ACC][0].offset + lane,
        );
        for col in 0..width {
            e7.add_unmasked_base(
                EF::from_base(corr_m0_vals[lane * width + col]),
                end_slots[0].masked[col],
                end_slots[0].offset + col,
            );
            e7.add_unmasked_base(
                EF::from_base(corr_m1_vals[lane * width + col]),
                end_slots[1].masked[col],
                end_slots[1].offset + col,
            );
        }
        push_eq(e7);
    }
    Ok(())
}

/// Prove all 7 accumulator linkage sources with hidden committed `final_accumulator` AND
/// full-transcript HVZK (`z_IP = 0`) OTP-blinded evaluations via `AuxZkProver`.
/// Returns `(proof, blinded_role0_claims, base_coeff_query, real_final_acc_evals, final_acc_otp_offsets)`.
#[allow(clippy::type_complexity)]
pub fn prove_deferred_hidden_final_hvzk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    final_acc_root: &pcs::matrix_weighted::Commitment<H::Output>,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
) -> Result<
    (
        HiddenFinalProof<F, ()>,
        crate::packed_relation::ProverBlindedDeferredClaims<F>,
        Vec<MatrixPair<F>>,
        [Vec<F>; 2],
        [usize; 2],
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use rayon::prelude::*;
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let final_acc = pp0.normalize_values(final_acc.to_vec());
    if final_acc.len() != 2 * shape.polynomial_size {
        return Err(error("hidden final accumulator length mismatch"));
    }
    let (base, queries) = bind_queries_hidden_final_backend::<F, H, P>(
        trans,
        shape,
        &initial,
        final_acc_root,
        &public,
    )?;
    for (source, table) in public.iter().zip(&tables) {
        table.validate().map_err(convert)?;
        if table.width() != source.parameters.width()
            || table.num_vars() != source.parameters.num_vars()
        {
            return Err(error("private source shape"));
        }
    }
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_refs: Vec<&[MatrixPair<F>]> = unique_queries.iter().map(Vec::as_slice).collect();
    let per_source_vals: Vec<Vec<Vec<F>>> = (0..SOURCES)
        .into_par_iter()
        .map(|s| {
            PackedTable::evaluate_many_slices(
                tables[s].num_vars(),
                tables[s].width(),
                tables[s].values(),
                &q_refs,
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut values_per_root = Vec::with_capacity(SOURCES);
    for (s, vals) in per_source_vals.into_iter().enumerate() {
        let norm: Vec<_> = vals
            .into_iter()
            .map(|v| public[s].parameters.normalize_values(v))
            .collect();
        values_per_root.push(norm);
    }
    let end_vec = coefficient_values(shape, pp0.width(), &base, &final_acc)?;
    let real_final_acc_evals = [
        pp0.normalize_values(end_vec[0].clone()),
        pp0.normalize_values(end_vec[1].clone()),
    ];

    let end_slots = [
        aux.blind_base_vec(&real_final_acc_evals[0]).map_err(convert)?,
        aux.blind_base_vec(&real_final_acc_evals[1]).map_err(convert)?,
    ];
    let mut slots_per_root = Vec::with_capacity(SOURCES);
    for vals in &values_per_root {
        let mut row_slots = Vec::with_capacity(vals.len());
        for v in vals {
            row_slots.push(aux.blind_base_vec(v).map_err(convert)?);
        }
        slots_per_root.push(row_slots);
    }

    let masked_final_acc_evals = [end_slots[0].masked.clone(), end_slots[1].masked.clone()];
    let masked_values_per_root: Vec<Vec<Vec<F>>> = slots_per_root
        .iter()
        .map(|rs| rs.iter().map(|s| s.masked.clone()).collect())
        .collect();
    let otp_offsets_per_root: Vec<Vec<usize>> = slots_per_root
        .iter()
        .map(|rs| rs.iter().map(|s| s.offset).collect())
        .collect();
    trans.append_message(
        b"accumulator hidden-final hvzk terminal evals v1",
        &(&masked_final_acc_evals, &masked_values_per_root),
    );

    let checked_slots: Vec<Vec<&crate::zk_aux::BaseOtpSlot<F>>> = (0..SOURCES)
        .map(|s| mapping[s].iter().map(|&qi| &slots_per_root[s][qi]).collect())
        .collect();
    emit_hvzk_end_eval_equations::<F, EF>(
        shape,
        &initial,
        &end_slots,
        &base,
        &checked_slots,
        &mut |eq| aux.add_zero_eq(eq),
    )?;

    let c = shape.coefficient_variables(pp0.width())?;
    let base_coeff_query = base[..c].to_vec();
    let final_acc_otp_offsets = [end_slots[0].offset, end_slots[1].offset];
    Ok((
        HiddenFinalProof {
            final_acc_evals: masked_final_acc_evals,
            values_per_root: masked_values_per_root.clone(),
            opening: (),
        },
        (
            unique_queries,
            values_per_root,
            masked_values_per_root,
            otp_offsets_per_root,
        ),
        base_coeff_query,
        real_final_acc_evals,
        final_acc_otp_offsets,
    ))
}

/// Verify all 7 accumulator linkage sources with hidden committed `final_accumulator` AND
/// full-transcript HVZK (`z_IP = 0`) OTP-blinded evaluations via `AuxZkVerifier`.
/// Returns `(blinded_role0_claims, base_coeff_query, final_acc_otp_offsets)`.
#[allow(clippy::type_complexity)]
pub fn verify_deferred_hidden_final_hvzk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc_root: &pcs::matrix_weighted::Commitment<H::Output>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &HiddenFinalProof<F, ()>,
) -> Result<
    (
        crate::packed_relation::VerifierBlindedDeferredClaims<F>,
        Vec<MatrixPair<F>>,
        [usize; 2],
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES {
        return Err(error("source count"));
    }
    let pp0 = sources[0].parameters;
    let initial = pp0.normalize_values(initial.to_vec());
    let (base, queries) = bind_queries_hidden_final_backend::<F, H, P>(
        trans,
        shape,
        &initial,
        final_acc_root,
        sources,
    )?;
    let (unique_queries, mapping) = deduplicated_queries(&queries);
    let q_count = unique_queries.len();
    if proof.values_per_root.len() != SOURCES
        || proof
            .values_per_root
            .iter()
            .any(|v| v.len() != q_count || v.iter().any(|x| x.len() != pp0.width()))
        || proof.final_acc_evals[0].len() != pp0.width()
        || proof.final_acc_evals[1].len() != pp0.width()
    {
        return Err(error("hidden-final accumulator proof counts or widths"));
    }
    for eval in &proof.final_acc_evals {
        pp0.validate_values(eval).map_err(convert)?;
    }
    for (s, values) in sources.iter().zip(&proof.values_per_root) {
        for value in values {
            s.parameters.validate_values(value).map_err(convert)?;
        }
    }

    let end_slots = [
        aux.register_blinded_base_vec(proof.final_acc_evals[0].clone())
            .map_err(convert)?,
        aux.register_blinded_base_vec(proof.final_acc_evals[1].clone())
            .map_err(convert)?,
    ];
    let mut slots_per_root = Vec::with_capacity(SOURCES);
    for vals in &proof.values_per_root {
        let mut row_slots = Vec::with_capacity(vals.len());
        for v in vals {
            row_slots.push(aux.register_blinded_base_vec(v.clone()).map_err(convert)?);
        }
        slots_per_root.push(row_slots);
    }
    trans.append_message(
        b"accumulator hidden-final hvzk terminal evals v1",
        &(&proof.final_acc_evals, &proof.values_per_root),
    );

    let checked_slots: Vec<Vec<&crate::zk_aux::BaseOtpSlot<F>>> = (0..SOURCES)
        .map(|s| mapping[s].iter().map(|&qi| &slots_per_root[s][qi]).collect())
        .collect();
    emit_hvzk_end_eval_equations::<F, EF>(
        shape,
        &initial,
        &end_slots,
        &base,
        &checked_slots,
        &mut |eq| aux.add_zero_eq(eq),
    )?;

    let otp_offsets_per_root: Vec<Vec<usize>> = slots_per_root
        .iter()
        .map(|rs| rs.iter().map(|s| s.offset).collect())
        .collect();
    let c = shape.coefficient_variables(pp0.width())?;
    Ok((
        (unique_queries, proof.values_per_root.clone(), otp_offsets_per_root),
        base[..c].to_vec(),
        [end_slots[0].offset, end_slots[1].offset],
    ))
}

#[cfg(test)]
fn bind_queries<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[VerifierOracle<'_, H::Output, C>],
) -> Result<(Vec<MatrixPair<F>>, Vec<Vec<Vec<MatrixPair<F>>>>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    bind_queries_backend::<F, H, Parameters<C>>(trans, shape, initial, final_acc, sources)
}
fn bind_queries_backend<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
) -> Result<(Vec<MatrixPair<F>>, Vec<Vec<Vec<MatrixPair<F>>>>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES
        || initial.len() != 2 * shape.polynomial_size
        || final_acc.len() != initial.len()
    {
        return Err(error("source count or public endpoint lengths"));
    }
    let pp = sources[0].parameters;
    shape.validate_dimensions(pp.num_vars(), pp.width())?;
    if sources
        .iter()
        .any(|s| s.parameters.width() != pp.width() || s.parameters.num_vars() != pp.num_vars())
    {
        return Err(error("incompatible canonical source dimensions"));
    }
    let p: u128 = F::MODULUS_VALUE.to_string().parse().map_err(convert)?;
    if 2 * pp.width() as u128 >= p {
        return Err(error("field too small for lane interpolation"));
    }
    let contexts = sources
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    trans.append_message(
        P::ACCUMULATOR_DOMAIN,
        &(shape, initial, final_acc, contexts),
    );
    let base = (0..pp.num_vars())
        .map(|_| {
            challenge_pair(
                &trans.get_vec_challenge(b"accumulator independent lane challenges", pp.width()),
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let queries = queries(shape, pp.width(), &base)?;
    Ok((base, queries))
}

fn bind_queries_hidden_final_backend<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &Shape,
    initial: &[F],
    final_acc_root: &pcs::matrix_weighted::Commitment<H::Output>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
) -> Result<(Vec<MatrixPair<F>>, Vec<Vec<Vec<MatrixPair<F>>>>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.len() != SOURCES || initial.len() != 2 * shape.polynomial_size {
        return Err(error("source count or public initial length"));
    }
    let pp = sources[0].parameters;
    shape.validate_dimensions(pp.num_vars(), pp.width())?;
    if sources
        .iter()
        .any(|s| s.parameters.width() != pp.width() || s.parameters.num_vars() != pp.num_vars())
    {
        return Err(error("incompatible canonical source dimensions"));
    }
    let p: u128 = F::MODULUS_VALUE.to_string().parse().map_err(convert)?;
    if 2 * pp.width() as u128 >= p {
        return Err(error("field too small for lane interpolation"));
    }
    let contexts = sources
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    trans.append_message(
        b"HasteBoots hidden-final accumulator v1",
        &(P::ACCUMULATOR_DOMAIN, shape, initial, final_acc_root, contexts),
    );
    let base = (0..pp.num_vars())
        .map(|_| {
            challenge_pair(
                &trans.get_vec_challenge(b"accumulator independent lane challenges", pp.width()),
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let queries = queries(shape, pp.width(), &base)?;
    Ok((base, queries))
}
fn queries<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
) -> Result<Vec<Vec<Vec<MatrixPair<F>>>>, Error> {
    let mut result = vec![vec![base.to_vec()]; SOURCES];
    result[INPUT_ACC].push(select_row(shape, width, base, 0)?);
    result[INPUT_ACC].extend(shift_queries(shape, width, base)?);
    result[OUTPUT_ACC].push(select_row(shape, width, base, shape.rounds - 1)?);
    for half in 0..2 {
        let mut query = base.to_vec();
        let last = query
            .last_mut()
            .ok_or_else(|| error("missing half variable"))?;
        let sum = matrix_add(&last.zero, &last.one)?;
        *last = if half == 0 {
            MatrixPair {
                zero: sum,
                one: zero(width)?,
            }
        } else {
            MatrixPair {
                zero: zero(width)?,
                one: sum,
            }
        };
        result[EXTERNAL_INPUT].push(query);
    }
    Ok(result)
}
fn select_row<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
    mut row: usize,
) -> Result<Vec<MatrixPair<F>>, Error> {
    let c = shape.coefficient_variables(width)?;
    let mut query = base.to_vec();
    let mut bit = 0;
    let r = shape.row_variables();
    loop {
        if bit == r {
            return Ok(query);
        }
        query[c + bit] = selector(width, row & 1, Matrix::identity(width).map_err(convert)?)?;
        row >>= 1;
        bit += 1;
    }
}

fn shift_queries<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
) -> Result<Vec<Vec<MatrixPair<F>>>, Error> {
    append_shifts(
        shape,
        width,
        base,
        Vec::with_capacity(shape.row_variables() + 1),
    )
}

// r=t+1 mod M. For r!=0 choose its first set bit j: t has low j
// ones and bit j zero. A disjoint branch keeps the ordered low weight in
// matrix C_j; r=0 is the wrap branch. No matrices are commuted.
fn append_shifts<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
    mut result: Vec<Vec<MatrixPair<F>>>,
) -> Result<Vec<Vec<MatrixPair<F>>>, Error> {
    let c = shape.coefficient_variables(width)?;
    let r = shape.row_variables();
    if r == 0 {
        result.push(base.to_vec());
        return Ok(result);
    }
    let identity = Matrix::identity(width).map_err(convert)?;
    let (mut result, low) = carries(width, base, c, r, result, identity)?;
    let mut wrap = base.to_vec();
    wrap[c] = selector(width, 0, low)?;
    result.push(clear_bits(width, wrap, c, 1, r)?);
    Ok(result)
}

fn clear_bits<F: PrimeField>(
    width: usize,
    mut query: Vec<MatrixPair<F>>,
    c: usize,
    mut i: usize,
    stop: usize,
) -> Result<Vec<MatrixPair<F>>, Error> {
    while i < stop {
        query[c + i] = selector(width, 0, Matrix::identity(width).map_err(convert)?)?;
        i += 1;
    }
    Ok(query)
}

fn carries<F: PrimeField>(
    width: usize,
    base: &[MatrixPair<F>],
    c: usize,
    r: usize,
    mut result: Vec<Vec<MatrixPair<F>>>,
    mut low: Matrix<F>,
) -> Result<(Vec<Vec<MatrixPair<F>>>, Matrix<F>), Error> {
    let mut j = 0;
    while j < r {
        let mut query = clear_bits(width, base.to_vec(), c, 0, j)?;
        query[c + j] = selector(width, 1, base[c + j].zero.mul(&low).map_err(convert)?)?;
        result.push(query);
        low = base[c + j].one.mul(&low).map_err(convert)?;
        j += 1;
    }
    Ok((result, low))
}

fn selector<F: PrimeField>(
    width: usize,
    bit: usize,
    matrix: Matrix<F>,
) -> Result<MatrixPair<F>, Error> {
    Ok(if bit == 0 {
        MatrixPair {
            zero: matrix,
            one: zero(width)?,
        }
    } else {
        MatrixPair {
            zero: zero(width)?,
            one: matrix,
        }
    })
}
fn zero<F: PrimeField>(width: usize) -> Result<Matrix<F>, Error> {
    Matrix::diagonal(width, F::zero()).map_err(convert)
}

fn matrix_add<F: PrimeField>(a: &Matrix<F>, b: &Matrix<F>) -> Result<Matrix<F>, Error> {
    Matrix::new(
        a.width(),
        a.values()
            .iter()
            .zip(b.values())
            .map(|(&a, &b)| a + b)
            .collect(),
    )
    .map_err(convert)
}
fn evaluate_many<F: PrimeField>(
    table: &PackedTable<F>,
    queries: &[Vec<MatrixPair<F>>],
) -> Result<Vec<Vec<F>>, Error> {
    let mut common = table.num_vars();
    for query in &queries[1..] {
        common = common.min(
            queries[0]
                .iter()
                .zip(query)
                .take_while(|(a, b)| a == b)
                .count(),
        );
    }
    let mut prefix = table.clone();
    for pair in &queries[0][..common] {
        prefix.fold_in_place(pair).map_err(convert)?;
    }
    queries
        .iter()
        .map(|q| prefix.evaluate(&q[common..]).map_err(convert))
        .collect()
}
fn coefficient_values<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
    endpoint: &[F],
) -> Result<Vec<Vec<F>>, Error> {
    let c = shape.coefficient_variables(width)?;
    endpoint
        .chunks_exact(shape.polynomial_size)
        .map(|half| {
            PackedTable::new(c, width, half.to_vec())
                .map_err(convert)?
                .evaluate(&base[..c])
                .map_err(convert)
        })
        .collect()
}
fn mix_halves<F: PrimeField>(
    base: &[MatrixPair<F>],
    halves: &[Vec<F>],
    weight: &Matrix<F>,
) -> Result<Vec<F>, Error> {
    let k = weight.width();
    let mut a = vec![F::zero(); k];
    let mut b = a.clone();
    weight.add_mul(&halves[0], &mut a);
    weight.add_mul(&halves[1], &mut b);
    let mut result = vec![F::zero(); k];
    let half = base.last().ok_or_else(|| error("half query missing"))?;
    half.zero.add_mul(&a, &mut result);
    half.one.add_mul(&b, &mut result);
    Ok(result)
}
fn row_weight<F: PrimeField>(
    shape: &Shape,
    width: usize,
    base: &[MatrixPair<F>],
    mut row: usize,
) -> Result<Matrix<F>, Error> {
    let c = shape.coefficient_variables(width)?;
    let mut weight = Matrix::identity(width).map_err(convert)?;
    let mut bit = 0;
    let r = shape.row_variables();
    loop {
        if bit == r {
            return Ok(weight);
        }
        let pair = &base[c + bit];
        weight = if row & 1 == 0 {
            pair.zero.mul(&weight)
        } else {
            pair.one.mul(&weight)
        }
        .map_err(convert)?;
        row >>= 1;
        bit += 1;
    }
}
fn check<F: PrimeField>(
    shape: &Shape,
    initial: &[F],
    final_acc: &[F],
    base: &[MatrixPair<F>],
    values: &[Vec<Vec<F>>],
) -> Result<(), Error> {
    let width = values[INPUT_ACC][0].len();
    let end = coefficient_values(shape, width, base, final_acc)?;
    check_with_end_evals(shape, initial, &end, base, values)
}

fn check_with_end_evals<F: PrimeField>(
    shape: &Shape,
    initial: &[F],
    end: &[Vec<F>],
    base: &[MatrixPair<F>],
    values: &[Vec<Vec<F>>],
) -> Result<(), Error> {
    let width = values[INPUT_ACC][0].len();
    let init = coefficient_values(shape, width, base, initial)?;
    let identity = Matrix::identity(width).map_err(convert)?;
    let expected_initial = mix_halves(base, &init, &identity)?;
    let expected_final = mix_halves(base, &end, &identity)?;
    let correction_initial = mix_halves(
        base,
        &init,
        &row_weight(shape, width, base, shape.padded_rounds - 1)?,
    )?;
    let correction_final = mix_halves(
        base,
        &end,
        &row_weight(shape, width, base, shape.rounds - 1)?,
    )?;
    for lane in 0..width {
        if values[EXTERNAL_INPUT][0][lane]
            != values[MONOMIAL_PRODUCT][0][lane] - values[INPUT_ACC][0][lane]
            || values[OUTPUT_ACC][0][lane]
                != values[INPUT_ACC][0][lane] + values[SUM_PRODUCT][0][lane]
            || values[EXTERNAL_INPUT][1][lane] != values[DECOMPOSITION_A][0][lane]
            || values[EXTERNAL_INPUT][2][lane] != values[DECOMPOSITION_B][0][lane]
            || values[INPUT_ACC][1][lane] != expected_initial[lane]
            || values[OUTPUT_ACC][1][lane] != expected_final[lane]
        {
            return Err(error(
                "false arithmetic, duplicated-half or endpoint identity",
            ));
        }
        let shifted = values[INPUT_ACC][2..]
            .iter()
            .fold(F::zero(), |s, v| s + v[lane]);
        if shifted - values[OUTPUT_ACC][0][lane]
            != correction_initial[lane] - correction_final[lane]
        {
            return Err(error("false accumulator round continuity"));
        }
    }
    Ok(())
}
/// Extract only the four new finalized coefficient tables in INPUT_ACC..OUTPUT_ACC order.
/// Reuse the existing sum-product and decomposition roots as sources 4..6.
pub fn from_native<F: PrimeField>(
    width: usize,
    trace: &trace::BlindRotationTrace<F>,
) -> Result<Vec<PackedTable<F>>, Error> {
    let acc = &trace.acc_trace;
    let half = acc.input_acc.poly.0.len();
    if !half.is_power_of_two()
        || [
            &acc.input_acc.poly,
            &acc.monomial_times_acc.poly,
            &acc.external_product_input.poly,
            &acc.output_acc.poly,
        ]
        .iter()
        .any(|v| v.0.len() != half || v.1.len() != half)
    {
        return Err(error("native tables must have equal finalized halves"));
    }
    let columns: Vec<Vec<F>> = [
        &acc.input_acc.poly,
        &acc.monomial_times_acc.poly,
        &acc.external_product_input.poly,
        &acc.output_acc.poly,
    ]
    .iter()
    .map(|v| v.0.iter().chain(&v.1).copied().collect())
    .collect();
    crate::packed_relation::pack_rows(
        width,
        &columns.iter().map(Vec::as_slice).collect::<Vec<_>>(),
    )
    .map_err(convert)
}
fn error(s: &str) -> Error {
    Error(s.into())
}
fn convert(e: impl std::fmt::Display) -> Error {
    Error(e.to_string())
}

#[cfg(test)]
mod mapping_tests {
    use super::*;
    use algebra::{BabyBear, Goldilocks};
    fn check_maps<F: PrimeField + From<usize>>() {
        for (n, k, rounds) in [(1usize, 1usize, 1usize), (8, 4, 3), (32, 8, 4), (16, 4, 5)] {
            let shape = Shape::new(n, rounds).unwrap();
            let rows = shape.padded_rounds;
            let vars = shape.coefficient_variables(k).unwrap() + shape.row_variables() + 1;
            let values: Vec<_> = (0..2 * n * rows).map(|i| F::from(i * 7 + 3)).collect();
            let table = PackedTable::new(vars, k, values.clone()).unwrap();
            let base: Vec<_> = (0..vars)
                .map(|i| MatrixPair {
                    zero: Matrix::new(k, (0..k * k).map(|j| F::from(i * 17 + j * 3 + 1)).collect())
                        .unwrap(),
                    one: Matrix::new(
                        k,
                        (0..k * k).map(|j| F::from(i * 13 + j * 7 + 23)).collect(),
                    )
                    .unwrap(),
                })
                .collect();
            let mut shifted = Vec::new();
            for half in 0..2 {
                for row in 0..rows {
                    shifted.extend_from_slice(
                        &values[(half * rows + (row + 1) % rows) * n
                            ..(half * rows + (row + 1) % rows + 1) * n],
                    );
                }
            }
            let shifted = PackedTable::new(vars, k, shifted).unwrap();
            let mut actual = vec![F::zero(); k];
            for query in shift_queries(&shape, k, &base).unwrap() {
                for (a, v) in actual.iter_mut().zip(table.evaluate(&query).unwrap()) {
                    *a += v;
                }
            }
            assert_eq!(actual, shifted.evaluate(&base).unwrap());
            let qs = queries(&shape, k, &base).unwrap();
            assert_eq!(
                qs.iter().map(Vec::len).collect::<Vec<_>>(),
                shape.opening_counts(k).unwrap()
            );
            let optimized = evaluate_many(&table, &qs[INPUT_ACC]).unwrap();
            for (value, query) in optimized.iter().zip(&qs[INPUT_ACC]) {
                assert_eq!(*value, table.evaluate(query).unwrap());
            }
            for half in 0..2 {
                let block = &values[half * rows * n..(half + 1) * rows * n];
                let duplicated =
                    PackedTable::new(vars, k, block.iter().chain(block).copied().collect())
                        .unwrap();
                assert_eq!(
                    table.evaluate(&qs[EXTERNAL_INPUT][half + 1]).unwrap(),
                    duplicated.evaluate(&base).unwrap()
                );
            }
            let initial: Vec<_> = (0..2 * n).map(|i| F::from(i * i + 5)).collect();
            let final_acc: Vec<_> = (0..2 * n).map(|i| F::from(i * 11 + 9)).collect();
            let mut correction = vec![F::zero(); 2 * rows * n];
            for half in 0..2 {
                for coef in 0..n {
                    correction[(half * rows + rows - 1) * n + coef] += initial[half * n + coef];
                    correction[(half * rows + rounds - 1) * n + coef] -= final_acc[half * n + coef];
                }
            }
            let correction = PackedTable::new(vars, k, correction).unwrap();
            let init = coefficient_values(&shape, k, &base, &initial).unwrap();
            let end = coefficient_values(&shape, k, &base, &final_acc).unwrap();
            let a = mix_halves(
                &base,
                &init,
                &row_weight(&shape, k, &base, rows - 1).unwrap(),
            )
            .unwrap();
            let b = mix_halves(
                &base,
                &end,
                &row_weight(&shape, k, &base, rounds - 1).unwrap(),
            )
            .unwrap();
            assert_eq!(
                correction.evaluate(&base).unwrap(),
                a.iter().zip(b).map(|(&a, b)| a - b).collect::<Vec<_>>()
            );
        }
    }
    #[test]
    fn query_maps_match_explicit_noncommuting_tables() {
        check_maps::<BabyBear>();
        check_maps::<Goldilocks>();
    }
}

#[cfg(test)]
mod binding_tests {
    use super::*;
    use algebra::BabyBear as F;
    use num_traits::{One, Zero};
    use pcs::{matrix_weighted::Parameters, utils::code::BlockReedSolomonCode};
    use sha2::Sha256;
    #[test]
    fn genuine_openings_under_requested_endpoints_do_not_bypass_equations() {
        let shape = Shape::new(2, 3).unwrap();
        let width = 2;
        let rows = 4;
        for broken_chain in [false, true] {
            let mut input = vec![F::zero(); 16];
            let mut output = input.clone();
            let mut sum = input.clone();
            for h in 0..2 {
                for r in 0..3 {
                    for c in 0..2 {
                        let at = (h * rows + r) * 2 + c;
                        input[at] = F::from(r);
                        output[at] = F::from(r + 1);
                        sum[at] = F::one();
                    }
                }
            }
            let mut monomial = input.clone();
            let mut initial = vec![F::zero(); 4];
            let final_acc = vec![F::from(3usize); 4];
            if broken_chain {
                input[2] += F::one();
                monomial[2] += F::one();
                output[2] += F::one();
            } else {
                initial[0] += F::one();
            } // Requested endpoint differs from actual source.
            let vectors = vec![
                input,
                monomial,
                vec![F::zero(); 16],
                output,
                sum,
                vec![F::zero(); 16],
                vec![F::zero(); 16],
            ];
            let tables: Vec<_> = vectors
                .into_iter()
                .map(|v| PackedTable::new(3, width, v).unwrap())
                .collect();
            let pp =
                Parameters::<BlockReedSolomonCode<F>>::balanced_block_rs(3, width, 32, 2).unwrap();
            let (commitments, states): (Vec<_>, Vec<_>) = tables
                .iter()
                .map(|t| pp.commit::<F, Sha256>(t).unwrap())
                .unzip();
            let oracles: Vec<_> = tables
                .iter()
                .zip(&commitments)
                .zip(&states)
                .map(|((table, commitment), state)| ProverOracle {
                    parameters: &pp,
                    table,
                    commitment,
                    state,
                })
                .collect();
            let public: Vec<_> = oracles.iter().map(|s| s.verifier()).collect();
            // A malicious prover uses the correct requested transcript prefix
            // and genuine openings of different data, bypassing only `check`.
            let mut prover = Transcript::new();
            let (_, queries) =
                bind_queries::<F, Sha256, _>(&mut prover, &shape, &initial, &final_acc, &public)
                    .unwrap();
            let values = oracles
                .iter()
                .zip(&queries)
                .map(|(s, q)| evaluate_many(s.table, q).unwrap())
                .collect::<Vec<_>>();
            let openings = oracles
                .iter()
                .zip(&queries)
                .zip(&values)
                .map(|((s, q), v)| {
                    pp.open_many::<F, Sha256>(&mut prover, s.commitment, s.state, q, v)
                        .unwrap()
                })
                .collect();
            let forged = Proof { values, openings };
            let mut verifier = Transcript::new();
            let (_, queries) =
                bind_queries::<F, Sha256, _>(&mut verifier, &shape, &initial, &final_acc, &public)
                    .unwrap();
            for ((s, q), (v, p)) in public
                .iter()
                .zip(&queries)
                .zip(forged.values.iter().zip(&forged.openings))
            {
                pp.verify_many::<F, Sha256>(&mut verifier, s.commitment, q, v, p)
                    .unwrap();
            }
            assert_eq!(
                prover.get_challenge(b"after"),
                verifier.get_challenge(b"after")
            );
            let error = verify::<F, Sha256, _>(
                &mut Transcript::new(),
                &shape,
                &initial,
                &final_acc,
                &public,
                &forged,
            )
            .unwrap_err();
            if broken_chain {
                assert!(error.0.contains("continuity"));
            } else {
                assert!(error.0.contains("endpoint"));
            }
        }
    }
}

#[cfg(test)]
mod canonical_tests;

#[cfg(test)]
mod cyclic_tests;

#[cfg(test)]
pub(crate) mod audit;
