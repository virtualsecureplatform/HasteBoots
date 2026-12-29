//! Authenticated packed vector relations. This is a component, not a PBS proof.
//!
//! The verifier supplies the public relation and trusted commitments. In a full
//! PBS protocol those commitments must also be linked to the other PBS stages.
//! This reference construction is non-hiding and has no end-to-end security claim.

use algebra::{PrimeField, matrix_weighted::PackedTable};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    matrix_weighted::{Commitment, Opening, Parameters, State, backend::CanonicalPcs},
    utils::{code::RowCode, hash::Hash},
};
use serde::{Deserialize, Serialize};
use std::time::{Duration, Instant};
use sumcheck::{
    packed::PackedShape,
    packed_zero::{self, ZeroProof},
};

/// Experimental shared PCS authentication of all relation factor values.
pub mod aggregate;
/// Shared-challenge independent relations with one joint PCS authentication.
pub mod batch;

/// Failure while packing rows, proving or verifying an authenticated relation.
#[derive(Debug, thiserror::Error)]
#[error("packed relation: {0}")]
pub struct Error(pub String);

/// Phase measurements for one honest packed relation proof.
#[derive(Default, Debug)]
pub struct ProverStatistics {
    /// Packed ZeroCheck, including its public equality factor.
    pub zero_check: Duration,
    /// Terminal evaluation of the original committed tables.
    pub terminal_evaluation: Duration,
    /// Matrix-weighted opening generation.
    pub openings: Duration,
}

/// Complete proof of one committed vector relation.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CanonicalRelationProof<F, P> {
    /// ZeroCheck proof, excluding the matrix-weighted commitment openings.
    pub zero: ZeroProof<F>,
    /// Claimed terminal vector for every committed factor.
    pub values: Vec<Vec<F>>,
    /// Authentication of each terminal vector against its supplied commitment.
    pub openings: Vec<P>,
}

/// Complete proof of one committed vector relation using one multi-root batched PCS opening.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedCanonicalRelationProof<F, M> {
    /// ZeroCheck proof, excluding the matrix-weighted commitment opening.
    pub zero: ZeroProof<F>,
    /// Claimed terminal vector for every committed factor.
    pub values: Vec<Vec<F>>,
    /// Single multi-root batched opening authenticating all factors at the ZeroCheck query.
    pub opening: M,
}

/// Legacy Brakedown relation spelling and unchanged single-opening layout.
pub type RelationProof<F, O> = CanonicalRelationProof<F, Opening<F, O>>;
/// Pack distinct consecutive rows into lanes, padding to a Boolean domain.
/// Every term must contain a factor so all-zero padding satisfies the relation.
pub fn pack_rows<F: PrimeField>(
    width: usize,
    columns: &[&[F]],
) -> Result<Vec<PackedTable<F>>, Error> {
    if width == 0
        || columns.is_empty()
        || columns[0].is_empty()
        || columns.iter().any(|c| c.len() != columns[0].len())
    {
        return Err(Error("empty or unequal columns".into()));
    }
    let rows = columns[0]
        .len()
        .div_ceil(width)
        .max(2)
        .checked_next_power_of_two()
        .ok_or_else(|| Error("row count overflow".into()))?;
    let length = rows
        .checked_mul(width)
        .ok_or_else(|| Error("table length overflow".into()))?;
    columns
        .iter()
        .map(|c| {
            let mut values = c.to_vec();
            values.resize(length, F::zero());
            PackedTable::new(rows.ilog2() as usize, width, values).map_err(convert)
        })
        .collect()
}

/// Extract the external-product Hadamard relations from a native PBS trace.
/// This certifies only the NTT-domain sum of products; NTT correctness, digit
/// ranges, key binding and accumulator continuity require separate arguments.
pub fn from_sum_hadamard<F: PrimeField>(
    width: usize,
    trace: &trace::basic_ops::SumHadamardTrace<F>,
) -> Result<(PackedShape<F>, Vec<PackedTable<F>>), Error> {
    if trace.num_hadamard == 0 || trace.vec_hadamard.len() != trace.num_hadamard {
        return Err(Error("invalid Hadamard trace count".into()));
    }
    let size = trace.sum_prod.ntt.0.len();
    if size == 0
        || trace.sum_prod.ntt.1.len() != size
        || trace.vec_hadamard.iter().any(|t| {
            t.bit.ntt.len() != size || t.rlwe.ntt.0.len() != size || t.rlwe.ntt.1.len() != size
        })
    {
        return Err(Error("invalid Hadamard trace lengths".into()));
    }
    let mut columns: Vec<Vec<F>> = Vec::with_capacity(2 * trace.num_hadamard + 1);
    let mut terms = Vec::with_capacity(trace.num_hadamard + 1);
    for item in &trace.vec_hadamard {
        let index = columns.len();
        columns.push(item.bit.ntt.iter().chain(&item.bit.ntt).copied().collect());
        columns.push(
            item.rlwe
                .ntt
                .0
                .iter()
                .chain(&item.rlwe.ntt.1)
                .copied()
                .collect(),
        );
        terms.push((F::one(), vec![index, index + 1]));
    }
    terms.push((-F::one(), vec![columns.len()]));
    columns.push(
        trace
            .sum_prod
            .ntt
            .0
            .iter()
            .chain(&trace.sum_prod.ntt.1)
            .copied()
            .collect(),
    );
    let factors = pack_rows(
        width,
        &columns.iter().map(|v| v.as_slice()).collect::<Vec<_>>(),
    )?;
    let shape = PackedShape {
        num_vars: factors[0].num_vars(),
        width,
        num_factors: factors.len(),
        terms,
    };
    Ok((shape, factors))
}

/// Extract coefficient-domain sources in exactly the factor order and layout
/// used by `from_sum_hadamard`. These are NTT opening sources, not pointwise
/// coefficient-domain product claims (the latter would require convolution).
pub fn coefficients_from_sum_hadamard<F: PrimeField>(
    width: usize,
    trace: &trace::basic_ops::SumHadamardTrace<F>,
) -> Result<Vec<PackedTable<F>>, Error> {
    if trace.num_hadamard == 0 || trace.vec_hadamard.len() != trace.num_hadamard {
        return Err(Error("invalid Hadamard trace count".into()));
    }
    let size = trace.sum_prod.poly.0.len();
    if size == 0
        || trace.sum_prod.poly.1.len() != size
        || trace.vec_hadamard.iter().any(|t| {
            t.bit.poly.len() != size || t.rlwe.poly.0.len() != size || t.rlwe.poly.1.len() != size
        })
    {
        return Err(Error("invalid coefficient trace lengths".into()));
    }
    let mut columns: Vec<Vec<F>> = Vec::with_capacity(2 * trace.num_hadamard + 1);
    for item in &trace.vec_hadamard {
        columns.push(
            item.bit
                .poly
                .iter()
                .chain(&item.bit.poly)
                .copied()
                .collect(),
        );
        columns.push(
            item.rlwe
                .poly
                .0
                .iter()
                .chain(&item.rlwe.poly.1)
                .copied()
                .collect(),
        );
    }
    columns.push(
        trace
            .sum_prod
            .poly
            .0
            .iter()
            .chain(&trace.sum_prod.poly.1)
            .copied()
            .collect(),
    );
    pack_rows(
        width,
        &columns.iter().map(|v| v.as_slice()).collect::<Vec<_>>(),
    )
}

/// Prove a committed sum-of-products relation that vanishes on every row.
/// Bind public provenance (for example, ciphertexts) to `trans` before calling.
pub fn prove<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    parameters: &Parameters<C>,
    factors: &[PackedTable<F>],
    commitments: &[Commitment<H::Output>],
    states: &[State<F, H>],
) -> Result<RelationProof<F, H::Output>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    prove_with_statistics(
        trans,
        shape,
        parameters,
        factors,
        commitments,
        states,
        &mut ProverStatistics::default(),
    )
}

/// Prove a relation and accumulate per-phase measurements without changing its transcript.
pub fn prove_with_statistics<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    parameters: &Parameters<C>,
    factors: &[PackedTable<F>],
    commitments: &[Commitment<H::Output>],
    states: &[State<F, H>],
    statistics: &mut ProverStatistics,
) -> Result<RelationProof<F, H::Output>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    prove_with_state_references(
        trans,
        shape,
        parameters,
        factors,
        commitments,
        &states.iter().collect::<Vec<_>>(),
        statistics,
    )
}

/// Reuse canonical states held in different setup/witness owners.
/// This runs the same protocol and transcript as `prove_with_statistics`.
pub fn prove_with_state_references<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    parameters: &Parameters<C>,
    factors: &[PackedTable<F>],
    commitments: &[Commitment<H::Output>],
    states: &[&State<F, H>],
    statistics: &mut ProverStatistics,
) -> Result<RelationProof<F, H::Output>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    if states.len() != shape.num_factors || commitments.len() != shape.num_factors {
        return Err(Error("incorrect factor commitment count".into()));
    }
    let public: Vec<_> = commitments
        .iter()
        .map(|commitment| crate::packed_oracle::CanonicalVerifierOracle {
            parameters,
            commitment,
        })
        .collect();
    prove_inner::<F, H, Parameters<C>>(trans, shape, &public, factors, states, statistics, true)
}
/// Prove a polynomial identity from actual retained canonical source tables.
/// The entire original witness is borrowed; no extra source view is committed.
pub fn prove_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[&crate::packed_oracle::CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut ProverStatistics,
) -> Result<CanonicalRelationProof<F, P::SingleProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    prove_inner::<F, H, P>(trans, shape, &public, &tables, &states, statistics, false)
}
fn canonical_shape<F, H, P>(shape: &PackedShape<F>, parameters: &P) -> PackedShape<F>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let coefficients = parameters.normalize_values(shape.terms.iter().map(|(a, _)| *a).collect());
    PackedShape {
        num_vars: shape.num_vars,
        width: shape.width,
        num_factors: shape.num_factors,
        terms: coefficients
            .into_iter()
            .zip(shape.terms.iter().map(|(_, indices)| indices.clone()))
            .collect(),
    }
}
fn bind_sources<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    legacy_wire: bool,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    shape.validate().map_err(convert)?;
    if sources.len() != shape.num_factors
        || sources.is_empty()
        || sources.iter().any(|s| {
            s.parameters.num_vars() != shape.num_vars || s.parameters.width() != shape.width
        })
    {
        return Err(Error("relation source dimensions".into()));
    }
    let roots: Vec<_> = sources.iter().map(|s| s.commitment).collect();
    if legacy_wire {
        trans.append_message(b"HasteBoots packed relation v1", &(shape, roots));
    } else {
        let mut contexts = Vec::with_capacity(sources.len());
        for source in sources {
            contexts.push(source.parameters.context().map_err(convert)?);
        }
        trans.append_message(P::RELATION_DOMAIN, &(shape, contexts, roots));
    }
    Ok(())
}
fn prove_inner<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    factors: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
    states: &[&P::State],
    statistics: &mut ProverStatistics,
    legacy_wire: bool,
) -> Result<CanonicalRelationProof<F, P::SingleProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty() || states.len() != shape.num_factors {
        return Err(Error("incorrect factor commitment count".into()));
    }
    let normalized =
        (!legacy_wire).then(|| canonical_shape::<F, H, P>(shape, sources[0].parameters));
    let shape = normalized.as_ref().unwrap_or(shape);
    bind_sources::<F, H, P>(trans, shape, sources, legacy_wire)?;
    let timer = Instant::now();
    let (zero, subclaim, values) =
        packed_zero::prove_with_borrowed_terminal_values(trans, shape, factors).map_err(convert)?;
    statistics.zero_check += timer.elapsed();
    let timer = Instant::now();
    let values: Vec<_> = sources
        .iter()
        .zip(values)
        .map(|(s, v)| s.parameters.normalize_values(v))
        .collect();
    subclaim.check(shape, &values).map_err(convert)?;
    statistics.terminal_evaluation += timer.elapsed();
    trans.append_message(b"packed relation terminal values", &values);
    let timer = Instant::now();
    let openings = sources
        .iter()
        .zip(states)
        .zip(&values)
        .map(|((source, state), value)| {
            source
                .parameters
                .open(trans, source.commitment, state, &subclaim.query, value)
                .map_err(convert)
        })
        .collect::<Result<_, _>>()?;
    statistics.openings += timer.elapsed();
    Ok(CanonicalRelationProof {
        zero,
        values,
        openings,
    })
}

/// Verify without any factor tables or private commitment state.
pub fn verify<F, H, C>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    parameters: &Parameters<C>,
    commitments: &[Commitment<H::Output>],
    proof: &RelationProof<F, H::Output>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    let sources: Vec<_> = commitments
        .iter()
        .map(|commitment| crate::packed_oracle::CanonicalVerifierOracle {
            parameters,
            commitment,
        })
        .collect();
    verify_inner::<F, H, Parameters<C>>(trans, shape, &sources, proof, true)
}
/// Authenticate every canonical factor terminal and check the polynomial identity.
pub fn verify_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &CanonicalRelationProof<F, P::SingleProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verify_inner::<F, H, P>(trans, shape, sources, proof, false)
}
fn verify_inner<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &CanonicalRelationProof<F, P::SingleProof>,
    legacy_wire: bool,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty() {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    let normalized =
        (!legacy_wire).then(|| canonical_shape::<F, H, P>(shape, sources[0].parameters));
    let shape = normalized.as_ref().unwrap_or(shape);
    shape.validate().map_err(convert)?;
    if sources.len() != shape.num_factors
        || proof.values.len() != shape.num_factors
        || proof.openings.len() != shape.num_factors
        || proof.values.iter().any(|v| v.len() != shape.width)
    {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    for (source, value) in sources.iter().zip(&proof.values) {
        source.parameters.validate_values(value).map_err(convert)?;
    }
    bind_sources::<F, H, P>(trans, shape, sources, legacy_wire)?;
    let subclaim = packed_zero::verify(trans, shape, &proof.zero).map_err(convert)?;
    subclaim.check(shape, &proof.values).map_err(convert)?;
    trans.append_message(b"packed relation terminal values", &proof.values);
    for ((source, value), opening) in sources.iter().zip(&proof.values).zip(&proof.openings) {
        source
            .parameters
            .verify(trans, source.commitment, &subclaim.query, value, opening)
            .map_err(convert)?;
    }
    Ok(())
}

/// Prove a committed polynomial relation and open all factors in one multi-root PCS proof.
pub fn prove_batched_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[&crate::packed_oracle::CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut ProverStatistics,
) -> Result<BatchedCanonicalRelationProof<F, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let factors: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    if public.is_empty() || states.len() != shape.num_factors {
        return Err(Error("incorrect factor commitment count".into()));
    }
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
    }
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    bind_sources::<F, H, P>(trans, &normalized, &public, false)?;
    let timer = Instant::now();
    let (zero, subclaim, values) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &normalized, &factors)
            .map_err(convert)?;
    statistics.zero_check += timer.elapsed();
    let timer = Instant::now();
    let values: Vec<_> = public
        .iter()
        .zip(values)
        .map(|(s, v)| s.parameters.normalize_values(v))
        .collect();
    subclaim.check(&normalized, &values).map_err(convert)?;
    statistics.terminal_evaluation += timer.elapsed();
    trans.append_message(b"packed relation terminal values", &values);
    let timer = Instant::now();
    let roots: Vec<_> = public.iter().map(|s| s.commitment).collect();
    let values_per_root: Vec<Vec<Vec<F>>> = values.iter().map(|v| vec![v.clone()]).collect();
    let opening = pp0
        .open_multi_root(trans, &roots, &states, &[subclaim.query], &values_per_root)
        .map_err(convert)?;
    statistics.openings += timer.elapsed();
    Ok(BatchedCanonicalRelationProof {
        zero,
        values,
        opening,
    })
}

/// Verify a committed polynomial relation with one multi-root batched PCS opening.
pub fn verify_batched_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &BatchedCanonicalRelationProof<F, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty() {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    normalized.validate().map_err(convert)?;
    if sources.len() != normalized.num_factors
        || proof.values.len() != normalized.num_factors
        || proof.values.iter().any(|v| v.len() != normalized.width)
    {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    for (source, value) in sources.iter().zip(&proof.values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    bind_sources::<F, H, P>(trans, &normalized, sources, false)?;
    let subclaim = packed_zero::verify(trans, &normalized, &proof.zero).map_err(convert)?;
    subclaim.check(&normalized, &proof.values).map_err(convert)?;
    trans.append_message(b"packed relation terminal values", &proof.values);
    let roots: Vec<_> = sources.iter().map(|s| s.commitment).collect();
    let values_per_root: Vec<Vec<Vec<F>>> = proof.values.iter().map(|v| vec![v.clone()]).collect();
    pp0.verify_multi_root(trans, &roots, &[subclaim.query], &values_per_root, &proof.opening)
        .map_err(convert)
}

/// Deferred opening payload emitted by `prove_deferred_canonical` / `verify_deferred_canonical`:
/// `(queries, values_per_root)` ready to be registered in one cross-stage PCS opening.
pub type DeferredClaims<F> = (Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>, Vec<Vec<Vec<F>>>);

// A deferred proof posts one query for every factor. Keep the source
// order, including repeated commitments.
pub(crate) fn single_claim<F: PrimeField>(
    query: Vec<algebra::matrix_weighted::MatrixPair<F>>,
    values: &[Vec<F>],
) -> DeferredClaims<F> {
    use crate::virtual_schedule::singleton;
    let mut columns = Vec::with_capacity(values.len());
    let mut i = 0;
    while i < values.len() {
        columns.push(singleton(values[i].clone()));
        i += 1;
    }
    (singleton(query), columns)
}

/// Prove a committed polynomial relation WITHOUT executing the PCS opening yet,
/// returning `(proof_with_unit_opening, (queries, values_per_root))`.
pub fn prove_deferred_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[&crate::packed_oracle::CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut ProverStatistics,
) -> Result<(BatchedCanonicalRelationProof<F, ()>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let factors: Vec<_> = sources.iter().map(|s| s.table()).collect();
    prove_deferred_virtual_canonical::<F, H, P>(trans, shape, &public, &factors, statistics)
}

/// Prove a deferred polynomial relation over transient virtual tables (e.g., Virtual-NTT
/// evaluation tables derived from committed coefficient tables) bound to `public` roots.
pub fn prove_deferred_virtual_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    public: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    factors: &[&PackedTable<F>],
    statistics: &mut ProverStatistics,
) -> Result<(BatchedCanonicalRelationProof<F, ()>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if public.is_empty() || public.len() != shape.num_factors || factors.len() != shape.num_factors
    {
        return Err(Error("incorrect factor commitment count".into()));
    }
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
    }
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    bind_sources::<F, H, P>(trans, &normalized, &public, false)?;
    let timer = Instant::now();
    let (zero, subclaim, values) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &normalized, &factors)
            .map_err(convert)?;
    statistics.zero_check += timer.elapsed();
    let timer = Instant::now();
    let values: Vec<_> = public
        .iter()
        .zip(values)
        .map(|(s, v)| s.parameters.normalize_values(v))
        .collect();
    subclaim.check(&normalized, &values).map_err(convert)?;
    statistics.terminal_evaluation += timer.elapsed();
    trans.append_message(b"packed relation terminal values", &values);
    let values_per_root: Vec<Vec<Vec<F>>> = values.iter().map(|v| vec![v.clone()]).collect();
    Ok((
        BatchedCanonicalRelationProof {
            zero,
            values,
            opening: (),
        },
        (vec![subclaim.query], values_per_root),
    ))
}

/// Verify the algebraic ZeroCheck part of a deferred relation proof and return
/// `(queries, values_per_root)` for the cross-stage deferred PCS opening.
pub fn verify_deferred_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &BatchedCanonicalRelationProof<F, ()>,
) -> Result<DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty() {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    normalized.validate().map_err(convert)?;
    if sources.len() != normalized.num_factors
        || proof.values.len() != normalized.num_factors
        || proof.values.iter().any(|v| v.len() != normalized.width)
    {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    for (source, value) in sources.iter().zip(&proof.values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    bind_sources::<F, H, P>(trans, &normalized, sources, false)?;
    let subclaim = packed_zero::verify(trans, &normalized, &proof.zero).map_err(convert)?;
    subclaim.check(&normalized, &proof.values).map_err(convert)?;
    trans.append_message(b"packed relation terminal values", &proof.values);
    Ok(single_claim(subclaim.query, &proof.values))
}

/// Hiding ZK-WHIR opening authenticating a `PackedZeroMask` for any masked `PackedZeroCheck`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PackedZeroMaskOpening<F: algebra::Field, EF: algebra::Field, O> {
    /// Hiding ZK-WHIR commitment root for the flattened base-field ZeroCheck mask.
    pub mask_commitment: O,
    /// Single ZK-WHIR opening proving `<mask_flat, adjoint_weights> = sum_l gamma^l * c_final[l]`.
    pub mask_opening: pcs::whir::ZkProof<F, EF, O>,
}

/// Deferred ZK-masked polynomial relation proof (`Protocol-14`): hides every round polynomial
/// of `zero` (`first` + `rest`) via a committed base-field `PackedZeroMask`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkDeferredRelationProof<F: algebra::Field, EF: algebra::Field, O> {
    /// HyperPlonk-masked Packed ZeroCheck proof.
    pub zero: ZeroProof<F>,
    /// Terminal factor evaluations (authenticated in the single deferred Role-0/Role-2 opening).
    pub values: Vec<Vec<F>>,
    /// Hiding ZK-WHIR opening authenticating the ZeroCheck mask at the terminal fold.
    pub mask_opening: PackedZeroMaskOpening<F, EF, O>,
}

/// Prove a masked Packed ZeroCheck and authenticate its committed base-field mask via ZK-WHIR
/// with Strong Fiat-Shamir (reused by `hadamard`, `monomial.product`, and `ks.product`).
#[allow(clippy::too_many_arguments)]
pub fn prove_masked_zero_with_whir<F, EF, H, R>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    factors: &[impl std::borrow::Borrow<PackedTable<F>> + Sync],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    rng: &mut R,
) -> Result<
    (
        ZeroProof<F>,
        sumcheck::packed_zero::ZeroSubclaim<F>,
        Vec<Vec<F>>,
        PackedZeroMaskOpening<F, EF, H::Output>,
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: rand::Rng + rand::CryptoRng,
{
    use pcs::whir::{self, Parameters as WhirParams};
    use sumcheck::packed_zero::zk_mask;

    let mask = zk_mask::PackedZeroMask::<F>::random(shape, rng).map_err(convert)?;
    let (flat, m_vars) = mask.flatten_base(shape).map_err(convert)?;
    let params_zk = WhirParams::<F, EF>::new_zk(m_vars, blowup, initial_queries, pow_bits)
        .map_err(|e| Error(e.to_string()))?;
    let (mask_comm, mask_state) =
        whir::commit_zk::<F, EF, H, R>(&params_zk, &flat, rng).map_err(|e| Error(e.to_string()))?;
    trans.append_message(b"packed zero zk mask commitment v1", &mask_comm.root);

    let (zero, subclaim, terminals, mask_final, chal) =
        zk_mask::prove_with_mask(trans, shape, factors, &mask).map_err(convert)?;

    let mask_opening = if trans.is_classical() {
        let mut zk_t = trans
            .fork_classical_extension::<F, EF>(
                b"packed zero zk mask open v1",
                b"HyperPlonk ZK PackedZeroCheck",
            )
            .map_err(convert)?;
        zk_t.append_message(
            b"packed zero zk mask header v1",
            &(
                mask_comm.root,
                params_zk.blowup as u64,
                params_zk.queries[0] as u64,
                params_zk.pow_bits as u64,
                m_vars as u64,
                &mask_final,
            ),
        );
        let gamma: EF = zk_t.get_challenge(b"packed zero zk mask batch gamma");
        let (weights, _) =
            zk_mask::terminal_mask_weights::<F, EF>(shape, &chal, gamma).map_err(convert)?;
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &val in &mask_final {
            claim += g_pow * val;
            g_pow *= gamma;
        }
        let opening = whir::prove_zk::<F, EF, H, R>(
            &params_zk,
            &mut zk_t,
            &mask_state,
            &weights,
            claim,
            rng,
        )
        .map_err(|e| Error(e.to_string()))?;
        trans.finish_classical_child(&mut zk_t).map_err(convert)?;
        opening
    } else {
        let mut seed = [0u8; 32];
        trans.get_challenge_bytes(b"packed zero zk mask seed v1", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(
            b"packed zero zk mask header v1",
            &(
                seed,
                mask_comm.root,
                params_zk.blowup as u64,
                params_zk.queries[0] as u64,
                params_zk.pow_bits as u64,
                m_vars as u64,
                &mask_final,
            ),
        );
        let gamma: EF = zk_t.get_challenge(b"packed zero zk mask batch gamma");
        let (weights, _) =
            zk_mask::terminal_mask_weights::<F, EF>(shape, &chal, gamma).map_err(convert)?;
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &val in &mask_final {
            claim += g_pow * val;
            g_pow *= gamma;
        }
        whir::prove_zk::<F, EF, H, R>(&params_zk, &mut zk_t, &mask_state, &weights, claim, rng)
            .map_err(|e| Error(e.to_string()))?
    };

    Ok((
        zero,
        subclaim,
        terminals,
        PackedZeroMaskOpening {
            mask_commitment: mask_comm.root,
            mask_opening,
        },
    ))
}

/// Verify a masked Packed ZeroCheck and its ZK-WHIR mask opening with Strong Fiat-Shamir.
#[allow(clippy::too_many_arguments)]
pub fn verify_masked_zero_with_whir<F, EF, H, EvalFactors>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    proof_zero: &ZeroProof<F>,
    opening: &PackedZeroMaskOpening<F, EF, H::Output>,
    eval_factors: EvalFactors,
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
) -> Result<sumcheck::packed_zero::ZeroSubclaim<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    EvalFactors: FnOnce(&[algebra::matrix_weighted::MatrixPair<F>]) -> Result<Vec<Vec<F>>, Error>,
{
    use pcs::whir::{self, Commitment as WhirCommitment, Parameters as WhirParams};
    use sumcheck::packed_zero::zk_mask;

    let (_, _, _, m_vars) = zk_mask::mask_geometry(shape).map_err(convert)?;
    let params_zk = WhirParams::<F, EF>::new_zk(m_vars, blowup, initial_queries, pow_bits)
        .map_err(|e| Error(e.to_string()))?;
    trans.append_message(b"packed zero zk mask commitment v1", &opening.mask_commitment);
    let (subclaim, chal) = zk_mask::verify_with_mask(trans, shape, proof_zero).map_err(convert)?;
    let factors = eval_factors(&subclaim.query)?;
    let mask_final =
        zk_mask::implied_mask_terminal(shape, &subclaim, &factors).map_err(convert)?;
    let comm = WhirCommitment {
        root: opening.mask_commitment,
    };
    let eval_ml = |weights: &[EF], z_prefix: &[EF]| -> Result<EF, pcs::whir::Error> {
        if weights.len() != (1usize << z_prefix.len()) {
            return Err(pcs::whir::Error("ZK mask weight length mismatch"));
        }
        let mut cur = weights.to_vec();
        for &z in z_prefix {
            let h = cur.len() / 2;
            for i in 0..h {
                cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(h);
        }
        Ok(cur[0])
    };

    if trans.is_classical() {
        let mut zk_t = trans
            .fork_classical_extension::<F, EF>(
                b"packed zero zk mask open v1",
                b"HyperPlonk ZK PackedZeroCheck",
            )
            .map_err(convert)?;
        zk_t.append_message(
            b"packed zero zk mask header v1",
            &(
                opening.mask_commitment,
                params_zk.blowup as u64,
                params_zk.queries[0] as u64,
                params_zk.pow_bits as u64,
                m_vars as u64,
                &mask_final,
            ),
        );
        let gamma: EF = zk_t.get_challenge(b"packed zero zk mask batch gamma");
        let (weights, _) =
            zk_mask::terminal_mask_weights::<F, EF>(shape, &chal, gamma).map_err(convert)?;
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &val in &mask_final {
            claim += g_pow * val;
            g_pow *= gamma;
        }
        whir::verify_zk::<F, EF, H, _>(
            &params_zk,
            &mut zk_t,
            &comm,
            m_vars,
            claim,
            &opening.mask_opening,
            |z_prefix| eval_ml(&weights, z_prefix),
        )
        .map_err(|e| Error(e.to_string()))?;
        trans.finish_classical_child(&mut zk_t).map_err(convert)?;
    } else {
        let mut seed = [0u8; 32];
        trans.get_challenge_bytes(b"packed zero zk mask seed v1", &mut seed);
        let mut zk_t = Transcript::<EF>::new_direct_extension::<F>();
        zk_t.append_message(
            b"packed zero zk mask header v1",
            &(
                seed,
                opening.mask_commitment,
                params_zk.blowup as u64,
                params_zk.queries[0] as u64,
                params_zk.pow_bits as u64,
                m_vars as u64,
                &mask_final,
            ),
        );
        let gamma: EF = zk_t.get_challenge(b"packed zero zk mask batch gamma");
        let (weights, _) =
            zk_mask::terminal_mask_weights::<F, EF>(shape, &chal, gamma).map_err(convert)?;
        let mut claim = EF::zero();
        let mut g_pow = EF::one();
        for &val in &mask_final {
            claim += g_pow * val;
            g_pow *= gamma;
        }
        whir::verify_zk::<F, EF, H, _>(
            &params_zk,
            &mut zk_t,
            &comm,
            m_vars,
            claim,
            &opening.mask_opening,
            |z_prefix| eval_ml(&weights, z_prefix),
        )
        .map_err(|e| Error(e.to_string()))?;
    }
    Ok(subclaim)
}

/// Prove a deferred ZK-masked polynomial relation (`Protocol-14` `hadamard` / `ks.product`).
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_zk_canonical<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[&crate::packed_oracle::CanonicalProverOracle<'_, F, H, P>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(ZkDeferredRelationProof<F, EF, H::Output>, DeferredClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: rand::Rng + rand::CryptoRng,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let factors: Vec<_> = sources.iter().map(|s| s.table()).collect();
    prove_deferred_zk_virtual_canonical::<F, EF, H, P, R>(
        trans,
        shape,
        &public,
        &factors,
        blowup,
        initial_queries,
        pow_bits,
        statistics,
        rng,
    )
}

/// Prove a deferred ZK-masked polynomial relation over transient virtual tables
/// (e.g., Virtual-NTT evaluation tables) bound directly to the committed `public` roots.
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_zk_virtual_canonical<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    public: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    factors: &[&PackedTable<F>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    statistics: &mut ProverStatistics,
    rng: &mut R,
) -> Result<(ZkDeferredRelationProof<F, EF, H::Output>, DeferredClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: rand::Rng + rand::CryptoRng,
{
    if public.is_empty() || public.len() != shape.num_factors || factors.len() != shape.num_factors
    {
        return Err(Error("incorrect factor commitment count".into()));
    }
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
    }
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    bind_sources::<F, H, P>(trans, &normalized, &public, false)?;
    let timer = Instant::now();
    let (zero, subclaim, raw_values, mask_opening) =
        prove_masked_zero_with_whir::<F, EF, H, R>(
            trans,
            &normalized,
            &factors,
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )?;
    statistics.zero_check += timer.elapsed();
    let values: Vec<_> = public
        .iter()
        .zip(raw_values)
        .map(|(s, v)| s.parameters.normalize_values(v))
        .collect();
    trans.append_message(b"packed relation terminal values", &values);
    let values_per_root: Vec<Vec<Vec<F>>> = values.iter().map(|v| vec![v.clone()]).collect();
    Ok((
        ZkDeferredRelationProof {
            zero,
            values,
            mask_opening,
        },
        (vec![subclaim.query], values_per_root),
    ))
}

/// Verify a deferred ZK-masked polynomial relation (`Protocol-14` `hadamard` / `ks.product`).
#[allow(clippy::too_many_arguments)]
pub fn verify_deferred_zk_canonical<F, EF, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    proof: &ZkDeferredRelationProof<F, EF, H::Output>,
) -> Result<DeferredClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty() {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    normalized.validate().map_err(convert)?;
    if sources.len() != normalized.num_factors
        || proof.values.len() != normalized.num_factors
        || proof.values.iter().any(|v| v.len() != normalized.width)
    {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    for (source, value) in sources.iter().zip(&proof.values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    bind_sources::<F, H, P>(trans, &normalized, sources, false)?;
    let subclaim = verify_masked_zero_with_whir::<F, EF, H, _>(
        trans,
        &normalized,
        &proof.zero,
        &proof.mask_opening,
        |_| Ok(proof.values.clone()),
        blowup,
        initial_queries,
        pow_bits,
    )?;
    trans.append_message(b"packed relation terminal values", &proof.values);
    let values_per_root: Vec<Vec<Vec<F>>> = proof.values.iter().map(|v| vec![v.clone()]).collect();
    Ok((vec![subclaim.query], values_per_root))
}

/// Full-transcript HVZK (`z_IP = 0`) deferred polynomial relation proof (`Protocol-14` Step 6):
/// hides all terminal values with OTPs from the upfront `aux_mask` commitment and authenticates
/// the ZeroCheck mask + degree-2 terminal equations inside the single batched `AuxZk` proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HvzkDeferredRelationProof<F> {
    /// Masked Packed ZeroCheck proof (round polynomials hidden by `aux_mask`).
    pub zero: ZeroProof<F>,
    /// OTP-blinded terminal vectors (`values[i] + aux_mask[off_i..]`), 100% uniform in `F^w`.
    pub masked_values: Vec<Vec<F>>,
}

/// Prover-side blinded deferred claims: `(queries, real_values_per_root, masked_values_per_root, otp_offsets_per_root)`.
pub type ProverBlindedDeferredClaims<F> = (
    Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>,
    Vec<Vec<Vec<F>>>,
    Vec<Vec<Vec<F>>>,
    Vec<Vec<usize>>,
);

/// Verifier-side blinded deferred claims: `(queries, masked_values_per_root, otp_offsets_per_root)`.
pub type VerifierBlindedDeferredClaims<F> = (
    Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>,
    Vec<Vec<Vec<F>>>,
    Vec<Vec<usize>>,
);

/// Prove a deferred full-transcript HVZK polynomial relation over transient virtual tables
/// using the shared upfront `AuxZkProver`.
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_hvzk_virtual_canonical<F, EF, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    public: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    factors: &[&PackedTable<F>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
    statistics: &mut ProverStatistics,
) -> Result<(HvzkDeferredRelationProof<F>, ProverBlindedDeferredClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::{AuxExpr, add_packed_zero_mask_lane};
    use sumcheck::packed_zero::zk_mask;

    if public.is_empty() || public.len() != shape.num_factors || factors.len() != shape.num_factors
    {
        return Err(Error("incorrect factor commitment count".into()));
    }
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
    }
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    bind_sources::<F, H, P>(trans, &normalized, public, false)?;

    let timer = Instant::now();
    let (mask_off, mask) = aux.alloc_packed_zero_mask(&normalized).map_err(convert)?;
    trans.append_message(b"packed zero hvzk mask offset v1", &(mask_off as u64));
    let (zero, subclaim, raw_values, _mask_final, chal) =
        zk_mask::prove_with_mask(trans, &normalized, factors, &mask).map_err(convert)?;
    statistics.zero_check += timer.elapsed();

    let values: Vec<_> = public
        .iter()
        .zip(raw_values)
        .map(|(s, v)| s.parameters.normalize_values(v))
        .collect();
    let mut slots = Vec::with_capacity(values.len());
    for v in &values {
        slots.push(aux.blind_base_vec(v).map_err(convert)?);
    }
    let masked_values: Vec<Vec<F>> = slots.iter().map(|s| s.masked.clone()).collect();
    trans.append_message(b"packed relation hvzk masked values v1", &masked_values);

    for lane in 0..normalized.width {
        let eq_l = EF::from_base(subclaim.equality[lane]);
        let mut expr = AuxExpr::constant(-EF::from_base(subclaim.expected[lane]));
        for (coeff, idxs) in &normalized.terms {
            let scale = eq_l * EF::from_base(*coeff);
            match idxs.as_slice() {
                [] => expr.constant += scale,
                [i0] => expr.add_unmasked_base(scale, slots[*i0].masked[lane], slots[*i0].offset + lane),
                [i0, i1] => {
                    let mut a = AuxExpr::zero();
                    a.add_unmasked_base(EF::one(), slots[*i0].masked[lane], slots[*i0].offset + lane);
                    let mut b = AuxExpr::zero();
                    b.add_unmasked_base(EF::one(), slots[*i1].masked[lane], slots[*i1].offset + lane);
                    let g = aux.add_mul_gate(a, b).map_err(convert)?;
                    expr.add_gate_out::<F>(scale, g);
                }
                _ => {
                    return Err(Error(
                        "HVZK packed relation supports degree <= 2 terms only".into(),
                    ));
                }
            }
        }
        add_packed_zero_mask_lane::<F, EF>(&mut expr, EF::one(), mask_off, &normalized, &chal, lane)
            .map_err(convert)?;
        aux.add_zero_eq(expr);
    }

    let real_per_root: Vec<Vec<Vec<F>>> = values.into_iter().map(|v| vec![v]).collect();
    let masked_per_root: Vec<Vec<Vec<F>>> = masked_values.iter().map(|v| vec![v.clone()]).collect();
    let offsets_per_root: Vec<Vec<usize>> = slots.iter().map(|s| vec![s.offset]).collect();
    Ok((
        HvzkDeferredRelationProof {
            zero,
            masked_values,
        },
        (vec![subclaim.query], real_per_root, masked_per_root, offsets_per_root),
    ))
}

/// Verify a deferred full-transcript HVZK polynomial relation using the shared `AuxZkVerifier`.
#[allow(clippy::too_many_arguments)]
pub fn verify_deferred_hvzk_canonical<F, EF, H, P>(
    trans: &mut Transcript<F>,
    shape: &PackedShape<F>,
    sources: &[crate::packed_oracle::CanonicalVerifierOracle<'_, H::Output, P>],
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &HvzkDeferredRelationProof<F>,
) -> Result<VerifierBlindedDeferredClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::{AuxExpr, add_packed_zero_mask_lane};
    use sumcheck::packed_zero::zk_mask;

    if sources.is_empty() {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    let normalized = canonical_shape::<F, H, P>(shape, pp0);
    normalized.validate().map_err(convert)?;
    if sources.len() != normalized.num_factors
        || proof.masked_values.len() != normalized.num_factors
        || proof
            .masked_values
            .iter()
            .any(|v| v.len() != normalized.width)
    {
        return Err(Error(
            "incorrect factor commitment/opening dimensions".into(),
        ));
    }
    for (source, value) in sources.iter().zip(&proof.masked_values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(Error(
                "batched relation requires uniform source parameters".into(),
            ));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    bind_sources::<F, H, P>(trans, &normalized, sources, false)?;

    let mask_off = aux.alloc_packed_zero_mask(&normalized).map_err(convert)?;
    trans.append_message(b"packed zero hvzk mask offset v1", &(mask_off as u64));
    let (subclaim, chal) =
        zk_mask::verify_with_mask(trans, &normalized, &proof.zero).map_err(convert)?;

    let mut slots = Vec::with_capacity(proof.masked_values.len());
    for v in &proof.masked_values {
        slots.push(aux.register_blinded_base_vec(v.clone()).map_err(convert)?);
    }
    trans.append_message(b"packed relation hvzk masked values v1", &proof.masked_values);

    for lane in 0..normalized.width {
        let eq_l = EF::from_base(subclaim.equality[lane]);
        let mut expr = AuxExpr::constant(-EF::from_base(subclaim.expected[lane]));
        for (coeff, idxs) in &normalized.terms {
            let scale = eq_l * EF::from_base(*coeff);
            match idxs.as_slice() {
                [] => expr.constant += scale,
                [i0] => expr.add_unmasked_base(scale, slots[*i0].masked[lane], slots[*i0].offset + lane),
                [i0, i1] => {
                    let mut a = AuxExpr::zero();
                    a.add_unmasked_base(EF::one(), slots[*i0].masked[lane], slots[*i0].offset + lane);
                    let mut b = AuxExpr::zero();
                    b.add_unmasked_base(EF::one(), slots[*i1].masked[lane], slots[*i1].offset + lane);
                    let g = aux.add_mul_gate(a, b).map_err(convert)?;
                    expr.add_gate_out::<F>(scale, g);
                }
                _ => {
                    return Err(Error(
                        "HVZK packed relation supports degree <= 2 terms only".into(),
                    ));
                }
            }
        }
        add_packed_zero_mask_lane::<F, EF>(&mut expr, EF::one(), mask_off, &normalized, &chal, lane)
            .map_err(convert)?;
        aux.add_zero_eq(expr);
    }

    let masked_per_root: Vec<Vec<Vec<F>>> =
        proof.masked_values.iter().map(|v| vec![v.clone()]).collect();
    let offsets_per_root: Vec<Vec<usize>> = slots.iter().map(|s| vec![s.offset]).collect();
    Ok((vec![subclaim.query], masked_per_root, offsets_per_root))
}

fn convert(error: impl std::fmt::Display) -> Error {
    Error(error.to_string())
}

#[cfg(test)]
pub(crate) mod audit;
