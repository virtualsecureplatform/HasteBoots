//! Linear identities between canonical packed tables, with no duplicate views.
//!
//! All roots and trusted relation coefficients are fixed before one common
//! ordered-matrix query. A nonzero residual table survives each fold except
//! with probability at most ((2k-1)/p)^k; union bound over the variables.
use crate::packed_oracle::{
    CanonicalProverOracle, CanonicalVerifierOracle, ProverOracle, VerifierOracle,
};
use algebra::{PrimeField, matrix_weighted::MatrixPair};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    matrix_weighted::{Opening, Parameters, backend::CanonicalPcs},
    utils::{code::RowCode, hash::Hash},
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sumcheck::packed::challenge_pair;

/// Invalid trusted relation, false identity, or rejected canonical opening.
#[derive(Debug, thiserror::Error)]
#[error("packed linear check: {0}")]
pub struct Error(pub String);
/// A trusted zero-valued linear combination of source table indices.
#[derive(Clone, Debug, Serialize)]
pub struct Relation<F> {
    /// Coefficient and canonical source index for each summand.
    pub terms: Vec<(F, usize)>,
}
/// Authenticated evaluations; the verifier never receives private source tables.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CanonicalProof<F, P> {
    /// One vector per canonical source at the common query.
    pub values: Vec<Vec<F>>,
    /// Openings against the expected source roots.
    pub openings: Vec<P>,
}
/// Authenticated evaluations backed by a single multi-root batched PCS opening.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedCanonicalProof<F, M> {
    /// One vector per canonical source at the common query.
    pub values: Vec<Vec<F>>,
    /// Single multi-root opening authenticating every source root at the common query.
    pub opening: M,
}
/// Existing Brakedown wire spelling, retaining its single-opening packet layout.
pub type Proof<F, O> = CanonicalProof<F, Opening<F, O>>;
/// Prove all trusted identities using the same canonical roots and matrix query.
pub fn prove<F, H, C>(
    trans: &mut Transcript<F>,
    sources: &[&ProverOracle<'_, F, H, C>],
    relations: &[Relation<F>],
) -> Result<Proof<F, H::Output>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table).collect();
    prove_inner::<F, H, Parameters<C>>(trans, &public, &states, &tables, relations)
}
/// Prove identities using the actual retained tables of a trusted PCS backend.
pub fn prove_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    relations: &[Relation<F>],
) -> Result<CanonicalProof<F, P::SingleProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    prove_inner::<F, H, P>(trans, &public, &states, &tables, relations)
}
fn prove_inner<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    states: &[&P::State],
    tables: &[&algebra::matrix_weighted::PackedTable<F>],
    relations: &[Relation<F>],
) -> Result<CanonicalProof<F, P::SingleProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let query = query::<F, H, P>(trans, sources, relations)?;
    let raw_values: Vec<Vec<F>> = tables
        .par_iter()
        .map(|table| table.evaluate(&query).map_err(convert))
        .collect::<Result<_, _>>()?;
    let mut values = Vec::with_capacity(sources.len());
    let mut queries = Vec::with_capacity(sources.len());
    for (source, value) in sources.iter().zip(raw_values) {
        let (q, v) = source
            .parameters
            .normalize_claim(query.clone(), value)
            .map_err(convert)?;
        queries.push(q);
        values.push(v);
    }
    check(&values, relations, sources[0].parameters.width())?;
    let openings = sources
        .iter()
        .zip(states)
        .zip(&queries)
        .zip(&values)
        .map(|(((source, state), query), value)| {
            source
                .parameters
                .open(trans, source.commitment, state, query, value)
                .map_err(convert)
        })
        .collect::<Result<_, _>>()?;
    Ok(CanonicalProof { values, openings })
}
/// Verify all identities and all canonical source openings.
pub fn verify<F, H, C>(
    trans: &mut Transcript<F>,
    sources: &[VerifierOracle<'_, H::Output, C>],
    relations: &[Relation<F>],
    proof: &Proof<F, H::Output>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    verify_canonical::<F, H, Parameters<C>>(trans, sources, relations, proof)
}
/// Verify trusted identities and every expected root through a canonical backend.
pub fn verify_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    relations: &[Relation<F>],
    proof: &CanonicalProof<F, P::SingleProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let query = query::<F, H, P>(trans, sources, relations)?;
    if proof.openings.len() != sources.len() || proof.values.len() != sources.len() {
        return Err(error("incorrect source proof count"));
    }
    for (source, value) in sources.iter().zip(&proof.values) {
        source.parameters.validate_values(value).map_err(convert)?;
    }
    check(&proof.values, relations, sources[0].parameters.width())?;
    for ((source, value), opening) in sources.iter().zip(&proof.values).zip(&proof.openings) {
        let (query, value) = source
            .parameters
            .normalize_claim(query.clone(), value.clone())
            .map_err(convert)?;
        source
            .parameters
            .verify(trans, source.commitment, &query, &value, opening)
            .map_err(convert)?;
    }
    Ok(())
}
/// Prove linear identities and open all sources together in one multi-root PCS proof.
pub fn prove_batched_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    relations: &[Relation<F>],
) -> Result<BatchedCanonicalProof<F, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let states: Vec<_> = sources.iter().map(|s| s.state).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let query = query::<F, H, P>(trans, &public, relations)?;
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(error("batched linear requires uniform source parameters"));
        }
    }
    let raw_values: Vec<Vec<F>> = tables
        .par_iter()
        .map(|table| table.evaluate(&query).map_err(convert))
        .collect::<Result<_, _>>()?;
    let mut values = Vec::with_capacity(public.len());
    let mut norm_query_opt = None;
    for value in raw_values {
        let (q, v) = pp0.normalize_claim(query.clone(), value).map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values.push(v);
    }
    check(&values, relations, pp0.width())?;
    let norm_query = norm_query_opt.unwrap();
    let roots: Vec<_> = public.iter().map(|s| s.commitment).collect();
    let values_per_root: Vec<Vec<Vec<F>>> = values.iter().map(|v| vec![v.clone()]).collect();
    let opening = pp0
        .open_multi_root(trans, &roots, &states, &[norm_query], &values_per_root)
        .map_err(convert)?;
    Ok(BatchedCanonicalProof { values, opening })
}
/// Verify linear identities and one multi-root PCS proof across all sources.
pub fn verify_batched_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    relations: &[Relation<F>],
    proof: &BatchedCanonicalProof<F, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let query = query::<F, H, P>(trans, sources, relations)?;
    if proof.values.len() != sources.len() {
        return Err(error("incorrect source proof count"));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for (source, value) in sources.iter().zip(&proof.values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(error("batched linear requires uniform source parameters"));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    check(&proof.values, relations, pp0.width())?;
    let mut norm_query_opt = None;
    let mut values_per_root = Vec::with_capacity(sources.len());
    for value in &proof.values {
        let (q, v) = pp0
            .normalize_claim(query.clone(), value.clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values_per_root.push(vec![v]);
    }
    let norm_query = norm_query_opt.unwrap();
    let roots: Vec<_> = sources.iter().map(|s| s.commitment).collect();
    pp0.verify_multi_root(trans, &roots, &[norm_query], &values_per_root, &proof.opening)
        .map_err(convert)
}

/// Deferred opening payload `(queries, values_per_root)` for `sources`.
pub type DeferredClaims<F> = (Vec<Vec<MatrixPair<F>>>, Vec<Vec<Vec<F>>>);

/// Prove linear identities WITHOUT executing the PCS opening yet.
pub fn prove_deferred_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    relations: &[Relation<F>],
) -> Result<(BatchedCanonicalProof<F, ()>, DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let query = query::<F, H, P>(trans, &public, relations)?;
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(error("batched linear requires uniform source parameters"));
        }
    }
    let raw_values: Vec<Vec<F>> = tables
        .par_iter()
        .map(|table| table.evaluate(&query).map_err(convert))
        .collect::<Result<_, _>>()?;
    let mut values = Vec::with_capacity(public.len());
    let mut norm_query_opt = None;
    for value in raw_values {
        let (q, v) = pp0.normalize_claim(query.clone(), value).map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values.push(v);
    }
    check(&values, relations, pp0.width())?;
    let norm_query = norm_query_opt.unwrap();
    let values_per_root: Vec<Vec<Vec<F>>> = values.iter().map(|v| vec![v.clone()]).collect();
    Ok((
        BatchedCanonicalProof {
            values,
            opening: (),
        },
        (vec![norm_query], values_per_root),
    ))
}

/// Verify linear identities and return `(queries, values_per_root)` for deferred PCS opening.
pub fn verify_deferred_canonical<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    relations: &[Relation<F>],
    proof: &BatchedCanonicalProof<F, ()>,
) -> Result<DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let query = query::<F, H, P>(trans, sources, relations)?;
    if proof.values.len() != sources.len() {
        return Err(error("incorrect source proof count"));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for (source, value) in sources.iter().zip(&proof.values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(error("batched linear requires uniform source parameters"));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    check(&proof.values, relations, pp0.width())?;
    let mut norm_query_opt = None;
    let mut values_per_root = Vec::with_capacity(sources.len());
    for value in &proof.values {
        let (q, v) = pp0
            .normalize_claim(query.clone(), value.clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values_per_root.push(vec![v]);
    }
    Ok((vec![norm_query_opt.unwrap()], values_per_root))
}

/// Prove linear identities with OTP-blinded responses (`z_IP = 0` full-transcript HVZK)
/// verified via `AuxZkProver`.
pub fn prove_deferred_hvzk_canonical<F, EF, H, P>(
    trans: &mut Transcript<F>,
    sources: &[&CanonicalProverOracle<'_, F, H, P>],
    relations: &[Relation<F>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
) -> Result<
    (
        BatchedCanonicalProof<F, ()>,
        crate::packed_relation::ProverBlindedDeferredClaims<F>,
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::AuxExpr;
    let public: Vec<_> = sources.iter().map(|s| s.verifier()).collect();
    let tables: Vec<_> = sources.iter().map(|s| s.table()).collect();
    let query = query::<F, H, P>(trans, &public, relations)?;
    let pp0 = public[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for s in &public[1..] {
        if s.parameters.context().map_err(convert)? != ctx0 {
            return Err(error("batched linear requires uniform source parameters"));
        }
    }
    let raw_values: Vec<Vec<F>> = tables
        .par_iter()
        .map(|table| table.evaluate(&query).map_err(convert))
        .collect::<Result<_, _>>()?;
    let mut values = Vec::with_capacity(public.len());
    let mut norm_query_opt = None;
    for value in raw_values {
        let (q, v) = pp0.normalize_claim(query.clone(), value).map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        values.push(v);
    }
    check(&values, relations, pp0.width())?;
    let mut slots = Vec::with_capacity(values.len());
    for v in &values {
        slots.push(aux.blind_base_vec(v).map_err(convert)?);
    }
    let masked_values: Vec<Vec<F>> = slots.iter().map(|s| s.masked.clone()).collect();
    trans.append_message(b"packed linear hvzk masked values v1", &masked_values);

    let width = pp0.width();
    for relation in relations {
        let norm_coeffs = pp0.normalize_values(relation.terms.iter().map(|(a, _)| *a).collect());
        for lane in 0..width {
            let mut expr = AuxExpr::zero();
            for (&a, &(_, i)) in norm_coeffs.iter().zip(&relation.terms) {
                expr.add_unmasked_base(EF::from_base(a), slots[i].masked[lane], slots[i].offset + lane);
            }
            aux.add_zero_eq(expr);
        }
    }

    let norm_query = norm_query_opt.unwrap();
    let real_per_root: Vec<Vec<Vec<F>>> = values.into_iter().map(|v| vec![v]).collect();
    let masked_per_root: Vec<Vec<Vec<F>>> = masked_values.iter().map(|v| vec![v.clone()]).collect();
    let offsets_per_root: Vec<Vec<usize>> = slots.iter().map(|s| vec![s.offset]).collect();
    Ok((
        BatchedCanonicalProof {
            values: masked_values,
            opening: (),
        },
        (vec![norm_query], real_per_root, masked_per_root, offsets_per_root),
    ))
}

/// Verify linear identities with OTP-blinded responses (`z_IP = 0` full-transcript HVZK)
/// via `AuxZkVerifier`.
pub fn verify_deferred_hvzk_canonical<F, EF, H, P>(
    trans: &mut Transcript<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    relations: &[Relation<F>],
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &BatchedCanonicalProof<F, ()>,
) -> Result<crate::packed_relation::VerifierBlindedDeferredClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::AuxExpr;
    let query = query::<F, H, P>(trans, sources, relations)?;
    if proof.values.len() != sources.len() {
        return Err(error("incorrect source proof count"));
    }
    let pp0 = sources[0].parameters;
    let ctx0 = pp0.context().map_err(convert)?;
    for (source, value) in sources.iter().zip(&proof.values) {
        if source.parameters.context().map_err(convert)? != ctx0 {
            return Err(error("batched linear requires uniform source parameters"));
        }
        source.parameters.validate_values(value).map_err(convert)?;
    }
    let mut norm_query_opt = None;
    let mut masked_values = Vec::with_capacity(sources.len());
    for value in &proof.values {
        let (q, v) = pp0
            .normalize_claim(query.clone(), value.clone())
            .map_err(convert)?;
        if norm_query_opt.is_none() {
            norm_query_opt = Some(q);
        }
        masked_values.push(v);
    }
    let mut slots = Vec::with_capacity(masked_values.len());
    for v in &masked_values {
        slots.push(aux.register_blinded_base_vec(v.clone()).map_err(convert)?);
    }
    trans.append_message(b"packed linear hvzk masked values v1", &masked_values);

    let width = pp0.width();
    for relation in relations {
        let norm_coeffs = pp0.normalize_values(relation.terms.iter().map(|(a, _)| *a).collect());
        for lane in 0..width {
            let mut expr = AuxExpr::zero();
            for (&a, &(_, i)) in norm_coeffs.iter().zip(&relation.terms) {
                expr.add_unmasked_base(EF::from_base(a), slots[i].masked[lane], slots[i].offset + lane);
            }
            aux.add_zero_eq(expr);
        }
    }

    let masked_per_root: Vec<Vec<Vec<F>>> = masked_values.into_iter().map(|v| vec![v]).collect();
    let offsets_per_root: Vec<Vec<usize>> = slots.iter().map(|s| vec![s.offset]).collect();
    Ok((vec![norm_query_opt.unwrap()], masked_per_root, offsets_per_root))
}
fn query<F, H, P>(
    trans: &mut Transcript<F>,
    sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
    relations: &[Relation<F>],
) -> Result<Vec<MatrixPair<F>>, Error>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if sources.is_empty()
        || relations.is_empty()
        || relations
            .iter()
            .any(|r| r.terms.is_empty() || r.terms.iter().any(|(_, i)| *i >= sources.len()))
    {
        return Err(error("empty or invalid trusted linear relations"));
    }
    let pp = sources[0].parameters;
    if sources
        .iter()
        .any(|s| s.parameters.width() != pp.width() || s.parameters.num_vars() != pp.num_vars())
    {
        return Err(error("incompatible source dimensions"));
    }
    let p: u128 = F::MODULUS_VALUE.to_string().parse().map_err(convert)?;
    if (pp.width() as u128) * 2 >= p {
        return Err(error("field too small for matrix interpolation"));
    }
    let contexts = sources
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    let normalized: Vec<_> = relations
        .iter()
        .map(|r| {
            let coefficients = pp.normalize_values(r.terms.iter().map(|(a, _)| *a).collect());
            Relation {
                terms: coefficients
                    .into_iter()
                    .zip(r.terms.iter().map(|(_, i)| *i))
                    .collect(),
            }
        })
        .collect();
    trans.append_message(P::LINEAR_DOMAIN, &(contexts, &normalized));
    (0..pp.num_vars())
        .map(|_| {
            challenge_pair(
                &trans.get_vec_challenge(b"packed linear independent challenges", pp.width()),
            )
            .map_err(convert)
        })
        .collect()
}
fn check<F: PrimeField>(
    values: &[Vec<F>],
    relations: &[Relation<F>],
    width: usize,
) -> Result<(), Error> {
    if values.iter().any(|v| v.len() != width) {
        return Err(error("source evaluation width"));
    }
    for relation in relations {
        for lane in 0..width {
            let residual = relation
                .terms
                .iter()
                .fold(F::zero(), |s, (a, i)| s + *a * values[*i][lane]);
            if residual != F::zero() {
                return Err(error("false canonical linear identity"));
            }
        }
    }
    Ok(())
}
fn error(s: &str) -> Error {
    Error(s.into())
}
fn convert(e: impl std::fmt::Display) -> Error {
    Error(e.to_string())
}

#[cfg(test)]
pub(crate) mod audit;
