//! Canonical negative-a digits, native key products and original LWE extraction.
//! This is a final-stage component, not a complete PBS or hiding certificate.
use super::*;
use algebra::{AbstractExtensionField, Field};
use pcs::matrix_weighted::backend::DeferredStageClaim;
use rayon::prelude::*;
use sumcheck::packed::challenge_pair;
/// Trusted logical geometries and lifetime budgets; never proof metadata.
pub struct Parameters<'a, P> {
    pub coefficients: &'a P,
    pub evaluations: &'a P,
    pub key: &'a P,
    pub input: &'a P,
    pub borrows: &'a P,
    pub helper: &'a P,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Extraction<F, S> {
    pub zero: ZeroProof<F>,
    pub value: Vec<F>,
    pub opening: S,
}
/// ZK-masked key-switch extraction proof (`Protocol-14`): hides every round polynomial of
/// `ks.extraction` via a committed `PackedZeroMask` authenticated by ZK-WHIR.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkExtraction<F: Field, EF: Field, O> {
    pub zero: ZeroProof<F>,
    pub mask_opening: packed_relation::PackedZeroMaskOpening<F, EF, O>,
    pub value: Vec<F>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BackendProof<F: Field, O, S, B, D> {
    pub coefficients: Vec<Commitment<O>>,
    pub evaluations: Vec<Commitment<O>>,
    pub input: Commitment<O>,
    pub input_opening: S,
    pub ntt: Vec<packed_ntt::CanonicalProof<F, B>>,
    pub product: packed_relation::CanonicalRelationProof<F, S>,
    pub decomposition: D,
    pub extraction: Extraction<F, S>,
}
/// Existing per-limb proof spelling and unchanged serialized field order.
pub type Proof<F, EF, O, S, B> =
    BackendProof<F, O, S, B, packed_decomposition::canonical::Proof<F, EF, O, S, B>>;
mod comparison;
fn preflight<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let cfg = &key.config;
    let width = pp.coefficients.width();
    for p in [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
    ] {
        cfg.validate_geometry(p.num_vars(), p.width())?;
        if p.width() != width {
            return Err(error("incompatible source widths"));
        }
        p.context().map_err(convert)?;
    }
    if width < EF::D
        || EF::D == 0
        || (pp.helper.width() != width && pp.helper.width() != EF::D)
        || pp.helper.num_vars() != pp.coefficients.num_vars() + width.ilog2() as usize
        || key.roots.len() != cfg.digits::<F>()?
        || acc.len() != 2 * cfg.n
        || a.len() != cfg.lwe
    {
        return Err(error("key, endpoint or helper dimensions"));
    }
    public_oracles::<F, H, P>(pp.key, key)?;
    pp.helper.context().map_err(convert)?;
    Ok(())
}
fn bind<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    co: &[Commitment<H::Output>],
    ev: &[Commitment<H::Output>],
    input: &Commitment<H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    preflight::<F, EF, H, P>(pp, key, acc, a)?;
    let d = key.config.digits::<F>()?;
    if co.len() != d + 1 || ev.len() != d + 1 {
        return Err(error("private source counts"));
    }
    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    trans.append_message(
        b"packed canonical backend original key switch v1",
        &(key, EF::D, contexts, acc, a, b, co, ev, input),
    );
    Ok(())
}
fn public_input_query<F, H, P>(
    trans: &mut Transcript<F>,
    pp: &P,
    root: &Commitment<H::Output>,
    table: &PackedTable<F>,
) -> Result<Vec<algebra::matrix_weighted::MatrixPair<F>>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    trans.append_message(
        b"canonical key-switch known input v1",
        &(
            pp.context().map_err(convert)?,
            root,
            pp.normalize_values(table.values().to_vec()),
        ),
    );
    (0..pp.num_vars())
        .map(|_| {
            challenge_pair(
                &trans
                    .get_vec_challenge(b"canonical key-switch public input challenges", pp.width()),
            )
            .map_err(convert)
        })
        .collect()
}
fn verify_public_input<F, H, P>(
    trans: &mut Transcript<F>,
    pp: &P,
    root: &Commitment<H::Output>,
    table: &PackedTable<F>,
    opening: &P::SingleProof,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let q = public_input_query::<F, H, P>(trans, pp, root, table)?;
    let value = pp.normalize_values(table.evaluate(&q).map_err(convert)?);
    pp.verify(trans, root, &q, &value, opening).map_err(convert)
}
fn oracles<'a, F, H, P>(
    pp: &'a P,
    roots: &'a [Commitment<H::Output>],
    states: &'a [P::State],
) -> Vec<CanonicalProverOracle<'a, F, H, P>>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    roots
        .iter()
        .zip(states)
        .map(|(commitment, state)| CanonicalProverOracle {
            parameters: pp,
            commitment,
            state,
        })
        .collect()
}
fn public<'a, O, P>(
    pp: &'a P,
    roots: &'a [Commitment<O>],
) -> Vec<CanonicalVerifierOracle<'a, O, P>> {
    roots
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: pp,
            commitment,
        })
        .collect()
}
/// Prove the full native final stage, with original output key and dimension.
pub fn prove<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_inner::<F, EF, H, P, R, comparison::PerLimb>(trans, pp, key, acc, a, b, coefficients, rng)
}
fn prove_inner<F, EF, H, P, R, D>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<BackendProof<F, H::Output, P::SingleProof, P::BatchProof, D::Proof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
    D: comparison::Comparison<F, EF, H, P>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let (roots, states): (Vec<_>, Vec<_>) = coefficients
        .iter()
        .map(|t| pp.coefficients.commit(t, rng).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip();
    F::init_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let native = F::get_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let transformed = states
        .iter()
        .map(|s| {
            let table = P::table(s);
            let mut v = table.values().to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(pp.evaluations.num_vars(), pp.evaluations.width(), v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, ntt_states): (Vec<_>, Vec<_>) = transformed
        .iter()
        .map(|t| pp.evaluations.commit(t, rng).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip();
    drop(transformed);
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let (input_root, input_state) = pp.input.commit(&input, rng).map_err(convert)?;
    D::bind(trans);
    bind::<F, EF, H, P>(
        trans,
        pp,
        key.expected(),
        &acc,
        &a,
        b,
        &roots,
        &evaluations,
        &input_root,
    )?;
    let iq = public_input_query::<F, H, P>(trans, pp.input, &input_root, &input)?;
    let iv = pp
        .input
        .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
    let input_opening = pp
        .input
        .open(trans, &input_root, &input_state, &iq, &iv)
        .map_err(convert)?;
    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ev = oracles::<F, H, P>(pp.evaluations, &evaluations, &ntt_states);
    let ko = key.oracles(pp.key)?;
    let shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(pp.coefficients, cfg.n).map_err(convert)?;
    let ntt = (0..=d)
        .map(|i| {
            packed_ntt::prove_canonical::<F, H, P>(trans, &shape, &co[i], &ev[i]).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&ev[i], &ko[i]])
        .chain(std::iter::once(&ev[d]))
        .collect();
    let product = packed_relation::prove_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        &mut packed_relation::ProverStatistics::default(),
    )
    .map_err(convert)?;
    let source = CanonicalProverOracle::<F, H, P> {
        parameters: pp.input,
        commitment: &input_root,
        state: &input_state,
    };
    let decomposition = D::prove(
        trans,
        &cfg.decomposition::<F>()?,
        &source,
        pp.borrows,
        pp.helper,
        &co[..d].iter().collect::<Vec<_>>(),
        rng,
    )?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
        trans,
        &shape,
        &[co[d].table(), &mask, &target],
    )
    .map_err(convert)?;
    let value = pp.coefficients.normalize_values(terminals[0].clone());
    subclaim
        .check(
            &shape,
            &[
                value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;
    let opening = pp
        .coefficients
        .open(trans, &roots[d], &states[d], &subclaim.query, &value)
        .map_err(convert)?;
    Ok(BackendProof {
        coefficients: roots,
        evaluations,
        input: input_root,
        input_opening,
        ntt,
        product,
        decomposition,
        extraction: Extraction {
            zero,
            value,
            opening,
        },
    })
}
/// Verify key-bound products, canonical negative-a digits and public extraction.
pub fn verify<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verify_inner::<F, EF, H, P, comparison::PerLimb>(trans, pp, key, acc, a, b, proof)
}
fn verify_inner<F, EF, H, P, D>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &BackendProof<F, H::Output, P::SingleProof, P::BatchProof, D::Proof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    D: comparison::Comparison<F, EF, H, P>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    D::bind(trans);
    bind::<F, EF, H, P>(
        trans,
        pp,
        key,
        &acc,
        &a,
        b,
        &proof.coefficients,
        &proof.evaluations,
        &proof.input,
    )?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    if proof.ntt.len() != d + 1 {
        return Err(error("NTT proof count"));
    }
    pp.coefficients
        .validate_values(&proof.extraction.value)
        .map_err(convert)?;
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    verify_public_input::<F, H, P>(trans, pp.input, &proof.input, &input, &proof.input_opening)?;
    let co = public(pp.coefficients, &proof.coefficients);
    let ev = public(pp.evaluations, &proof.evaluations);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(pp.coefficients, cfg.n).map_err(convert)?;
    for i in 0..=d {
        packed_ntt::verify_canonical::<F, H, P>(trans, &shape, &co[i], &ev[i], &proof.ntt[i])
            .map_err(convert)?;
    }
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&ev[i], &ko[i]])
        .chain(std::iter::once(&ev[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    packed_relation::verify_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        &proof.product,
    )
    .map_err(convert)?;
    D::verify(
        trans,
        &cfg.decomposition::<F>()?,
        &CanonicalVerifierOracle {
            parameters: pp.input,
            commitment: &proof.input,
        },
        pp.borrows,
        pp.helper,
        &co[..d]
            .iter()
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect::<Vec<_>>(),
        &proof.decomposition,
    )?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let subclaim = packed_zero::verify(trans, &shape, &proof.extraction.zero).map_err(convert)?;
    subclaim
        .check(
            &shape,
            &[
                proof.extraction.value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;
    pp.coefficients
        .verify(
            trans,
            &proof.coefficients[d],
            &subclaim.query,
            &proof.extraction.value,
            &proof.extraction.opening,
        )
        .map_err(convert)
}

/// Batched final key-switch proof collapsing `d + 1` NTT proofs into 1 batched NTT proof
/// and `2d + 1` product openings into 1 multi-root proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedBackendProof<F: Field, O, S, M, D> {
    pub coefficients: Vec<Commitment<O>>,
    pub evaluations: Vec<Commitment<O>>,
    pub input: Commitment<O>,
    pub input_opening: S,
    pub ntt: packed_ntt::BatchedCanonicalProof<F, M>,
    pub product: packed_relation::BatchedCanonicalRelationProof<F, M>,
    pub decomposition: D,
    pub extraction: Extraction<F, S>,
}

fn prove_batched_inner<F, EF, H, P, R, D>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<BatchedBackendProof<F, H::Output, P::SingleProof, P::MultiRootProof, D::Proof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
    D: comparison::Comparison<F, EF, H, P>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let (roots, states) = pp
        .coefficients
        .commit_group(coefficients, rng)
        .map_err(convert)?;
    F::init_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let native = F::get_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let transformed = states
        .iter()
        .map(|s| {
            let table = P::table(s);
            let mut v = table.values().to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(pp.evaluations.num_vars(), pp.evaluations.width(), v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, ntt_states) = pp
        .evaluations
        .commit_group(&transformed, rng)
        .map_err(convert)?;
    drop(transformed);
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let (input_root, input_state) = pp.input.commit(&input, rng).map_err(convert)?;
    trans.append_message(b"packed canonical batched key switch v1", &());
    D::bind(trans);
    bind::<F, EF, H, P>(
        trans,
        pp,
        key.expected(),
        &acc,
        &a,
        b,
        &roots,
        &evaluations,
        &input_root,
    )?;
    let iq = public_input_query::<F, H, P>(trans, pp.input, &input_root, &input)?;
    let iv = pp
        .input
        .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
    let input_opening = pp
        .input
        .open(trans, &input_root, &input_state, &iq, &iv)
        .map_err(convert)?;
    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ev = oracles::<F, H, P>(pp.evaluations, &evaluations, &ntt_states);
    let ko = key.oracles(pp.key)?;
    let shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(pp.coefficients, cfg.n).map_err(convert)?;
    let ntt = packed_ntt::prove_batched_canonical::<F, H, P>(trans, &shape, &co, &ev)
        .map_err(convert)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&ev[i], &ko[i]])
        .chain(std::iter::once(&ev[d]))
        .collect();
    let product = packed_relation::prove_batched_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        &mut packed_relation::ProverStatistics::default(),
    )
    .map_err(convert)?;
    let source = CanonicalProverOracle::<F, H, P> {
        parameters: pp.input,
        commitment: &input_root,
        state: &input_state,
    };
    let decomposition = D::prove(
        trans,
        &cfg.decomposition::<F>()?,
        &source,
        pp.borrows,
        pp.helper,
        &co[..d].iter().collect::<Vec<_>>(),
        rng,
    )?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
        trans,
        &shape,
        &[co[d].table(), &mask, &target],
    )
    .map_err(convert)?;
    let value = pp.coefficients.normalize_values(terminals[0].clone());
    subclaim
        .check(
            &shape,
            &[
                value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;
    let opening = pp
        .coefficients
        .open(trans, &roots[d], &states[d], &subclaim.query, &value)
        .map_err(convert)?;
    Ok(BatchedBackendProof {
        coefficients: roots,
        evaluations,
        input: input_root,
        input_opening,
        ntt,
        product,
        decomposition,
        extraction: Extraction {
            zero,
            value,
            opening,
        },
    })
}

fn verify_batched_inner<F, EF, H, P, D>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &BatchedBackendProof<F, H::Output, P::SingleProof, P::MultiRootProof, D::Proof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    D: comparison::Comparison<F, EF, H, P>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    trans.append_message(b"packed canonical batched key switch v1", &());
    D::bind(trans);
    bind::<F, EF, H, P>(
        trans,
        pp,
        key,
        &acc,
        &a,
        b,
        &proof.coefficients,
        &proof.evaluations,
        &proof.input,
    )?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    pp.coefficients
        .validate_values(&proof.extraction.value)
        .map_err(convert)?;
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    verify_public_input::<F, H, P>(trans, pp.input, &proof.input, &input, &proof.input_opening)?;
    let co = public(pp.coefficients, &proof.coefficients);
    let ev = public(pp.evaluations, &proof.evaluations);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(pp.coefficients, cfg.n).map_err(convert)?;
    packed_ntt::verify_batched_canonical::<F, H, P>(trans, &shape, &co, &ev, &proof.ntt)
        .map_err(convert)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&ev[i], &ko[i]])
        .chain(std::iter::once(&ev[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    packed_relation::verify_batched_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        &proof.product,
    )
    .map_err(convert)?;
    D::verify(
        trans,
        &cfg.decomposition::<F>()?,
        &CanonicalVerifierOracle {
            parameters: pp.input,
            commitment: &proof.input,
        },
        pp.borrows,
        pp.helper,
        &co[..d]
            .iter()
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect::<Vec<_>>(),
        &proof.decomposition,
    )?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let subclaim = packed_zero::verify(trans, &shape, &proof.extraction.zero).map_err(convert)?;
    subclaim
        .check(
            &shape,
            &[
                proof.extraction.value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;
    pp.coefficients
        .verify(
            trans,
            &proof.coefficients[d],
            &subclaim.query,
            &proof.extraction.value,
            &proof.extraction.opening,
        )
        .map_err(convert)
}

/// Deferred-Role-2 final key-switch proof (`Protocol-13` & `Protocol-14`) with
/// Virtual-NTT oracle elimination:
/// - ZERO `ks.ev[0..d+1]` commitments (`28 -> 19` Role-2 tables)
/// - ZERO `ks.ntt` proof (`NTT_N^T` folded into `role2_opening` stage weights)
/// - Collapses ALL remaining Role-2 openings (`input`, `product_ev`, `product_key`,
///   `decomp.linear`, `decomp.gkr`, `extraction`) into ONE single `role2_opening`!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredBackendProof<O, Prod, D, M, Ext> {
    pub coefficients: Vec<Commitment<O>>,
    pub input: Commitment<O>,
    pub product: Prod,
    pub decomposition: D,
    pub extraction: Ext,
    pub role2_opening: M,
}

fn bind_virtual_ntt<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    co: &[Commitment<H::Output>],
    input: &Commitment<H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    preflight::<F, EF, H, P>(pp, key, acc, a)?;
    let d = key.config.digits::<F>()?;
    if co.len() != d + 1 {
        return Err(error("private source counts"));
    }
    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    trans.append_message(
        b"packed canonical backend original key switch virtual-ntt v2",
        &(key, EF::D, contexts, acc, a, b, co, input),
    );
    Ok(())
}

fn check_uniform_role2_context<F, H, P>(pp: &Parameters<'_, P>) -> Result<(), Error>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let ctx0 = pp.coefficients.context().map_err(convert)?;
    for p in [pp.evaluations, pp.key, pp.input, pp.borrows] {
        if p.context().map_err(convert)? != ctx0 {
            return Err(error(
                "deferred Role-2 key-switch opening requires uniform Role-2 PCS context",
            ));
        }
    }
    Ok(())
}

/// Deterministic Virtual-NTT Role-2 registry order (`19` tables for `d = 8, borrow_len = 1`):
///   `0..d+1`          -> `co[0..d+1]`
///   `d+1..2d+1`       -> `ko[0..d]`
///   `2d+1`            -> `input`
///   `2d+2..2d+2+b`    -> `borrows[0..borrow_len]`
#[allow(clippy::too_many_arguments)]
fn build_role2_stage_claims<F: NTTField>(
    d: usize,
    poly_size: usize,
    borrow_len: usize,
    input_claim: (Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<F>),
    prod_claims: packed_relation::DeferredClaims<F>,
    decomp_claims: packed_decomposition::canonical::gkr::DeferredPairClaims<F>,
    ext_claim: (Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<F>),
) -> Result<Vec<pcs::matrix_weighted::backend::DeferredStageClaim<F>>, Error> {
    use pcs::matrix_weighted::backend::DeferredStageClaim;
    let ko_off = d + 1;
    let in_off = 2 * d + 1;
    let borrow_off = 2 * d + 2;

    let (iq, iv) = input_claim;

    let (prod_q, prod_v) = prod_claims;
    if prod_v.len() != 2 * d + 1 {
        return Err(error("deferred Role-2 product factor count mismatch"));
    }
    let prod_ev_idx: Vec<usize> = (0..d + 1).collect();
    let prod_key_idx: Vec<usize> = (ko_off..ko_off + d).collect();
    let mut prod_ev_v = Vec::with_capacity(d + 1);
    let mut prod_key_v = Vec::with_capacity(d);
    for i in 0..d {
        prod_ev_v.push(prod_v[2 * i].clone());
        prod_key_v.push(prod_v[2 * i + 1].clone());
    }
    prod_ev_v.push(prod_v[2 * d].clone());

    let ((lin_q, lin_v), (gkr_reps, gkr_q, gkr_v)) = decomp_claims;
    let mut lin_idx = Vec::with_capacity(1 + d);
    lin_idx.push(in_off);
    lin_idx.extend(0..d);

    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < d {
                Ok(reg_idx)
            } else if reg_idx - d < borrow_len {
                Ok(borrow_off + (reg_idx - d))
            } else {
                Err(error("deferred Role-2 GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let (ext_q, ext_v) = ext_claim;
    Ok(vec![
        DeferredStageClaim {
            table_indices: vec![in_off],
            queries: vec![iq],
            values_per_table: vec![vec![iv]],
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: prod_ev_idx,
            queries: prod_q.clone(),
            values_per_table: prod_ev_v,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: prod_key_idx,
            queries: prod_q,
            values_per_table: prod_key_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: lin_idx,
            queries: lin_q,
            values_per_table: lin_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: gkr_idx,
            queries: gkr_q,
            values_per_table: gkr_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![d],
            queries: vec![ext_q],
            values_per_table: vec![vec![ext_v]],
            ntt_poly_size: None,
        },
    ])
}

#[allow(clippy::too_many_arguments)]
fn prove_deferred_gkr_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<
    DeferredBackendProof<
        H::Output,
        packed_relation::BatchedCanonicalRelationProof<F, ()>,
        packed_decomposition::canonical::gkr::MultProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        Extraction<F, ()>,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let decomp_cfg = cfg.decomposition::<F>()?;
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let pre_borrows = packed_decomposition::canonical::gkr::precompute_single_borrow_tables::<F>(
        &decomp_cfg,
        pp.borrows.num_vars(),
        pp.borrows.width(),
        &input,
        &coefficients[..d],
    )
    .map_err(convert)?;
    let pre_borrow_cnt = pre_borrows.len();
    let mut first_group = Vec::with_capacity(d + 2 + pre_borrow_cnt);
    first_group.extend_from_slice(coefficients);
    first_group.push(input.clone());
    first_group.extend(pre_borrows);
    let (mut c_all, mut s_all) = pp
        .coefficients
        .commit_group(&first_group, rng)
        .map_err(convert)?;
    drop(first_group);
    let precommitted_borrows = if pre_borrow_cnt > 0 {
        let bc = c_all.split_off(d + 2);
        let bs = s_all.split_off(d + 2);
        Some((bc, bs))
    } else {
        None
    };
    let input_root = c_all.pop().unwrap();
    let input_state = s_all.pop().unwrap();
    let roots = c_all;
    let states = s_all;

    // Virtual-NTT: compute `ev_tables` transiently in parallel without committing them.
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = states.iter().map(|s| P::table(s).values()).collect();
    let ev_num_vars = pp.evaluations.num_vars();
    let ev_width = pp.evaluations.width();
    let ev_tables = co_slices
        .par_iter()
        .map(|&vals| {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let mut v = vals.to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(ev_num_vars, ev_width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    trans.append_message(b"packed canonical deferred virtual-ntt key switch v2", &());
    bind_virtual_ntt::<F, EF, H, P>(
        trans,
        pp,
        key.expected(),
        &acc,
        &a,
        b,
        &roots,
        &input_root,
    )?;
    let iq = public_input_query::<F, H, P>(trans, pp.input, &input_root, &input)?;
    let iv = pp
        .input
        .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ko = key.oracles(pp.key)?;
    let bound_factors: Vec<_> = (0..d)
        .flat_map(|i| [co[i].verifier(), ko[i].verifier()])
        .chain(std::iter::once(co[d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..d)
        .flat_map(|i| [&ev_tables[i], ko[i].table()])
        .chain(std::iter::once(&ev_tables[d]))
        .collect();
    let (product, prod_claims) = packed_relation::prove_deferred_virtual_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &bound_factors,
        &eval_factors,
        &mut packed_relation::ProverStatistics::default(),
    )
    .map_err(convert)?;
    drop(eval_factors);
    drop(ev_tables);
    let source = CanonicalProverOracle::<F, H, P> {
        parameters: pp.input,
        commitment: &input_root,
        state: &input_state,
    };
    let (decomposition, borrow_states, decomp_claims) =
        packed_decomposition::canonical::gkr::prove_single_deferred_precommitted_with_statistics::<F, EF, H, P, R>(
            trans,
            &decomp_cfg,
            &source,
            pp.borrows,
            pp.helper,
            &co[..d].iter().collect::<Vec<_>>(),
            precommitted_borrows,
            &mut crate::packed_extension_lookup::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let ext_shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
        trans,
        &ext_shape,
        &[co[d].table(), &mask, &target],
    )
    .map_err(convert)?;
    let value = pp.coefficients.normalize_values(terminals[0].clone());
    subclaim
        .check(
            &ext_shape,
            &[
                value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;

    let borrow_len = decomposition.borrow_commitments.len();
    let stage_claims = build_role2_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, iv),
        prod_claims,
        decomp_claims,
        (subclaim.query, value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 2 + borrow_len);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(2 * d + 2 + borrow_len);
    for (c, st) in roots.iter().zip(&states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    all_roots.push(&input_root);
    all_states.push(&input_state);
    for (c, st) in decomposition.borrow_commitments.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    let role2_opening = pp
        .coefficients
        .open_deferred_multi_root(trans, &all_roots, &all_states, &stage_claims)
        .map_err(convert)?;
    Ok(DeferredBackendProof {
        coefficients: roots,
        input: input_root,
        product,
        decomposition,
        extraction: Extraction {
            zero,
            value,
            opening: (),
        },
        role2_opening,
    })
}

fn verify_deferred_gkr_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &DeferredBackendProof<
        H::Output,
        packed_relation::BatchedCanonicalRelationProof<F, ()>,
        packed_decomposition::canonical::gkr::MultProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        Extraction<F, ()>,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    check_uniform_role2_context::<F, H, P>(pp)?;
    trans.append_message(b"packed canonical deferred virtual-ntt key switch v2", &());
    bind_virtual_ntt::<F, EF, H, P>(
        trans,
        pp,
        key,
        &acc,
        &a,
        b,
        &proof.coefficients,
        &proof.input,
    )?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    pp.coefficients
        .validate_values(&proof.extraction.value)
        .map_err(convert)?;
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let iq = public_input_query::<F, H, P>(trans, pp.input, &proof.input, &input)?;
    let iv = pp
        .input
        .normalize_values(input.evaluate(&iq).map_err(convert)?);
    let co = public(pp.coefficients, &proof.coefficients);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&co[i], &ko[i]])
        .chain(std::iter::once(&co[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let prod_claims = packed_relation::verify_deferred_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        &proof.product,
    )
    .map_err(convert)?;
    let decomp_claims = packed_decomposition::canonical::gkr::verify_single_deferred::<F, EF, H, P>(
        trans,
        &cfg.decomposition::<F>()?,
        &CanonicalVerifierOracle {
            parameters: pp.input,
            commitment: &proof.input,
        },
        pp.borrows,
        pp.helper,
        &co[..d]
            .iter()
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect::<Vec<_>>(),
        &proof.decomposition,
    )
    .map_err(convert)?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let ext_shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let subclaim = packed_zero::verify(trans, &ext_shape, &proof.extraction.zero).map_err(convert)?;
    subclaim
        .check(
            &ext_shape,
            &[
                proof.extraction.value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;

    let borrow_len = proof.decomposition.borrow_commitments.len();
    let stage_claims = build_role2_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, iv),
        prod_claims,
        decomp_claims,
        (subclaim.query, proof.extraction.value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 2 + borrow_len);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(ko.iter().map(|k| k.commitment));
    all_roots.push(&proof.input);
    all_roots.extend(proof.decomposition.borrow_commitments.iter());
    pp.coefficients
        .verify_deferred_multi_root(trans, &all_roots, &stage_claims, &proof.role2_opening)
        .map_err(convert)
}

/// Shared-key `K`-gate batched Role-2 key-switch proof:
/// - All `K` gates' Role-2 witness tables share ONE Joint Role-2 Witness Merkle Tree
/// - Preprocessed `ks_key` is opened ONCE across all `K` gates in ONE `role2_opening`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedDeferredBackendProof<O, Rel, Dec, M, Ext> {
    pub gates: Vec<DeferredBackendProof<O, Rel, Dec, (), Ext>>,
    pub role2_opening: M,
}

/// Virtual-Input deferred Role-2 key-switch proof (`Protocol-16`):
/// Eliminates the committed Role-2 `input` table and `packed_linear` subproof completely by
/// authenticating `co[0..d]` directly at the public challenge `iq` and checking
/// `sum_{j=0}^{d-1} B^j * input_digit_evals[j] == input(iq)`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualDeferredBackendProof<F: Field, O, Rel, Dec, M, Ext> {
    pub coefficients: Vec<Commitment<O>>,
    pub input_digit_evals: Vec<Vec<F>>,
    pub product: Rel,
    pub decomposition: Dec,
    pub extraction: Ext,
    pub role2_opening: M,
}

fn usize_to_field_ks<F: Field>(mut n: usize) -> F {
    let mut out = F::zero();
    let mut base = F::one();
    while n > 0 {
        if (n & 1) == 1 {
            out += base;
        }
        n >>= 1;
        if n > 0 {
            base = base + base;
        }
    }
    out
}

fn bind_virtual_input_ntt<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    co: &[Commitment<H::Output>],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    preflight::<F, EF, H, P>(pp, key, acc, a)?;
    let d = key.config.digits::<F>()?;
    if co.len() != d + 1 {
        return Err(error("virtual-input key-switch private source counts"));
    }
    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    trans.append_message(
        b"HasteBoots virtual-input key switch v16",
        &(key, EF::D, contexts, acc, a, b, co),
    );
    Ok(())
}

fn virtual_public_input_query<F, H, P>(
    trans: &mut Transcript<F>,
    pp: &P,
    table: &PackedTable<F>,
) -> Result<Vec<algebra::matrix_weighted::MatrixPair<F>>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    trans.append_message(
        b"canonical key-switch virtual known input v16",
        &(
            pp.context().map_err(convert)?,
            pp.normalize_values(table.values().to_vec()),
        ),
    );
    (0..pp.num_vars())
        .map(|_| {
            challenge_pair(
                &trans.get_vec_challenge(
                    b"canonical key-switch virtual input challenges v16",
                    pp.width(),
                ),
            )
            .map_err(convert)
        })
        .collect()
}

fn build_role2_virtual_stage_claims<F: NTTField>(
    d: usize,
    poly_size: usize,
    borrow_len: usize,
    input_claim: (Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<Vec<F>>),
    prod_claims: packed_relation::DeferredClaims<F>,
    gkr_claims: crate::packed_extension_lookup::canonical::gkr::DeferredClaims<F>,
    ext_claim: (Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<F>),
) -> Result<Vec<DeferredStageClaim<F>>, Error> {
    let key_off = d + 1;
    let borrow_off = 2 * d + 1;

    let (prod_q, prod_v) = prod_claims;
    if prod_v.len() != 2 * d + 1 {
        return Err(error("virtual Role-2 product factor count mismatch"));
    }
    let prod_ev_idx: Vec<usize> = (0..d + 1).collect();
    let prod_key_idx: Vec<usize> = (key_off..key_off + d).collect();
    let mut prod_ev_v = Vec::with_capacity(d + 1);
    let mut prod_key_v = Vec::with_capacity(d);
    for i in 0..d {
        prod_ev_v.push(prod_v[2 * i].clone());
        prod_key_v.push(prod_v[2 * i + 1].clone());
    }
    prod_ev_v.push(prod_v[2 * d].clone());

    let (gkr_reps, gkr_q, gkr_v) = gkr_claims;
    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < d {
                Ok(reg_idx)
            } else if reg_idx - d < borrow_len {
                Ok(borrow_off + (reg_idx - d))
            } else {
                Err(error("virtual Role-2 GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let (iq, iq_digit_evals) = input_claim;
    let (ext_q, ext_v) = ext_claim;
    Ok(vec![
        DeferredStageClaim {
            table_indices: (0..d).collect(),
            queries: vec![iq],
            values_per_table: iq_digit_evals.into_iter().map(|v| vec![v]).collect(),
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: prod_ev_idx,
            queries: prod_q.clone(),
            values_per_table: prod_ev_v,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: prod_key_idx,
            queries: prod_q,
            values_per_table: prod_key_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: gkr_idx,
            queries: gkr_q,
            values_per_table: gkr_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![d],
            queries: vec![ext_q],
            values_per_table: vec![vec![ext_v]],
            ntt_poly_size: None,
        },
    ])
}

#[allow(clippy::too_many_arguments)]
fn prove_virtual_deferred_gkr_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<
    VirtualDeferredBackendProof<
        F,
        H::Output,
        packed_relation::BatchedCanonicalRelationProof<F, ()>,
        packed_decomposition::canonical::gkr::VirtualMultProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        Extraction<F, ()>,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let decomp_cfg = cfg.decomposition::<F>()?;
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let pre_borrows =
        packed_decomposition::canonical::gkr::precompute_single_borrow_tables_from_digits::<F>(
            &decomp_cfg,
            pp.borrows.num_vars(),
            pp.borrows.width(),
            &coefficients[..d],
        )
        .map_err(convert)?;
    let pre_borrow_cnt = pre_borrows.len();

    // Commit ONLY `[coefficients[0..d+1], borrows[0..pre_borrow_cnt]]` in ONE Joint Role-2 Merkle Tree
    // (ZERO `input` table committed!).
    let mut first_group = Vec::with_capacity(d + 1 + pre_borrow_cnt);
    first_group.extend_from_slice(coefficients);
    first_group.extend(pre_borrows);
    let (mut c_all, mut s_all) = pp
        .coefficients
        .commit_group(&first_group, rng)
        .map_err(convert)?;
    drop(first_group);
    let precommitted_borrows = if pre_borrow_cnt > 0 {
        let bc = c_all.split_off(d + 1);
        let bs = s_all.split_off(d + 1);
        Some((bc, bs))
    } else {
        None
    };
    let roots = c_all;
    let states = s_all;

    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = states.iter().map(|s| P::table(s).values()).collect();
    let ev_num_vars = pp.evaluations.num_vars();
    let ev_width = pp.evaluations.width();
    let ev_tables = co_slices
        .par_iter()
        .map(|&vals| {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let mut v = vals.to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(ev_num_vars, ev_width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    bind_virtual_input_ntt::<F, EF, H, P>(trans, pp, key.expected(), &acc, &a, b, &roots)?;
    let iq = virtual_public_input_query::<F, H, P>(trans, pp.input, &input)?;
    let digit_tables: Vec<&PackedTable<F>> = states[..d].iter().map(P::table).collect();
    let raw_digit_evals: Vec<Vec<F>> = digit_tables
        .par_iter()
        .map(|&t| t.evaluate(&iq).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let input_digit_evals: Vec<Vec<F>> = raw_digit_evals
        .into_iter()
        .map(|v| pp.coefficients.normalize_values(v))
        .collect();
    trans.append_message(
        b"canonical key-switch virtual input digit evals v16",
        &input_digit_evals,
    );

    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ko = key.oracles(pp.key)?;
    let bound_factors: Vec<_> = (0..d)
        .flat_map(|i| [co[i].verifier(), ko[i].verifier()])
        .chain(std::iter::once(co[d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..d)
        .flat_map(|i| [&ev_tables[i], ko[i].table()])
        .chain(std::iter::once(&ev_tables[d]))
        .collect();
    let (product, prod_claims) = packed_relation::prove_deferred_virtual_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(ev_num_vars, ev_width, d),
        &bound_factors,
        &eval_factors,
        &mut packed_relation::ProverStatistics::default(),
    )
    .map_err(convert)?;
    drop(eval_factors);
    drop(ev_tables);

    let (decomposition, borrow_states, gkr_claims) =
        packed_decomposition::canonical::gkr::prove_single_virtual_deferred_precommitted_with_statistics::<
            F,
            EF,
            H,
            P,
            R,
        >(
            trans,
            &decomp_cfg,
            pp.borrows,
            pp.helper,
            &co[..d].iter().collect::<Vec<_>>(),
            precommitted_borrows,
            &mut crate::packed_extension_lookup::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)?;

    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let ext_shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
        trans,
        &ext_shape,
        &[co[d].table(), &mask, &target],
    )
    .map_err(convert)?;
    drop(co);
    let value = pp.coefficients.normalize_values(terminals[0].clone());
    subclaim
        .check(
            &ext_shape,
            &[
                value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;

    let borrow_len = decomposition.borrow_commitments.len();
    let stage_claims = build_role2_virtual_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, input_digit_evals.clone()),
        prod_claims,
        gkr_claims,
        (subclaim.query, value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 1 + borrow_len);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(2 * d + 1 + borrow_len);
    for (c, st) in roots.iter().zip(&states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    for (c, st) in decomposition.borrow_commitments.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    let role2_opening = pp
        .coefficients
        .open_deferred_multi_root(trans, &all_roots, &all_states, &stage_claims)
        .map_err(convert)?;
    drop(all_roots);
    drop(all_states);
    drop(ko);
    P::drop_states(states.into_iter().chain(borrow_states).collect());

    Ok(VirtualDeferredBackendProof {
        coefficients: roots,
        input_digit_evals,
        product,
        decomposition,
        extraction: Extraction {
            zero,
            value,
            opening: (),
        },
        role2_opening,
    })
}

fn verify_virtual_deferred_gkr_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &VirtualDeferredBackendProof<
        F,
        H::Output,
        packed_relation::BatchedCanonicalRelationProof<F, ()>,
        packed_decomposition::canonical::gkr::VirtualMultProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        Extraction<F, ()>,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    check_uniform_role2_context::<F, H, P>(pp)?;
    bind_virtual_input_ntt::<F, EF, H, P>(trans, pp, key, &acc, &a, b, &proof.coefficients)?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    let width = pp.coefficients.width();
    if proof.input_digit_evals.len() != d
        || proof.input_digit_evals.iter().any(|v| v.len() != width)
    {
        return Err(error("virtual key-switch input digit eval counts or widths"));
    }
    for v in &proof.input_digit_evals {
        pp.coefficients.validate_values(v).map_err(convert)?;
    }
    pp.coefficients
        .validate_values(&proof.extraction.value)
        .map_err(convert)?;

    let decomp_cfg = cfg.decomposition::<F>()?;
    let radix = usize_to_field_ks::<F>(decomp_cfg.radix().map_err(convert)?);
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let iq = virtual_public_input_query::<F, H, P>(trans, pp.input, &input)?;
    trans.append_message(
        b"canonical key-switch virtual input digit evals v16",
        &proof.input_digit_evals,
    );
    let iv = pp
        .input
        .normalize_values(input.evaluate(&iq).map_err(convert)?);
    let mut recon = vec![F::zero(); width];
    let mut power = F::one();
    for dv in &proof.input_digit_evals {
        for lane in 0..width {
            recon[lane] += power * dv[lane];
        }
        power *= radix;
    }
    let recon = pp.input.normalize_values(recon);
    if recon != iv {
        return Err(error(
            "virtual key-switch radix reconstruction mismatch against final_accumulator",
        ));
    }

    let co = public(pp.coefficients, &proof.coefficients);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&co[i], &ko[i]])
        .chain(std::iter::once(&co[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let prod_claims = packed_relation::verify_deferred_canonical::<F, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        &proof.product,
    )
    .map_err(convert)?;
    let gkr_claims =
        packed_decomposition::canonical::gkr::verify_single_virtual_deferred::<F, EF, H, P>(
            trans,
            &decomp_cfg,
            pp.borrows,
            pp.helper,
            &co[..d]
                .iter()
                .map(|s| CanonicalVerifierOracle {
                    parameters: s.parameters,
                    commitment: s.commitment,
                })
                .collect::<Vec<_>>(),
            &proof.decomposition,
        )
        .map_err(convert)?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let ext_shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let subclaim = packed_zero::verify(trans, &ext_shape, &proof.extraction.zero).map_err(convert)?;
    subclaim
        .check(
            &ext_shape,
            &[
                proof.extraction.value.clone(),
                mask.evaluate(&subclaim.query).map_err(convert)?,
                target.evaluate(&subclaim.query).map_err(convert)?,
            ],
        )
        .map_err(convert)?;

    let borrow_len = proof.decomposition.borrow_commitments.len();
    let stage_claims = build_role2_virtual_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, proof.input_digit_evals.clone()),
        prod_claims,
        gkr_claims,
        (subclaim.query, proof.extraction.value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 1 + borrow_len);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(ko.iter().map(|k| k.commitment));
    all_roots.extend(proof.decomposition.borrow_commitments.iter());
    pp.coefficients
        .verify_deferred_multi_root(trans, &all_roots, &stage_claims, &proof.role2_opening)
        .map_err(convert)
}

/// 3-challenge Shared-Key Linearly Folded Virtual-NTT Relation Proof (`Protocol-16` Multi-PBS):
/// Collapses `K` shared-key Hadamard / Key-Switch Product relations into `min(K, 3)` (`1` for `K=1`,
/// `3` for `K >= 2`, soundness error `<= ((K-1)/p)^3 < 2^{-162}`) Virtual-NTT ZeroChecks!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SharedKeyFoldedRelationProof<F> {
    /// `num_folds` (`1` when `K == 1`, `3` when `K >= 2`) Packed ZeroCheck proofs.
    pub checks: Vec<ZeroProof<F>>,
    /// Shared-key terminal evaluations `key_values[key_idx][fold_idx][lane]`.
    pub key_values: Vec<Vec<Vec<F>>>,
    /// Per-gate Virtual-NTT evaluations `gate_coeff_ntt_values[gate][co_idx][fold_idx][lane]`.
    pub gate_coeff_ntt_values: Vec<Vec<Vec<Vec<F>>>>,
}

/// Fused `K`-gate Virtual-Input Role-2 key-switch proof (`Protocol-16` Multi-PBS):
/// - ONE Joint Role-2 Witness Merkle Tree (`26 * K` tables; ZERO `input` commitments!)
/// - ONE 3-challenge Shared-Key Folded Product proof (`<= 3` ZeroChecks instead of `K`!)
/// - ONE Cross-Gate Fused `(11 + ceil(log2(K)))`-layer Multiplicative-GKR proof
/// - ONE `role2_opening` opening `ks_key` ONCE across the entire `K`-gate batch!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedVirtualFusedBackendProof<F: Field, EF: Field, O, M> {
    pub coefficients_per_gate: Vec<Vec<Commitment<O>>>,
    pub input_digit_evals_per_gate: Vec<Vec<Vec<F>>>,
    pub fused_product: SharedKeyFoldedRelationProof<F>,
    pub fused_decomposition:
        packed_decomposition::canonical::gkr::FusedBatchVirtualMultProof<F, EF, O>,
    pub extractions_per_gate: Vec<Extraction<F, ()>>,
    pub role2_opening: M,
}

#[inline]
fn remap_role2_virtual_batch_co_or_borrow(
    g: usize,
    d: usize,
    borrow_len: usize,
    local_idx: usize,
) -> usize {
    let gate_witness_len = d + 1 + borrow_len;
    g * gate_witness_len + local_idx
}

fn build_fold_tau_powers<F: Field>(
    trans: &mut Transcript<F>,
    num_gates: usize,
    ext_deg: usize,
) -> Vec<Vec<F>> {
    if num_gates <= 1 {
        return vec![vec![F::one(); num_gates]];
    }
    let num_taus = if ext_deg >= 6 { 6 } else { 3 };
    let taus = trans.get_vec_challenge(b"HasteBoots shared-key fold taus v16", num_taus);
    taus.into_iter()
        .map(|tau| {
            let mut pows = Vec::with_capacity(num_gates);
            let mut cur = F::one();
            for _ in 0..num_gates {
                pows.push(cur);
                cur *= tau;
            }
            pows
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_batch_virtual_fused_gkr_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    coefficients_per_gate: &[Vec<PackedTable<F>>],
    rng: &mut R,
) -> Result<BatchedVirtualFusedBackendProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_monomial::canonical::VirtualNttQueryPlan;
    let num_gates = accs.len();
    if num_gates == 0
        || as_slice.len() != num_gates
        || bs_slice.len() != num_gates
        || coefficients_per_gate.len() != num_gates
    {
        return Err(error("fused batched key-switch gate count mismatch"));
    }
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let width = pp.coefficients.width();
    let num_vars = pp.coefficients.num_vars();

    let mut norm_accs = Vec::with_capacity(num_gates);
    let mut norm_as = Vec::with_capacity(num_gates);
    let mut norm_bs = Vec::with_capacity(num_gates);
    let mut inputs = Vec::with_capacity(num_gates);
    let mut pre_borrow_cnt = 0usize;
    let mut all_first_group = Vec::new();

    for g in 0..num_gates {
        let acc = pp.coefficients.normalize_values(accs[g].to_vec());
        let a = pp.coefficients.normalize_values(as_slice[g].to_vec());
        let b = pp.coefficients.normalize_values(vec![bs_slice[g]])[0];
        preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
        let coeffs = &coefficients_per_gate[g];
        if coeffs.len() != d + 1
            || coeffs
                .iter()
                .any(|t| t.num_vars() != num_vars || t.width() != width)
        {
            return Err(error("private coefficient source count or dimensions"));
        }
        let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
        let pre_borrows =
            packed_decomposition::canonical::gkr::precompute_single_borrow_tables_from_digits::<F>(
                &decomp_cfg,
                pp.borrows.num_vars(),
                pp.borrows.width(),
                &coeffs[..d],
            )
            .map_err(convert)?;
        if g == 0 {
            pre_borrow_cnt = pre_borrows.len();
            all_first_group.reserve(num_gates * (d + 1 + pre_borrow_cnt));
        } else if pre_borrows.len() != pre_borrow_cnt {
            return Err(error("inconsistent Role-2 borrow table count across gates"));
        }
        all_first_group.extend_from_slice(coeffs);
        all_first_group.extend(pre_borrows);
        norm_accs.push(acc);
        norm_as.push(a);
        norm_bs.push(b);
        inputs.push(input);
    }

    let (all_commits, all_states_owned) = pp
        .coefficients
        .commit_group(&all_first_group, rng)
        .map_err(convert)?;
    drop(all_first_group);

    let gate_witness_len = d + 1 + pre_borrow_cnt;
    let mut gate_co_commits = Vec::with_capacity(num_gates);
    let mut gate_borrow_commits = Vec::with_capacity(num_gates);
    for chunk in all_commits.chunks_exact(gate_witness_len) {
        gate_co_commits.push(chunk[..d + 1].to_vec());
        gate_borrow_commits.push(chunk[d + 1..].to_vec());
    }

    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    trans.append_message(
        b"HasteBoots Fused Batched Virtual-Input Role-2 v16",
        &(
            num_gates as u64,
            key.expected(),
            EF::D,
            contexts,
            &norm_accs,
            &norm_as,
            &norm_bs,
            &gate_co_commits,
            &gate_borrow_commits,
        ),
    );

    // 1. Virtual-Input challenge queries & direct `co_g[0..d]` evaluations (ZERO `input` commitments, ZERO `packed_linear`!).
    let mut iqs = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        iqs.push(virtual_public_input_query::<F, H, P>(
            trans,
            pp.input,
            &inputs[g],
        )?);
    }
    let gate_digit_tables: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            (0..d).map(|j| P::table(&all_states_owned[base + j])).collect()
        })
        .collect();
    let raw_input_evals: Vec<Vec<Vec<F>>> = gate_digit_tables
        .par_iter()
        .zip(iqs.par_iter())
        .map(|(dt, iq)| {
            dt.iter()
                .map(|&t| t.evaluate(iq).map_err(convert))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let input_digit_evals_per_gate: Vec<Vec<Vec<F>>> = raw_input_evals
        .into_iter()
        .map(|gv| {
            gv.into_iter()
                .map(|v| pp.coefficients.normalize_values(v))
                .collect()
        })
        .collect();
    trans.append_message(
        b"HasteBoots fused Role-2 virtual input digit evals v16",
        &input_digit_evals_per_gate,
    );

    // 2. 3-Challenge (6-Challenge for PQ-128 E_6) Shared-Key Folded Product.
    let ko = key.oracles(pp.key)?;
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let tau_powers = build_fold_tau_powers(trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let prod_shape = product_shape_dimensions(pp.evaluations.num_vars(), width, d);
    let table_len = (1usize << num_vars) * width;

    let gate_co_tables: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            (0..d + 1)
                .map(|i| P::table(&all_states_owned[base + i]))
                .collect()
        })
        .collect();

    let mut prod_checks = Vec::with_capacity(num_folds);
    let mut prod_queries = Vec::with_capacity(num_folds);
    let mut key_values: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_folds); d];

    for c in 0..num_folds {
        let tp = &tau_powers[c];
        let folded_ev: Vec<PackedTable<F>> = (0..d + 1)
            .into_par_iter()
            .map(|i| {
                let mut v = vec![F::zero(); table_len];
                for g in 0..num_gates {
                    let scale = tp[g];
                    let src = gate_co_tables[g][i].values();
                    for (dst, &s) in v.iter_mut().zip(src.iter()) {
                        *dst += scale * s;
                    }
                }
                let native = F::get_ntt_table(log_n).map_err(convert)?;
                for poly in v.chunks_exact_mut(cfg.n) {
                    native.transform_slice(poly);
                }
                PackedTable::new(num_vars, width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let eval_factors: Vec<&PackedTable<F>> = (0..d)
            .flat_map(|i| [&folded_ev[i], ko[i].table()])
            .chain(std::iter::once(&folded_ev[d]))
            .collect();
        let (zero, subclaim, terminals) =
            packed_zero::prove_with_borrowed_terminal_values(trans, &prod_shape, &eval_factors)
                .map_err(convert)?;
        for i in 0..d {
            key_values[i].push(pp.key.normalize_values(terminals[2 * i + 1].clone()));
        }
        prod_checks.push(zero);
        prod_queries.push(subclaim.query);
    }

    let prod_plans: Vec<VirtualNttQueryPlan<F>> = prod_queries
        .iter()
        .map(|q| VirtualNttQueryPlan::new(cfg.n, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let raw_gate_co_ntt: Vec<Vec<Vec<Vec<F>>>> = gate_co_tables
        .par_iter()
        .map(|gt| {
            gt.iter()
                .map(|&t| {
                    prod_plans
                        .iter()
                        .map(|pl| pl.evaluate(t).map_err(convert))
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let gate_coeff_ntt_values: Vec<Vec<Vec<Vec<F>>>> = raw_gate_co_ntt
        .into_iter()
        .map(|gt| {
            gt.into_iter()
                .map(|it| {
                    it.into_iter()
                        .map(|v| pp.coefficients.normalize_values(v))
                        .collect()
                })
                .collect()
        })
        .collect();
    trans.append_message(
        b"HasteBoots fused Role-2 shared-key product evals v16",
        &(&key_values, &gate_coeff_ntt_values),
    );
    let fused_product = SharedKeyFoldedRelationProof {
        checks: prod_checks,
        key_values: key_values.clone(),
        gate_coeff_ntt_values: gate_coeff_ntt_values.clone(),
    };

    // 3. Cross-Gate Fused `(11 + ceil(log2(K)))`-layer Role-2 Multiplicative-GKR!
    let all_co_oracles: Vec<Vec<CanonicalProverOracle<'_, F, H, P>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            oracles::<F, H, P>(
                pp.coefficients,
                &gate_co_commits[g],
                &all_states_owned[base..base + d + 1],
            )
        })
        .collect();
    let digits_refs_per_gate: Vec<Vec<&CanonicalProverOracle<'_, F, H, P>>> = all_co_oracles
        .iter()
        .map(|co| co[..d].iter().collect())
        .collect();
    let borrow_tables_per_gate: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len + d + 1;
            (0..pre_borrow_cnt)
                .map(|b| P::table(&all_states_owned[base + b]))
                .collect()
        })
        .collect();
    let (fused_decomposition, shared_gkr_query) =
        packed_decomposition::canonical::gkr::prove_batch_single_virtual_fused_deferred::<
            F,
            EF,
            H,
            P,
            R,
        >(
            trans,
            &decomp_cfg,
            pp.coefficients,
            &digits_refs_per_gate,
            gate_borrow_commits,
            &borrow_tables_per_gate,
            &mut crate::packed_extension_lookup::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)?;
    drop(digits_refs_per_gate);

    // 4. Per-gate lightweight 9-var extraction ZeroChecks (`< 0.1 ms` total!).
    let ext_shape = extraction_shape_dimensions(num_vars, width);
    let mut extractions_per_gate = Vec::with_capacity(num_gates);
    let mut ext_queries = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let (mask, target) = extraction_tables_dimensions(
            num_vars,
            width,
            cfg,
            &norm_accs[g],
            &norm_as[g],
            norm_bs[g],
        )?;
        let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
            trans,
            &ext_shape,
            &[all_co_oracles[g][d].table(), &mask, &target],
        )
        .map_err(convert)?;
        let value = pp.coefficients.normalize_values(terminals[0].clone());
        subclaim
            .check(
                &ext_shape,
                &[
                    value.clone(),
                    mask.evaluate(&subclaim.query).map_err(convert)?,
                    target.evaluate(&subclaim.query).map_err(convert)?,
                ],
            )
            .map_err(convert)?;
        ext_queries.push(subclaim.query);
        extractions_per_gate.push(Extraction {
            zero,
            value,
            opening: (),
        });
    }
    drop(all_co_oracles);

    // 5. Assemble compact deferred Role-2 stage claims and execute ONE `role2_opening`!
    let key_base = num_gates * gate_witness_len;
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::with_capacity(2 * num_gates + 3);

    // (a) Per-gate virtual input reconstruction claims at `iqs[g]`.
    for g in 0..num_gates {
        all_stage_claims.push(DeferredStageClaim {
            table_indices: (0..d)
                .map(|j| remap_role2_virtual_batch_co_or_borrow(g, d, pre_borrow_cnt, j))
                .collect(),
            queries: vec![iqs[g].clone()],
            values_per_table: input_digit_evals_per_gate[g]
                .iter()
                .cloned()
                .map(|v| vec![v])
                .collect(),
            ntt_poly_size: None,
        });
    }

    // (b) ONE shared-query Virtual-NTT product stage across ALL `K * (d + 1)` `co_g` tables (`<= 3` queries!)
    //     + ONE shared-query `ks_key` stage (`<= 3` queries!).
    let mut prod_co_indices = Vec::with_capacity(num_gates * (d + 1));
    let mut prod_co_vals = Vec::with_capacity(num_gates * (d + 1));
    for g in 0..num_gates {
        for i in 0..d + 1 {
            prod_co_indices.push(remap_role2_virtual_batch_co_or_borrow(
                g,
                d,
                pre_borrow_cnt,
                i,
            ));
            prod_co_vals.push(gate_coeff_ntt_values[g][i].clone());
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: prod_co_indices,
        queries: prod_queries.clone(),
        values_per_table: prod_co_vals,
        ntt_poly_size: Some(cfg.n),
    });
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + d).collect(),
        queries: prod_queries,
        values_per_table: key_values,
        ntt_poly_size: None,
    });

    // (c) ONE single shared-query fused GKR stage across ALL `K * (d + pre_borrow_cnt)` digit & borrow tables!
    let mut gkr_indices = Vec::with_capacity(num_gates * (d + pre_borrow_cnt));
    let mut gkr_vals = Vec::with_capacity(num_gates * (d + pre_borrow_cnt));
    for g in 0..num_gates {
        for j in 0..d {
            gkr_indices.push(remap_role2_virtual_batch_co_or_borrow(
                g,
                d,
                pre_borrow_cnt,
                j,
            ));
            gkr_vals.push(vec![fused_decomposition.per_gate_evals[g][j].clone()]);
        }
        for b in 0..pre_borrow_cnt {
            gkr_indices.push(remap_role2_virtual_batch_co_or_borrow(
                g,
                d,
                pre_borrow_cnt,
                d + 1 + b,
            ));
            gkr_vals.push(vec![fused_decomposition.per_gate_evals[g][d + b].clone()]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: vec![shared_gkr_query],
        values_per_table: gkr_vals,
        ntt_poly_size: None,
    });

    // (d) Per-gate extraction claims on `co_g[d]`.
    for g in 0..num_gates {
        all_stage_claims.push(DeferredStageClaim {
            table_indices: vec![remap_role2_virtual_batch_co_or_borrow(
                g,
                d,
                pre_borrow_cnt,
                d,
            )],
            queries: vec![ext_queries[g].clone()],
            values_per_table: vec![vec![extractions_per_gate[g].value.clone()]],
            ntt_poly_size: None,
        });
    }

    let total_role2_tables = key_base + d;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_role2_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_role2_tables);
    for (c, st) in all_commits.iter().zip(&all_states_owned) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    let role2_opening = pp
        .coefficients
        .open_deferred_multi_root(trans, &all_roots, &all_states, &all_stage_claims)
        .map_err(convert)?;
    drop(all_roots);
    drop(all_states);
    drop(ko);
    P::drop_states(all_states_owned);

    Ok(BatchedVirtualFusedBackendProof {
        coefficients_per_gate: gate_co_commits,
        input_digit_evals_per_gate,
        fused_product,
        fused_decomposition,
        extractions_per_gate,
        role2_opening,
    })
}

pub(crate) fn verify_batch_virtual_fused_gkr_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    proof: &BatchedVirtualFusedBackendProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = accs.len();
    if num_gates == 0
        || as_slice.len() != num_gates
        || bs_slice.len() != num_gates
        || proof.coefficients_per_gate.len() != num_gates
        || proof.input_digit_evals_per_gate.len() != num_gates
        || proof.extractions_per_gate.len() != num_gates
        || proof
            .fused_decomposition
            .borrow_commitments_per_gate
            .len()
            != num_gates
    {
        return Err(error("fused batched key-switch proof gate count mismatch"));
    }
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let radix = usize_to_field_ks::<F>(decomp_cfg.radix().map_err(convert)?);
    let width = pp.coefficients.width();
    let num_vars = pp.coefficients.num_vars();
    let ko = public_oracles::<F, H, P>(pp.key, key)?;

    let mut norm_accs = Vec::with_capacity(num_gates);
    let mut norm_as = Vec::with_capacity(num_gates);
    let mut norm_bs = Vec::with_capacity(num_gates);
    let mut inputs = Vec::with_capacity(num_gates);
    let borrow_len = proof.fused_decomposition.borrow_commitments_per_gate[0].len();

    for g in 0..num_gates {
        let acc = pp.coefficients.normalize_values(accs[g].to_vec());
        let a = pp.coefficients.normalize_values(as_slice[g].to_vec());
        let b = pp.coefficients.normalize_values(vec![bs_slice[g]])[0];
        preflight::<F, EF, H, P>(pp, key, &acc, &a)?;
        if proof.coefficients_per_gate[g].len() != d + 1
            || proof.fused_decomposition.borrow_commitments_per_gate[g].len() != borrow_len
            || proof.input_digit_evals_per_gate[g].len() != d
            || proof.input_digit_evals_per_gate[g]
                .iter()
                .any(|v| v.len() != width)
        {
            return Err(error("fused batched key-switch per-gate counts or widths"));
        }
        for v in &proof.input_digit_evals_per_gate[g] {
            pp.coefficients.validate_values(v).map_err(convert)?;
        }
        pp.coefficients
            .validate_values(&proof.extractions_per_gate[g].value)
            .map_err(convert)?;
        inputs.push(input_dimensions(
            pp.input.num_vars(),
            pp.input.width(),
            cfg,
            &acc,
        )?);
        norm_accs.push(acc);
        norm_as.push(a);
        norm_bs.push(b);
    }

    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    trans.append_message(
        b"HasteBoots Fused Batched Virtual-Input Role-2 v16",
        &(
            num_gates as u64,
            key,
            EF::D,
            contexts,
            &norm_accs,
            &norm_as,
            &norm_bs,
            &proof.coefficients_per_gate,
            &proof.fused_decomposition.borrow_commitments_per_gate,
        ),
    );

    // 1. Verify Virtual-Input reconstructions against `final_accumulator` (`norm_accs[g]`)!
    let mut iqs = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        iqs.push(virtual_public_input_query::<F, H, P>(
            trans,
            pp.input,
            &inputs[g],
        )?);
    }
    trans.append_message(
        b"HasteBoots fused Role-2 virtual input digit evals v16",
        &proof.input_digit_evals_per_gate,
    );
    for g in 0..num_gates {
        let iv = pp
            .input
            .normalize_values(inputs[g].evaluate(&iqs[g]).map_err(convert)?);
        let mut recon = vec![F::zero(); width];
        let mut power = F::one();
        for dv in &proof.input_digit_evals_per_gate[g] {
            for lane in 0..width {
                recon[lane] += power * dv[lane];
            }
            power *= radix;
        }
        if pp.input.normalize_values(recon) != iv {
            return Err(error(
                "fused Role-2 virtual input reconstruction mismatch against final_accumulator",
            ));
        }
    }

    // 2. Verify 3-Challenge (6-Challenge for PQ-128 E_6) Shared-Key Folded Product!
    let tau_powers = build_fold_tau_powers(trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let fp = &proof.fused_product;
    if fp.checks.len() != num_folds
        || fp.key_values.len() != d
        || fp
            .key_values
            .iter()
            .any(|kv| kv.len() != num_folds || kv.iter().any(|v| v.len() != width))
        || fp.gate_coeff_ntt_values.len() != num_gates
        || fp.gate_coeff_ntt_values.iter().any(|gt| {
            gt.len() != d + 1
                || gt
                    .iter()
                    .any(|it| it.len() != num_folds || it.iter().any(|v| v.len() != width))
        })
    {
        return Err(error("fused Role-2 product proof shape mismatch"));
    }
    for kv in &fp.key_values {
        for v in kv {
            pp.key.validate_values(v).map_err(convert)?;
        }
    }
    for gt in &fp.gate_coeff_ntt_values {
        for it in gt {
            for v in it {
                pp.coefficients.validate_values(v).map_err(convert)?;
            }
        }
    }

    let prod_shape = product_shape_dimensions(pp.evaluations.num_vars(), width, d);
    let mut prod_queries = Vec::with_capacity(num_folds);
    for c in 0..num_folds {
        let subclaim = packed_zero::verify(trans, &prod_shape, &fp.checks[c]).map_err(convert)?;
        let tp = &tau_powers[c];
        let mut folded_ev_vals = Vec::with_capacity(d + 1);
        for i in 0..d + 1 {
            let mut acc_v = vec![F::zero(); width];
            for g in 0..num_gates {
                let scale = tp[g];
                let gv = &fp.gate_coeff_ntt_values[g][i][c];
                for lane in 0..width {
                    acc_v[lane] += scale * gv[lane];
                }
            }
            folded_ev_vals.push(pp.coefficients.normalize_values(acc_v));
        }
        let mut full_terminals = Vec::with_capacity(2 * d + 1);
        for i in 0..d {
            full_terminals.push(folded_ev_vals[i].clone());
            full_terminals.push(fp.key_values[i][c].clone());
        }
        full_terminals.push(folded_ev_vals[d].clone());
        subclaim
            .check(&prod_shape, &full_terminals)
            .map_err(convert)?;
        prod_queries.push(subclaim.query);
    }
    trans.append_message(
        b"HasteBoots fused Role-2 shared-key product evals v16",
        &(&fp.key_values, &fp.gate_coeff_ntt_values),
    );

    // 3. Verify Cross-Gate Fused Role-2 Multiplicative-GKR!
    let shared_gkr_query =
        packed_decomposition::canonical::gkr::verify_batch_single_virtual_fused_deferred::<
            F,
            EF,
            H,
            P,
        >(
            trans,
            &decomp_cfg,
            pp.coefficients,
            num_gates,
            &proof.fused_decomposition,
        )
        .map_err(convert)?;

    // 4. Verify per-gate extraction ZeroChecks!
    let ext_shape = extraction_shape_dimensions(num_vars, width);
    let mut ext_queries = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let (mask, target) = extraction_tables_dimensions(
            num_vars,
            width,
            cfg,
            &norm_accs[g],
            &norm_as[g],
            norm_bs[g],
        )?;
        let subclaim = packed_zero::verify(trans, &ext_shape, &proof.extractions_per_gate[g].zero)
            .map_err(convert)?;
        subclaim
            .check(
                &ext_shape,
                &[
                    proof.extractions_per_gate[g].value.clone(),
                    mask.evaluate(&subclaim.query).map_err(convert)?,
                    target.evaluate(&subclaim.query).map_err(convert)?,
                ],
            )
            .map_err(convert)?;
        ext_queries.push(subclaim.query);
    }

    // 5. Verify single `role2_opening`!
    let gate_witness_len = d + 1 + borrow_len;
    let key_base = num_gates * gate_witness_len;
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::with_capacity(2 * num_gates + 3);
    for g in 0..num_gates {
        all_stage_claims.push(DeferredStageClaim {
            table_indices: (0..d)
                .map(|j| remap_role2_virtual_batch_co_or_borrow(g, d, borrow_len, j))
                .collect(),
            queries: vec![iqs[g].clone()],
            values_per_table: proof.input_digit_evals_per_gate[g]
                .iter()
                .cloned()
                .map(|v| vec![v])
                .collect(),
            ntt_poly_size: None,
        });
    }
    let mut prod_co_indices = Vec::with_capacity(num_gates * (d + 1));
    let mut prod_co_vals = Vec::with_capacity(num_gates * (d + 1));
    for g in 0..num_gates {
        for i in 0..d + 1 {
            prod_co_indices.push(remap_role2_virtual_batch_co_or_borrow(g, d, borrow_len, i));
            prod_co_vals.push(fp.gate_coeff_ntt_values[g][i].clone());
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: prod_co_indices,
        queries: prod_queries.clone(),
        values_per_table: prod_co_vals,
        ntt_poly_size: Some(cfg.n),
    });
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + d).collect(),
        queries: prod_queries,
        values_per_table: fp.key_values.clone(),
        ntt_poly_size: None,
    });
    let mut gkr_indices = Vec::with_capacity(num_gates * (d + borrow_len));
    let mut gkr_vals = Vec::with_capacity(num_gates * (d + borrow_len));
    for g in 0..num_gates {
        for j in 0..d {
            gkr_indices.push(remap_role2_virtual_batch_co_or_borrow(g, d, borrow_len, j));
            gkr_vals.push(vec![proof.fused_decomposition.per_gate_evals[g][j].clone()]);
        }
        for b in 0..borrow_len {
            gkr_indices.push(remap_role2_virtual_batch_co_or_borrow(
                g,
                d,
                borrow_len,
                d + 1 + b,
            ));
            gkr_vals.push(vec![
                proof.fused_decomposition.per_gate_evals[g][d + b].clone(),
            ]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: vec![shared_gkr_query],
        values_per_table: gkr_vals,
        ntt_poly_size: None,
    });
    for g in 0..num_gates {
        all_stage_claims.push(DeferredStageClaim {
            table_indices: vec![remap_role2_virtual_batch_co_or_borrow(g, d, borrow_len, d)],
            queries: vec![ext_queries[g].clone()],
            values_per_table: vec![vec![proof.extractions_per_gate[g].value.clone()]],
            ntt_poly_size: None,
        });
    }

    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(key_base + d);
    for g in 0..num_gates {
        all_roots.extend(proof.coefficients_per_gate[g].iter());
        all_roots.extend(
            proof.fused_decomposition.borrow_commitments_per_gate[g].iter(),
        );
    }
    all_roots.extend(ko.iter().map(|k| k.commitment));
    pp.coefficients
        .verify_deferred_multi_root(trans, &all_roots, &all_stage_claims, &proof.role2_opening)
        .map_err(convert)
}

#[inline]
fn remap_role2_batch_idx(g: usize, d: usize, borrow_len: usize, num_gates: usize, idx: usize) -> usize {
    let gate_witness_len = d + 2 + borrow_len;
    let base_g = g * gate_witness_len;
    let key_base = num_gates * gate_witness_len;
    if idx < d + 1 {
        base_g + idx
    } else if idx < 2 * d + 1 {
        key_base + (idx - (d + 1))
    } else if idx == 2 * d + 1 {
        base_g + (d + 1)
    } else {
        base_g + (d + 2) + (idx - (2 * d + 2))
    }
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn prove_batch_deferred_gkr_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    coefficients_per_gate: &[Vec<PackedTable<F>>],
    rng: &mut R,
) -> Result<
    BatchedDeferredBackendProof<
        H::Output,
        packed_relation::BatchedCanonicalRelationProof<F, ()>,
        packed_decomposition::canonical::gkr::MultProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        Extraction<F, ()>,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let num_gates = accs.len();
    if num_gates == 0
        || as_slice.len() != num_gates
        || bs_slice.len() != num_gates
        || coefficients_per_gate.len() != num_gates
    {
        return Err(error("batched key-switch gate count mismatch"));
    }
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    let decomp_cfg = cfg.decomposition::<F>()?;

    let mut norm_accs = Vec::with_capacity(num_gates);
    let mut norm_as = Vec::with_capacity(num_gates);
    let mut norm_bs = Vec::with_capacity(num_gates);
    let mut inputs = Vec::with_capacity(num_gates);
    let mut pre_borrow_cnt = 0usize;
    let mut all_first_group = Vec::new();

    for g in 0..num_gates {
        let acc = pp.coefficients.normalize_values(accs[g].to_vec());
        let a = pp.coefficients.normalize_values(as_slice[g].to_vec());
        let b = pp.coefficients.normalize_values(vec![bs_slice[g]])[0];
        preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
        let coeffs = &coefficients_per_gate[g];
        if coeffs.len() != d + 1
            || coeffs.iter().any(|t| {
                t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
            })
        {
            return Err(error("private coefficient source count or dimensions"));
        }
        let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
        let pre_borrows = packed_decomposition::canonical::gkr::precompute_single_borrow_tables::<F>(
            &decomp_cfg,
            pp.borrows.num_vars(),
            pp.borrows.width(),
            &input,
            &coeffs[..d],
        )
        .map_err(convert)?;
        if g == 0 {
            pre_borrow_cnt = pre_borrows.len();
            all_first_group.reserve(num_gates * (d + 2 + pre_borrow_cnt));
        } else if pre_borrows.len() != pre_borrow_cnt {
            return Err(error("inconsistent Role-2 borrow table count across gates"));
        }
        all_first_group.extend_from_slice(coeffs);
        all_first_group.push(input.clone());
        all_first_group.extend(pre_borrows);
        norm_accs.push(acc);
        norm_as.push(a);
        norm_bs.push(b);
        inputs.push(input);
    }

    let (all_commits, all_states_owned) = pp
        .coefficients
        .commit_group(&all_first_group, rng)
        .map_err(convert)?;
    drop(all_first_group);

    let gate_witness_len = d + 2 + pre_borrow_cnt;
    let mut c_iter = all_commits.into_iter();
    let mut s_iter = all_states_owned.into_iter();
    let ko = key.oracles(pp.key)?;
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let ev_num_vars = pp.evaluations.num_vars();
    let ev_width = pp.evaluations.width();

    trans.append_message(
        b"packed canonical batched deferred virtual-ntt key switch v1",
        &(num_gates as u64),
    );

    let mut gate_proofs = Vec::with_capacity(num_gates);
    let mut kept_commits: Vec<Commitment<H::Output>> = Vec::with_capacity(num_gates * gate_witness_len);
    let mut kept_states: Vec<P::State> = Vec::with_capacity(num_gates * gate_witness_len);
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::new();
    let mut shared_key_queries = Vec::with_capacity(num_gates);
    let mut shared_key_vals: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_gates); d];

    for g in 0..num_gates {
        let mut gc: Vec<_> = c_iter.by_ref().take(gate_witness_len).collect();
        let mut gs: Vec<_> = s_iter.by_ref().take(gate_witness_len).collect();
        let pre_bc = gc.split_off(d + 2);
        let pre_bs = gs.split_off(d + 2);
        let input_root = gc.pop().unwrap();
        let input_state = gs.pop().unwrap();
        let roots = gc;
        let states = gs;

        let co_slices: Vec<&[F]> = states.iter().map(|s| P::table(s).values()).collect();
        let ev_tables = co_slices
            .par_iter()
            .map(|&vals| {
                let native = F::get_ntt_table(log_n).map_err(convert)?;
                let mut v = vals.to_vec();
                for poly in v.chunks_exact_mut(cfg.n) {
                    native.transform_slice(poly);
                }
                PackedTable::new(ev_num_vars, ev_width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;

        bind_virtual_ntt::<F, EF, H, P>(
            trans,
            pp,
            key.expected(),
            &norm_accs[g],
            &norm_as[g],
            norm_bs[g],
            &roots,
            &input_root,
        )?;
        let iq = public_input_query::<F, H, P>(trans, pp.input, &input_root, &inputs[g])?;
        let iv = pp
            .input
            .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
        let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
        let bound_factors: Vec<_> = (0..d)
            .flat_map(|i| [co[i].verifier(), ko[i].verifier()])
            .chain(std::iter::once(co[d].verifier()))
            .collect();
        let eval_factors: Vec<&PackedTable<F>> = (0..d)
            .flat_map(|i| [&ev_tables[i], ko[i].table()])
            .chain(std::iter::once(&ev_tables[d]))
            .collect();
        let (product, prod_claims) = packed_relation::prove_deferred_virtual_canonical::<F, H, P>(
            trans,
            &product_shape_dimensions(ev_num_vars, ev_width, d),
            &bound_factors,
            &eval_factors,
            &mut packed_relation::ProverStatistics::default(),
        )
        .map_err(convert)?;
        drop(eval_factors);
        drop(ev_tables);

        let source = CanonicalProverOracle::<F, H, P> {
            parameters: pp.input,
            commitment: &input_root,
            state: &input_state,
        };
        let precommitted = if pre_borrow_cnt > 0 {
            Some((pre_bc, pre_bs))
        } else {
            None
        };
        let (decomposition, borrow_states, decomp_claims) =
            packed_decomposition::canonical::gkr::prove_single_deferred_precommitted_with_statistics::<F, EF, H, P, R>(
                trans,
                &decomp_cfg,
                &source,
                pp.borrows,
                pp.helper,
                &co[..d].iter().collect::<Vec<_>>(),
                precommitted,
                &mut crate::packed_extension_lookup::ProverStatistics::default(),
                rng,
            )
            .map_err(convert)?;

        let (mask, target) = extraction_tables_dimensions(
            pp.coefficients.num_vars(),
            pp.coefficients.width(),
            cfg,
            &norm_accs[g],
            &norm_as[g],
            norm_bs[g],
        )?;
        let ext_shape =
            extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
        let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
            trans,
            &ext_shape,
            &[co[d].table(), &mask, &target],
        )
        .map_err(convert)?;
        drop(co);
        let value = pp.coefficients.normalize_values(terminals[0].clone());
        subclaim
            .check(
                &ext_shape,
                &[
                    value.clone(),
                    mask.evaluate(&subclaim.query).map_err(convert)?,
                    target.evaluate(&subclaim.query).map_err(convert)?,
                ],
            )
            .map_err(convert)?;

        let mut gate_stages = build_role2_stage_claims(
            d,
            cfg.n,
            pre_borrow_cnt,
            (iq, iv),
            prod_claims,
            decomp_claims,
            (subclaim.query, value.clone()),
        )?;
        // Stage 2 is `prod_key` (`table_indices = d+1..2*d+1`, `queries.len() == 1`, `ntt = None`):
        // merge all `K` gates' `prod_key` claims into ONE multi-query stage on shared `ks_key`!
        let key_stage = gate_stages.remove(2);
        debug_assert_eq!(key_stage.queries.len(), 1);
        shared_key_queries.push(key_stage.queries.into_iter().next().unwrap());
        for (ki, mut kv) in key_stage.values_per_table.into_iter().enumerate() {
            shared_key_vals[ki].push(kv.pop().unwrap());
        }
        for mut stg in gate_stages {
            for idx in &mut stg.table_indices {
                *idx = remap_role2_batch_idx(g, d, pre_borrow_cnt, num_gates, *idx);
            }
            all_stage_claims.push(stg);
        }

        kept_commits.extend(roots.iter().cloned());
        kept_commits.push(input_root.clone());
        kept_commits.extend(decomposition.borrow_commitments.iter().cloned());
        kept_states.extend(states);
        kept_states.push(input_state);
        kept_states.extend(borrow_states);

        gate_proofs.push(DeferredBackendProof {
            coefficients: roots,
            input: input_root,
            product,
            decomposition,
            extraction: Extraction {
                zero,
                value,
                opening: (),
            },
            role2_opening: (),
        });
    }

    let key_base = num_gates * gate_witness_len;
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + d).collect(),
        queries: shared_key_queries,
        values_per_table: shared_key_vals,
        ntt_poly_size: None,
    });

    let total_role2_tables = key_base + d;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_role2_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_role2_tables);
    for (c, st) in kept_commits.iter().zip(&kept_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    let role2_opening = pp
        .coefficients
        .open_deferred_multi_root(trans, &all_roots, &all_states, &all_stage_claims)
        .map_err(convert)?;
    drop(all_roots);
    drop(all_states);
    drop(ko);
    P::drop_states(kept_states);

    Ok(BatchedDeferredBackendProof {
        gates: gate_proofs,
        role2_opening,
    })
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn verify_batch_deferred_gkr_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    proof: &BatchedDeferredBackendProof<
        H::Output,
        packed_relation::BatchedCanonicalRelationProof<F, ()>,
        packed_decomposition::canonical::gkr::MultProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        Extraction<F, ()>,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = accs.len();
    if num_gates == 0
        || as_slice.len() != num_gates
        || bs_slice.len() != num_gates
        || proof.gates.len() != num_gates
    {
        return Err(error("batched key-switch proof gate count mismatch"));
    }
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let ko = public_oracles::<F, H, P>(pp.key, key)?;

    trans.append_message(
        b"packed canonical batched deferred virtual-ntt key switch v1",
        &(num_gates as u64),
    );

    let borrow_len = proof.gates[0].decomposition.borrow_commitments.len();
    let gate_witness_len = d + 2 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> =
        Vec::with_capacity(num_gates * gate_witness_len + d);
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::new();
    let mut shared_key_queries = Vec::with_capacity(num_gates);
    let mut shared_key_vals: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_gates); d];

    for g in 0..num_gates {
        let gp = &proof.gates[g];
        if gp.decomposition.borrow_commitments.len() != borrow_len {
            return Err(error("inconsistent Role-2 borrow commitment count across gates"));
        }
        let acc = pp.coefficients.normalize_values(accs[g].to_vec());
        let a = pp.coefficients.normalize_values(as_slice[g].to_vec());
        let b = pp.coefficients.normalize_values(vec![bs_slice[g]])[0];
        bind_virtual_ntt::<F, EF, H, P>(
            trans,
            pp,
            key,
            &acc,
            &a,
            b,
            &gp.coefficients,
            &gp.input,
        )?;
        pp.coefficients
            .validate_values(&gp.extraction.value)
            .map_err(convert)?;
        let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
        let iq = public_input_query::<F, H, P>(trans, pp.input, &gp.input, &input)?;
        let iv = pp
            .input
            .normalize_values(input.evaluate(&iq).map_err(convert)?);
        let co = public(pp.coefficients, &gp.coefficients);
        let factors: Vec<_> = (0..d)
            .flat_map(|i| [&co[i], &ko[i]])
            .chain(std::iter::once(&co[d]))
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect();
        let prod_claims = packed_relation::verify_deferred_canonical::<F, H, P>(
            trans,
            &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
            &factors,
            &gp.product,
        )
        .map_err(convert)?;
        let decomp_claims =
            packed_decomposition::canonical::gkr::verify_single_deferred::<F, EF, H, P>(
                trans,
                &decomp_cfg,
                &CanonicalVerifierOracle {
                    parameters: pp.input,
                    commitment: &gp.input,
                },
                pp.borrows,
                pp.helper,
                &co[..d]
                    .iter()
                    .map(|s| CanonicalVerifierOracle {
                        parameters: s.parameters,
                        commitment: s.commitment,
                    })
                    .collect::<Vec<_>>(),
                &gp.decomposition,
            )
            .map_err(convert)?;
        let (mask, target) = extraction_tables_dimensions(
            pp.coefficients.num_vars(),
            pp.coefficients.width(),
            cfg,
            &acc,
            &a,
            b,
        )?;
        let ext_shape =
            extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
        let subclaim =
            packed_zero::verify(trans, &ext_shape, &gp.extraction.zero).map_err(convert)?;
        subclaim
            .check(
                &ext_shape,
                &[
                    gp.extraction.value.clone(),
                    mask.evaluate(&subclaim.query).map_err(convert)?,
                    target.evaluate(&subclaim.query).map_err(convert)?,
                ],
            )
            .map_err(convert)?;

        let mut gate_stages = build_role2_stage_claims(
            d,
            cfg.n,
            borrow_len,
            (iq, iv),
            prod_claims,
            decomp_claims,
            (subclaim.query, gp.extraction.value.clone()),
        )?;
        let key_stage = gate_stages.remove(2);
        shared_key_queries.push(key_stage.queries.into_iter().next().unwrap());
        for (ki, mut kv) in key_stage.values_per_table.into_iter().enumerate() {
            shared_key_vals[ki].push(kv.pop().unwrap());
        }
        for mut stg in gate_stages {
            for idx in &mut stg.table_indices {
                *idx = remap_role2_batch_idx(g, d, borrow_len, num_gates, *idx);
            }
            all_stage_claims.push(stg);
        }

        all_roots.extend(gp.coefficients.iter());
        all_roots.push(&gp.input);
        all_roots.extend(gp.decomposition.borrow_commitments.iter());
    }

    let key_base = num_gates * gate_witness_len;
    all_roots.extend(ko.iter().map(|k| k.commitment));
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + d).collect(),
        queries: shared_key_queries,
        values_per_table: shared_key_vals,
        ntt_poly_size: None,
    });

    pp.coefficients
        .verify_deferred_multi_root(trans, &all_roots, &all_stage_claims, &proof.role2_opening)
        .map_err(convert)
}

#[allow(clippy::too_many_arguments)]
fn prove_deferred_gkr_zk_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<
    DeferredBackendProof<
        H::Output,
        packed_relation::ZkDeferredRelationProof<F, EF, H::Output>,
        packed_decomposition::canonical::gkr::CommittedZkProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        ZkExtraction<F, EF, H::Output>,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let mut first_group = Vec::with_capacity(d + 2);
    first_group.extend_from_slice(coefficients);
    first_group.push(input.clone());
    let (mut c_all, mut s_all) = pp
        .coefficients
        .commit_group(&first_group, rng)
        .map_err(convert)?;
    drop(first_group);
    let input_root = c_all.pop().unwrap();
    let input_state = s_all.pop().unwrap();
    let roots = c_all;
    let states = s_all;

    // Virtual-NTT: compute `ev_tables` transiently in parallel without committing them.
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = states.iter().map(|s| P::table(s).values()).collect();
    let ev_num_vars = pp.evaluations.num_vars();
    let ev_width = pp.evaluations.width();
    let ev_tables = co_slices
        .par_iter()
        .map(|&vals| {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let mut v = vals.to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(ev_num_vars, ev_width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    trans.append_message(b"packed canonical deferred virtual-ntt zk key switch v2", &());
    bind_virtual_ntt::<F, EF, H, P>(
        trans,
        pp,
        key.expected(),
        &acc,
        &a,
        b,
        &roots,
        &input_root,
    )?;
    let iq = public_input_query::<F, H, P>(trans, pp.input, &input_root, &input)?;
    let iv = pp
        .input
        .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ko = key.oracles(pp.key)?;
    let bound_factors: Vec<_> = (0..d)
        .flat_map(|i| [co[i].verifier(), ko[i].verifier()])
        .chain(std::iter::once(co[d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..d)
        .flat_map(|i| [&ev_tables[i], ko[i].table()])
        .chain(std::iter::once(&ev_tables[d]))
        .collect();
    let (blowup, initial_queries, pow_bits) = pp.helper.zk_mask_params();
    let (product, prod_claims) = packed_relation::prove_deferred_zk_virtual_canonical::<F, EF, H, P, R>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &bound_factors,
        &eval_factors,
        blowup,
        initial_queries,
        pow_bits,
        &mut packed_relation::ProverStatistics::default(),
        rng,
    )
    .map_err(convert)?;
    drop(eval_factors);
    drop(ev_tables);
    let source = CanonicalProverOracle::<F, H, P> {
        parameters: pp.input,
        commitment: &input_root,
        state: &input_state,
    };
    let (decomposition, borrow_states, decomp_claims) =
        packed_decomposition::canonical::gkr::prove_single_deferred_committed_zk_with_statistics::<
            F,
            EF,
            H,
            P,
            R,
        >(
            trans,
            &cfg.decomposition::<F>()?,
            &source,
            pp.borrows,
            pp.helper,
            &co[..d].iter().collect::<Vec<_>>(),
            &mut crate::packed_extension_lookup::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let ext_shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    // Step 4 #4: Mask `ks.extraction` ZeroCheck with `PackedZeroMask` authenticated by ZK-WHIR!
    let (zero, subclaim, terminals, mask_opening) =
        packed_relation::prove_masked_zero_with_whir::<F, EF, H, R>(
            trans,
            &ext_shape,
            &[co[d].table(), &mask, &target],
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )
        .map_err(convert)?;
    let value = pp.coefficients.normalize_values(terminals[0].clone());

    let borrow_len = decomposition.borrow_commitments.len();
    let stage_claims = build_role2_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, iv),
        prod_claims,
        decomp_claims,
        (subclaim.query, value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 2 + borrow_len);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(2 * d + 2 + borrow_len);
    for (c, st) in roots.iter().zip(&states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    all_roots.push(&input_root);
    all_states.push(&input_state);
    for (c, st) in decomposition.borrow_commitments.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    let role2_opening = pp
        .coefficients
        .open_deferred_multi_root(trans, &all_roots, &all_states, &stage_claims)
        .map_err(convert)?;
    Ok(DeferredBackendProof {
        coefficients: roots,
        input: input_root,
        product,
        decomposition,
        extraction: ZkExtraction {
            zero,
            mask_opening,
            value,
        },
        role2_opening,
    })
}

fn verify_deferred_gkr_zk_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &DeferredBackendProof<
        H::Output,
        packed_relation::ZkDeferredRelationProof<F, EF, H::Output>,
        packed_decomposition::canonical::gkr::CommittedZkProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        ZkExtraction<F, EF, H::Output>,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    check_uniform_role2_context::<F, H, P>(pp)?;
    trans.append_message(b"packed canonical deferred virtual-ntt zk key switch v2", &());
    bind_virtual_ntt::<F, EF, H, P>(
        trans,
        pp,
        key,
        &acc,
        &a,
        b,
        &proof.coefficients,
        &proof.input,
    )?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    pp.coefficients
        .validate_values(&proof.extraction.value)
        .map_err(convert)?;
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let iq = public_input_query::<F, H, P>(trans, pp.input, &proof.input, &input)?;
    let iv = pp
        .input
        .normalize_values(input.evaluate(&iq).map_err(convert)?);
    let co = public(pp.coefficients, &proof.coefficients);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&co[i], &ko[i]])
        .chain(std::iter::once(&co[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let (blowup, initial_queries, pow_bits) = pp.helper.zk_mask_params();
    let prod_claims = packed_relation::verify_deferred_zk_canonical::<F, EF, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        blowup,
        initial_queries,
        pow_bits,
        &proof.product,
    )
    .map_err(convert)?;
    let decomp_claims =
        packed_decomposition::canonical::gkr::verify_single_deferred_committed_zk::<F, EF, H, P>(
            trans,
            &cfg.decomposition::<F>()?,
            &CanonicalVerifierOracle {
                parameters: pp.input,
                commitment: &proof.input,
            },
            pp.borrows,
            pp.helper,
            &co[..d]
                .iter()
                .map(|s| CanonicalVerifierOracle {
                    parameters: s.parameters,
                    commitment: s.commitment,
                })
                .collect::<Vec<_>>(),
            &proof.decomposition,
        )
        .map_err(convert)?;
    let (mask, target) = extraction_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &acc,
        &a,
        b,
    )?;
    let ext_shape = extraction_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let subclaim = packed_relation::verify_masked_zero_with_whir::<F, EF, H, _>(
        trans,
        &ext_shape,
        &proof.extraction.zero,
        &proof.extraction.mask_opening,
        |query| {
            Ok(vec![
                proof.extraction.value.clone(),
                mask.evaluate(query)
                    .map_err(|e| packed_relation::Error(e.to_string()))?,
                target
                    .evaluate(query)
                    .map_err(|e| packed_relation::Error(e.to_string()))?,
            ])
        },
        blowup,
        initial_queries,
        pow_bits,
    )
    .map_err(convert)?;

    let borrow_len = proof.decomposition.borrow_commitments.len();
    let stage_claims = build_role2_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, iv),
        prod_claims,
        decomp_claims,
        (subclaim.query, proof.extraction.value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 2 + borrow_len);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(ko.iter().map(|k| k.commitment));
    all_roots.push(&proof.input);
    all_roots.extend(proof.decomposition.borrow_commitments.iter());
    pp.coefficients
        .verify_deferred_multi_root(trans, &all_roots, &stage_claims, &proof.role2_opening)
        .map_err(convert)
}

/// Zero-knowledge masked extraction proof for hidden-`final_accumulator` `Protocol-14`:
/// proves `co[d] * mask + final_acc * b0_indicator - target_pub == 0` with `PackedZeroMask`
/// without exposing ANY coordinate of `final_acc` (neither `a_final` nor `b_final[0..N]`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HiddenZkExtraction<F: Field, EF: Field, O> {
    /// Masked Packed ZeroCheck proof (`co[d] * mask + final_acc * b0_indicator - target_pub = 0`).
    pub zero: sumcheck::packed_zero::ZeroProof<F>,
    /// ZK-WHIR opening of the `PackedZeroMask` blinding polynomial.
    pub mask_opening: packed_relation::PackedZeroMaskOpening<F, EF, O>,
    /// Terminal `co[d]` evaluation at `subclaim.query`, authenticated in `role2_opening`.
    pub co_value: Vec<F>,
    /// Terminal `final_acc` evaluation at `subclaim.query`, authenticated in `role2_opening`.
    pub final_acc_value: Vec<F>,
    /// Random-point evaluation `ks.input(iq) = -final_acc(iq_half0)` linking `ks.input` to
    /// the hidden committed `final_acc`, authenticated in `role2_opening`.
    pub input_link_value: Vec<F>,
}

/// Commit `final_accumulator` (`[a_final, b_final]`) as a Role-2 hiding ZK-WHIR table BEFORE
/// blind rotation runs so `Protocol-14` never puts any plaintext `final_accumulator` on the wire.
pub fn commit_hidden_final_acc<F, H, P, R>(
    pp: &P,
    cfg: &Config,
    final_acc: &[F],
    rng: &mut R,
) -> Result<(Commitment<H::Output>, P::State), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let acc_norm = pp.normalize_values(final_acc.to_vec());
    let table = final_acc_table_dimensions(pp.num_vars(), pp.width(), cfg, &acc_norm)?;
    pp.commit(&table, rng).map_err(convert)
}

fn preflight_hidden<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    a: &[F],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let cfg = &key.config;
    let width = pp.coefficients.width();
    for p in [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
    ] {
        cfg.validate_geometry(p.num_vars(), p.width())?;
        if p.width() != width {
            return Err(error("incompatible source widths"));
        }
        p.context().map_err(convert)?;
    }
    let d = cfg.digits::<F>()?;
    if key.roots.len() != d || a.len() != cfg.lwe {
        return Err(error("hidden key switch geometry or output length mismatch"));
    }
    Ok(())
}

fn bind_virtual_ntt_hidden<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    final_acc_root: &Commitment<H::Output>,
    a: &[F],
    b: F,
    co: &[Commitment<H::Output>],
    input: &Commitment<H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if a.len() != key.config.lwe {
        return Err(error("key switch output length"));
    }
    let d = key.config.digits::<F>()?;
    if co.len() != d + 1 {
        return Err(error("private source counts"));
    }
    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    trans.append_message(
        b"packed canonical virtual-ntt hidden-final key switch v1",
        &(key, EF::D, contexts, final_acc_root, a, b, co, input),
    );
    Ok(())
}

fn hidden_input_link_query<F, H, P>(
    trans: &mut Transcript<F>,
    pp: &P,
    input_root: &Commitment<H::Output>,
    final_acc_root: &Commitment<H::Output>,
) -> Result<(Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<algebra::matrix_weighted::MatrixPair<F>>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    trans.append_message(
        b"canonical key-switch hidden-final input link v1",
        &(pp.context().map_err(convert)?, input_root, final_acc_root),
    );
    let iq: Vec<MatrixPair<F>> = (0..pp.num_vars())
        .map(|_| {
            challenge_pair(
                &trans.get_vec_challenge(b"canonical key-switch hidden input challenges", pp.width()),
            )
            .map_err(convert)
        })
        .collect::<Result<_, _>>()?;
    let w = pp.width();
    let last = iq.last().ok_or_else(|| error("missing half query"))?;
    let sum_vals: Vec<F> = last
        .zero
        .values()
        .iter()
        .zip(last.one.values())
        .map(|(&z, &o)| z + o)
        .collect();
    let sum_mat = Matrix::new(w, sum_vals).map_err(convert)?;
    let zero_mat = Matrix::new(w, vec![F::zero(); w * w]).map_err(convert)?;
    let mut iq_a = iq.clone();
    *iq_a.last_mut().unwrap() = MatrixPair {
        zero: sum_mat,
        one: zero_mat,
    };
    Ok((iq, iq_a))
}

fn final_acc_half_queries<F: NTTField>(
    width: usize,
    base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
) -> Result<[Vec<algebra::matrix_weighted::MatrixPair<F>>; 2], Error> {
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    let id = Matrix::identity(width).map_err(convert)?;
    let z = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let mut q0 = base_coeff_query.to_vec();
    q0.push(MatrixPair {
        zero: id.clone(),
        one: z.clone(),
    });
    let mut q1 = base_coeff_query.to_vec();
    q1.push(MatrixPair { zero: z, one: id });
    Ok([q0, q1])
}

#[allow(clippy::too_many_arguments)]
fn build_role2_hidden_stage_claims<F: NTTField>(
    d: usize,
    poly_size: usize,
    borrow_len: usize,
    input_link: (
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<F>,
    ),
    acc_handoff: (
        [Vec<algebra::matrix_weighted::MatrixPair<F>>; 2],
        [Vec<F>; 2],
    ),
    prod_claims: packed_relation::DeferredClaims<F>,
    decomp_claims: packed_decomposition::canonical::gkr::DeferredPairClaims<F>,
    ext_claim: (Vec<algebra::matrix_weighted::MatrixPair<F>>, Vec<F>, Vec<F>),
) -> Result<Vec<pcs::matrix_weighted::backend::DeferredStageClaim<F>>, Error> {
    use pcs::matrix_weighted::backend::DeferredStageClaim;
    let key_off = d + 1;
    let in_off = 2 * d + 1;
    let borrow_off = 2 * d + 2;
    let fa_off = 2 * d + 2 + borrow_len;

    let (prod_q, prod_v) = prod_claims;
    if prod_v.len() != 2 * d + 1 {
        return Err(error("deferred Role-2 product factor count mismatch"));
    }
    let prod_ev_idx: Vec<usize> = (0..d + 1).collect();
    let prod_key_idx: Vec<usize> = (key_off..key_off + d).collect();
    let mut prod_ev_v = Vec::with_capacity(d + 1);
    let mut prod_key_v = Vec::with_capacity(d);
    for i in 0..d {
        prod_ev_v.push(prod_v[2 * i].clone());
        prod_key_v.push(prod_v[2 * i + 1].clone());
    }
    prod_ev_v.push(prod_v[2 * d].clone());

    let ((lin_q, lin_v), (gkr_reps, gkr_q, gkr_v)) = decomp_claims;
    let mut lin_idx = Vec::with_capacity(1 + d);
    lin_idx.push(in_off);
    lin_idx.extend(0..d);

    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < d {
                Ok(reg_idx)
            } else if reg_idx - d < borrow_len {
                Ok(borrow_off + (reg_idx - d))
            } else {
                Err(error("deferred Role-2 GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let (iq, iq_a, iv) = input_link;
    let neg_iv: Vec<F> = iv.iter().map(|&x| -x).collect();
    let ([q_fa0, q_fa1], [fa_v0, fa_v1]) = acc_handoff;
    let (ext_q, ext_co_v, ext_fa_v) = ext_claim;
    Ok(vec![
        DeferredStageClaim {
            table_indices: vec![in_off],
            queries: vec![iq],
            values_per_table: vec![vec![iv]],
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![fa_off],
            queries: vec![iq_a, q_fa0, q_fa1],
            values_per_table: vec![vec![neg_iv, fa_v0, fa_v1]],
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: prod_ev_idx,
            queries: prod_q.clone(),
            values_per_table: prod_ev_v,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: prod_key_idx,
            queries: prod_q,
            values_per_table: prod_key_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: lin_idx,
            queries: lin_q,
            values_per_table: lin_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: gkr_idx,
            queries: gkr_q,
            values_per_table: gkr_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![d, fa_off],
            queries: vec![ext_q],
            values_per_table: vec![vec![ext_co_v], vec![ext_fa_v]],
            ntt_poly_size: None,
        },
    ])
}

#[allow(clippy::too_many_arguments)]
fn prove_deferred_gkr_zk_hidden_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    final_acc_root: &Commitment<H::Output>,
    final_acc_state: &P::State,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals: &[Vec<F>; 2],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<
    DeferredBackendProof<
        H::Output,
        packed_relation::ZkDeferredRelationProof<F, EF, H::Output>,
        packed_decomposition::canonical::gkr::CommittedZkProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        HiddenZkExtraction<F, EF, H::Output>,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != pp.coefficients.width()
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let mut first_group = Vec::with_capacity(d + 2);
    first_group.extend_from_slice(coefficients);
    first_group.push(input);
    let (mut c_all, mut s_all) = pp
        .coefficients
        .commit_group(&first_group, rng)
        .map_err(convert)?;
    drop(first_group);
    let input_root = c_all.pop().unwrap();
    let input_state = s_all.pop().unwrap();
    let roots = c_all;
    let states = s_all;

    F::init_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let native = F::get_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let ev_tables = states
        .iter()
        .map(|s| {
            let table = P::table(s);
            let mut v = table.values().to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(pp.evaluations.num_vars(), pp.evaluations.width(), v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    trans.append_message(b"packed canonical deferred virtual-ntt hidden-zk key switch v1", &());
    bind_virtual_ntt_hidden::<F, EF, H, P>(
        trans,
        pp,
        key.expected(),
        final_acc_root,
        &a,
        b,
        &roots,
        &input_root,
    )?;
    let (iq, iq_a) =
        hidden_input_link_query::<F, H, P>(trans, pp.input, &input_root, final_acc_root)?;
    let iv = pp
        .input
        .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
    trans.append_message(b"canonical key-switch hidden-final input link eval v1", &iv);
    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ko = key.oracles(pp.key)?;
    let bound_factors: Vec<_> = (0..d)
        .flat_map(|i| [co[i].verifier(), ko[i].verifier()])
        .chain(std::iter::once(co[d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..d)
        .flat_map(|i| [&ev_tables[i], ko[i].table()])
        .chain(std::iter::once(&ev_tables[d]))
        .collect();
    let (blowup, initial_queries, pow_bits) = pp.helper.zk_mask_params();
    let (product, prod_claims) = packed_relation::prove_deferred_zk_virtual_canonical::<F, EF, H, P, R>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &bound_factors,
        &eval_factors,
        blowup,
        initial_queries,
        pow_bits,
        &mut packed_relation::ProverStatistics::default(),
        rng,
    )
    .map_err(convert)?;
    drop(eval_factors);
    drop(ev_tables);
    let source = CanonicalProverOracle::<F, H, P> {
        parameters: pp.input,
        commitment: &input_root,
        state: &input_state,
    };
    let (decomposition, borrow_states, decomp_claims) =
        packed_decomposition::canonical::gkr::prove_single_deferred_committed_zk_with_statistics::<
            F,
            EF,
            H,
            P,
            R,
        >(
            trans,
            &cfg.decomposition::<F>()?,
            &source,
            pp.borrows,
            pp.helper,
            &co[..d].iter().collect::<Vec<_>>(),
            &mut crate::packed_extension_lookup::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)?;

    let (mask, b0_ind, target_pub) = extraction_hidden_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &a,
        b,
    )?;
    let ext_shape =
        extraction_hidden_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let (zero, subclaim, terminals, mask_opening) =
        packed_relation::prove_masked_zero_with_whir::<F, EF, H, R>(
            trans,
            &ext_shape,
            &[co[d].table(), &mask, P::table(final_acc_state), &b0_ind, &target_pub],
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )
        .map_err(convert)?;
    let co_value = pp.coefficients.normalize_values(terminals[0].clone());
    let final_acc_value = pp.coefficients.normalize_values(terminals[2].clone());

    let borrow_len = decomposition.borrow_commitments.len();
    let fa_queries = final_acc_half_queries(pp.input.width(), acc_base_coeff_query)?;
    let stage_claims = build_role2_hidden_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, iq_a, iv.clone()),
        (fa_queries, acc_final_evals.clone()),
        prod_claims,
        decomp_claims,
        (subclaim.query, co_value.clone(), final_acc_value.clone()),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 3 + borrow_len);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(2 * d + 3 + borrow_len);
    for (c, st) in roots.iter().zip(&states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    all_roots.push(&input_root);
    all_states.push(&input_state);
    for (c, st) in decomposition.borrow_commitments.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    all_roots.push(final_acc_root);
    all_states.push(final_acc_state);
    let role2_opening = pp
        .coefficients
        .open_deferred_multi_root(trans, &all_roots, &all_states, &stage_claims)
        .map_err(convert)?;
    Ok(DeferredBackendProof {
        coefficients: roots,
        input: input_root,
        product,
        decomposition,
        extraction: HiddenZkExtraction {
            zero,
            mask_opening,
            co_value,
            final_acc_value,
            input_link_value: iv,
        },
        role2_opening,
    })
}

#[allow(clippy::too_many_arguments)]
fn verify_deferred_gkr_zk_hidden_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    final_acc_root: &Commitment<H::Output>,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals: &[Vec<F>; 2],
    a: &[F],
    b: F,
    proof: &DeferredBackendProof<
        H::Output,
        packed_relation::ZkDeferredRelationProof<F, EF, H::Output>,
        packed_decomposition::canonical::gkr::CommittedZkProof<F, EF, H::Output, ()>,
        P::MultiRootProof,
        HiddenZkExtraction<F, EF, H::Output>,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight_hidden::<F, EF, H, P>(pp, key, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    trans.append_message(b"packed canonical deferred virtual-ntt hidden-zk key switch v1", &());
    bind_virtual_ntt_hidden::<F, EF, H, P>(
        trans,
        pp,
        key,
        final_acc_root,
        &a,
        b,
        &proof.coefficients,
        &proof.input,
    )?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    let w = pp.coefficients.width();
    if proof.extraction.co_value.len() != w
        || proof.extraction.final_acc_value.len() != w
        || proof.extraction.input_link_value.len() != pp.input.width()
    {
        return Err(error("hidden extraction value width mismatch"));
    }
    pp.coefficients
        .validate_values(&proof.extraction.co_value)
        .map_err(convert)?;
    pp.coefficients
        .validate_values(&proof.extraction.final_acc_value)
        .map_err(convert)?;
    pp.input
        .validate_values(&proof.extraction.input_link_value)
        .map_err(convert)?;
    let (iq, iq_a) =
        hidden_input_link_query::<F, H, P>(trans, pp.input, &proof.input, final_acc_root)?;
    let iv = pp
        .input
        .normalize_values(proof.extraction.input_link_value.clone());
    trans.append_message(b"canonical key-switch hidden-final input link eval v1", &iv);
    let co = public(pp.coefficients, &proof.coefficients);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&co[i], &ko[i]])
        .chain(std::iter::once(&co[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let (blowup, initial_queries, pow_bits) = pp.helper.zk_mask_params();
    let prod_claims = packed_relation::verify_deferred_zk_canonical::<F, EF, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        blowup,
        initial_queries,
        pow_bits,
        &proof.product,
    )
    .map_err(convert)?;
    let decomp_claims =
        packed_decomposition::canonical::gkr::verify_single_deferred_committed_zk::<F, EF, H, P>(
            trans,
            &cfg.decomposition::<F>()?,
            &CanonicalVerifierOracle {
                parameters: pp.input,
                commitment: &proof.input,
            },
            pp.borrows,
            pp.helper,
            &co[..d]
                .iter()
                .map(|s| CanonicalVerifierOracle {
                    parameters: s.parameters,
                    commitment: s.commitment,
                })
                .collect::<Vec<_>>(),
            &proof.decomposition,
        )
        .map_err(convert)?;
    let (mask, b0_ind, target_pub) = extraction_hidden_tables_dimensions(
        pp.coefficients.num_vars(),
        pp.coefficients.width(),
        cfg,
        &a,
        b,
    )?;
    let ext_shape =
        extraction_hidden_shape_dimensions(pp.coefficients.num_vars(), pp.coefficients.width());
    let subclaim = packed_relation::verify_masked_zero_with_whir::<F, EF, H, _>(
        trans,
        &ext_shape,
        &proof.extraction.zero,
        &proof.extraction.mask_opening,
        |query| {
            Ok(vec![
                proof.extraction.co_value.clone(),
                mask.evaluate(query)
                    .map_err(|e| packed_relation::Error(e.to_string()))?,
                proof.extraction.final_acc_value.clone(),
                b0_ind
                    .evaluate(query)
                    .map_err(|e| packed_relation::Error(e.to_string()))?,
                target_pub
                    .evaluate(query)
                    .map_err(|e| packed_relation::Error(e.to_string()))?,
            ])
        },
        blowup,
        initial_queries,
        pow_bits,
    )
    .map_err(convert)?;

    let borrow_len = proof.decomposition.borrow_commitments.len();
    let fa_queries = final_acc_half_queries(pp.input.width(), acc_base_coeff_query)?;
    let stage_claims = build_role2_hidden_stage_claims(
        d,
        cfg.n,
        borrow_len,
        (iq, iq_a, iv),
        (fa_queries, acc_final_evals.clone()),
        prod_claims,
        decomp_claims,
        (
            subclaim.query,
            proof.extraction.co_value.clone(),
            proof.extraction.final_acc_value.clone(),
        ),
    )?;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 3 + borrow_len);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(ko.iter().map(|k| k.commitment));
    all_roots.push(&proof.input);
    all_roots.extend(proof.decomposition.borrow_commitments.iter());
    all_roots.push(final_acc_root);
    pp.coefficients
        .verify_deferred_multi_root(trans, &all_roots, &stage_claims, &proof.role2_opening)
        .map_err(convert)
}

/// Full-transcript HVZK (`z_IP = 0`) hidden-final key-switch extraction proof (`Protocol-14` Step 6):
/// blinds all terminal evaluations (`co_value`, `final_acc_value`, `input_link_value`,
/// `neg_input_link_value`) with OTPs from `aux_mask` and verifies the purely linear extraction
/// identity + mask inside the single batched `AuxZk` proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HiddenHvzkExtraction<F: Field> {
    pub zero: ZeroProof<F>,
    pub masked_co_value: Vec<F>,
    pub masked_final_acc_value: Vec<F>,
    pub masked_input_link_value: Vec<F>,
    pub masked_neg_input_link_value: Vec<F>,
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn build_role2_hvzk_stage_claims<F: NTTField>(
    d: usize,
    poly_size: usize,
    borrow_len: usize,
    input_link_real: Option<(Vec<F>, Vec<F>)>,
    input_link_masked: (
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<F>,
        usize,
        Vec<F>,
        usize,
    ),
    acc_handoff_real: Option<[Vec<F>; 2]>,
    acc_handoff_masked: (
        [Vec<algebra::matrix_weighted::MatrixPair<F>>; 2],
        [Vec<F>; 2],
        [usize; 2],
    ),
    prod_real: Option<Vec<Vec<Vec<F>>>>,
    prod_masked: packed_relation::VerifierBlindedDeferredClaims<F>,
    decomp_real: Option<(Vec<Vec<Vec<F>>>, Vec<Vec<Vec<F>>>)>,
    decomp_masked: packed_decomposition::canonical::gkr::VerifierBlindedDecompClaims<F>,
    ext_real: Option<(Vec<F>, Vec<F>)>,
    ext_masked: (
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<F>,
        usize,
        Vec<F>,
        usize,
    ),
) -> Result<
    (
        Option<Vec<pcs::matrix_weighted::backend::DeferredStageClaim<F>>>,
        Vec<pcs::matrix_weighted::backend::DeferredStageClaim<F>>,
        Vec<Vec<Vec<usize>>>,
    ),
    Error,
> {
    use pcs::matrix_weighted::backend::DeferredStageClaim;
    let key_off = d + 1;
    let in_off = 2 * d + 1;
    let borrow_off = 2 * d + 2;
    let fa_off = 2 * d + 2 + borrow_len;

    let (prod_q, prod_mv, prod_off) = prod_masked;
    if prod_mv.len() != 2 * d + 1 {
        return Err(error("deferred Role-2 product factor count mismatch"));
    }
    let prod_ev_idx: Vec<usize> = (0..d + 1).collect();
    let prod_key_idx: Vec<usize> = (key_off..key_off + d).collect();
    let mut prod_ev_mv = Vec::with_capacity(d + 1);
    let mut prod_key_mv = Vec::with_capacity(d);
    let mut prod_ev_off = Vec::with_capacity(d + 1);
    let mut prod_key_off = Vec::with_capacity(d);
    for i in 0..d {
        prod_ev_mv.push(prod_mv[2 * i].clone());
        prod_key_mv.push(prod_mv[2 * i + 1].clone());
        prod_ev_off.push(prod_off[2 * i].clone());
        prod_key_off.push(prod_off[2 * i + 1].clone());
    }
    prod_ev_mv.push(prod_mv[2 * d].clone());
    prod_ev_off.push(prod_off[2 * d].clone());

    let ((lin_q, lin_mv, lin_off), (gkr_reps, gkr_q, gkr_mv, gkr_off)) = decomp_masked;
    let mut lin_idx = Vec::with_capacity(1 + d);
    lin_idx.push(in_off);
    lin_idx.extend(0..d);
    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < d {
                Ok(reg_idx)
            } else if reg_idx - d < borrow_len {
                Ok(borrow_off + (reg_idx - d))
            } else {
                Err(error("deferred Role-2 GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let (iq, iq_a, m_iv, iv_off, m_neg_iv, neg_iv_off) = input_link_masked;
    let ([q_fa0, q_fa1], [m_fa0, m_fa1], [fa0_off, fa1_off]) = acc_handoff_masked;
    let (ext_q, m_ext_co, ext_co_off, m_ext_fa, ext_fa_off) = ext_masked;

    let masked_stages = vec![
        DeferredStageClaim {
            table_indices: vec![in_off],
            queries: vec![iq.clone()],
            values_per_table: vec![vec![m_iv]],
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![fa_off],
            queries: vec![iq_a.clone(), q_fa0.clone(), q_fa1.clone()],
            values_per_table: vec![vec![m_neg_iv, m_fa0, m_fa1]],
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: prod_ev_idx.clone(),
            queries: prod_q.clone(),
            values_per_table: prod_ev_mv,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: prod_key_idx.clone(),
            queries: prod_q.clone(),
            values_per_table: prod_key_mv,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: lin_idx.clone(),
            queries: lin_q.clone(),
            values_per_table: lin_mv,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: gkr_idx.clone(),
            queries: gkr_q.clone(),
            values_per_table: gkr_mv,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![d, fa_off],
            queries: vec![ext_q.clone()],
            values_per_table: vec![vec![m_ext_co], vec![m_ext_fa]],
            ntt_poly_size: None,
        },
    ];
    let otp_offsets = vec![
        vec![vec![iv_off]],
        vec![vec![neg_iv_off, fa0_off, fa1_off]],
        prod_ev_off,
        prod_key_off,
        lin_off,
        gkr_off,
        vec![vec![ext_co_off], vec![ext_fa_off]],
    ];

    let real_stages = if let (
        Some((r_iv, r_neg_iv)),
        Some([r_fa0, r_fa1]),
        Some(prod_rv),
        Some((lin_rv, gkr_rv)),
        Some((r_ext_co, r_ext_fa)),
    ) = (
        input_link_real,
        acc_handoff_real,
        prod_real,
        decomp_real,
        ext_real,
    ) {
        let mut prod_ev_rv = Vec::with_capacity(d + 1);
        let mut prod_key_rv = Vec::with_capacity(d);
        for i in 0..d {
            prod_ev_rv.push(prod_rv[2 * i].clone());
            prod_key_rv.push(prod_rv[2 * i + 1].clone());
        }
        prod_ev_rv.push(prod_rv[2 * d].clone());
        Some(vec![
            DeferredStageClaim {
                table_indices: vec![in_off],
                queries: vec![iq],
                values_per_table: vec![vec![r_iv]],
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: vec![fa_off],
                queries: vec![iq_a, q_fa0, q_fa1],
                values_per_table: vec![vec![r_neg_iv, r_fa0, r_fa1]],
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: prod_ev_idx,
                queries: prod_q.clone(),
                values_per_table: prod_ev_rv,
                ntt_poly_size: Some(poly_size),
            },
            DeferredStageClaim {
                table_indices: prod_key_idx,
                queries: prod_q,
                values_per_table: prod_key_rv,
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: lin_idx,
                queries: lin_q,
                values_per_table: lin_rv,
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: gkr_idx,
                queries: gkr_q,
                values_per_table: gkr_rv,
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: vec![d, fa_off],
                queries: vec![ext_q],
                values_per_table: vec![vec![r_ext_co], vec![r_ext_fa]],
                ntt_poly_size: None,
            },
        ])
    } else {
        None
    };

    Ok((real_stages, masked_stages, otp_offsets))
}

#[allow(clippy::too_many_arguments)]
fn prove_deferred_gkr_hvzk_hidden_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    final_acc_root: &Commitment<H::Output>,
    final_acc_state: &P::State,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals_real: &[Vec<F>; 2],
    acc_final_evals_masked: &[Vec<F>; 2],
    acc_final_evals_otp_offsets: [usize; 2],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
    rng: &mut R,
) -> Result<
    DeferredBackendProof<
        H::Output,
        packed_relation::HvzkDeferredRelationProof<F>,
        packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, H::Output>,
        P::MultiRootProof,
        HiddenHvzkExtraction<F>,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::zk_aux::{AuxExpr, add_packed_zero_mask_lane};
    use sumcheck::packed_zero::zk_mask;

    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight::<F, EF, H, P>(pp, key.expected(), &acc, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.expected.config;
    let d = cfg.digits::<F>()?;
    let w = pp.coefficients.width();
    if coefficients.len() != d + 1
        || coefficients.iter().any(|t| {
            t.num_vars() != pp.coefficients.num_vars() || t.width() != w
        })
    {
        return Err(error("private coefficient source count or dimensions"));
    }
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    let mut first_group = Vec::with_capacity(d + 2);
    first_group.extend_from_slice(coefficients);
    first_group.push(input);
    let (mut c_all, mut s_all) = pp
        .coefficients
        .commit_group(&first_group, rng)
        .map_err(convert)?;
    drop(first_group);
    let input_root = c_all.pop().unwrap();
    let input_state = s_all.pop().unwrap();
    let roots = c_all;
    let states = s_all;

    F::init_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let native = F::get_ntt_table(cfg.n.ilog2()).map_err(convert)?;
    let ev_tables = states
        .iter()
        .map(|s| {
            let table = P::table(s);
            let mut v = table.values().to_vec();
            for poly in v.chunks_exact_mut(cfg.n) {
                native.transform_slice(poly);
            }
            PackedTable::new(pp.evaluations.num_vars(), pp.evaluations.width(), v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    trans.append_message(
        b"packed canonical deferred virtual-ntt hidden-hvzk key switch v1",
        &(),
    );
    bind_virtual_ntt_hidden::<F, EF, H, P>(
        trans,
        pp,
        key.expected(),
        final_acc_root,
        &a,
        b,
        &roots,
        &input_root,
    )?;
    let (iq, iq_a) =
        hidden_input_link_query::<F, H, P>(trans, pp.input, &input_root, final_acc_root)?;
    let iv = pp
        .input
        .normalize_values(P::table(&input_state).evaluate(&iq).map_err(convert)?);
    let neg_iv: Vec<F> = iv.iter().map(|&x| (-x).canonicalized()).collect();
    let iv_slot = aux.blind_base_vec(&iv).map_err(convert)?;
    let neg_iv_slot = aux.blind_base_vec(&neg_iv).map_err(convert)?;
    for lane in 0..pp.input.width() {
        let mut eq = AuxExpr::zero();
        eq.add_unmasked_base(EF::one(), iv_slot.masked[lane], iv_slot.offset + lane);
        eq.add_unmasked_base(EF::one(), neg_iv_slot.masked[lane], neg_iv_slot.offset + lane);
        aux.add_zero_eq(eq);
    }
    trans.append_message(
        b"canonical key-switch hidden-final hvzk input link eval v1",
        &(&iv_slot.masked, &neg_iv_slot.masked),
    );

    let co = oracles::<F, H, P>(pp.coefficients, &roots, &states);
    let ko = key.oracles(pp.key)?;
    let bound_factors: Vec<_> = (0..d)
        .flat_map(|i| [co[i].verifier(), ko[i].verifier()])
        .chain(std::iter::once(co[d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..d)
        .flat_map(|i| [&ev_tables[i], ko[i].table()])
        .chain(std::iter::once(&ev_tables[d]))
        .collect();
    let (product, (prod_q, prod_rv, prod_mv, prod_off)) =
        packed_relation::prove_deferred_hvzk_virtual_canonical::<F, EF, H, P>(
            trans,
            &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
            &bound_factors,
            &eval_factors,
            aux,
            &mut packed_relation::ProverStatistics::default(),
        )
        .map_err(convert)?;
    drop(eval_factors);
    drop(ev_tables);

    let source = CanonicalProverOracle::<F, H, P> {
        parameters: pp.input,
        commitment: &input_root,
        state: &input_state,
    };
    let (
        decomposition,
        borrow_states,
        ((lin_q, lin_rv, lin_mv, lin_off), (gkr_reps, gkr_q, gkr_rv, gkr_mv, gkr_off)),
    ) = packed_decomposition::canonical::gkr::prove_single_deferred_hvzk_with_statistics::<
        F,
        EF,
        H,
        P,
        R,
    >(
        trans,
        &cfg.decomposition::<F>()?,
        &source,
        pp.borrows,
        pp.helper,
        &co[..d].iter().collect::<Vec<_>>(),
        aux,
        &mut crate::packed_extension_lookup::ProverStatistics::default(),
        rng,
    )
    .map_err(convert)?;

    let (mask, b0_ind, target_pub) = extraction_hidden_tables_dimensions(
        pp.coefficients.num_vars(),
        w,
        cfg,
        &a,
        b,
    )?;
    let ext_shape = extraction_hidden_shape_dimensions(pp.coefficients.num_vars(), w);
    let (ext_mask_off, ext_mask) = aux.alloc_packed_zero_mask(&ext_shape).map_err(convert)?;
    trans.append_message(
        b"canonical key-switch hvzk extraction mask offset v1",
        &(ext_mask_off as u64),
    );
    let (zero, subclaim, terminals, _mask_final, chal) = zk_mask::prove_with_mask(
        trans,
        &ext_shape,
        &[co[d].table(), &mask, P::table(final_acc_state), &b0_ind, &target_pub],
        &ext_mask,
    )
    .map_err(convert)?;
    let co_value = pp.coefficients.normalize_values(terminals[0].clone());
    let final_acc_value = pp.coefficients.normalize_values(terminals[2].clone());
    let mask_val = mask.evaluate(&subclaim.query).map_err(convert)?;
    let b0_val = b0_ind.evaluate(&subclaim.query).map_err(convert)?;
    let target_val = target_pub.evaluate(&subclaim.query).map_err(convert)?;

    let co_slot = aux.blind_base_vec(&co_value).map_err(convert)?;
    let fa_slot = aux.blind_base_vec(&final_acc_value).map_err(convert)?;
    trans.append_message(
        b"canonical key-switch hvzk extraction masked values v1",
        &(&co_slot.masked, &fa_slot.masked),
    );
    for lane in 0..w {
        let eq_l = EF::from_base(subclaim.equality[lane]);
        let mut expr = AuxExpr::constant(
            -EF::from_base(subclaim.expected[lane]) - eq_l * EF::from_base(target_val[lane]),
        );
        expr.add_unmasked_base(
            eq_l * EF::from_base(mask_val[lane]),
            co_slot.masked[lane],
            co_slot.offset + lane,
        );
        expr.add_unmasked_base(
            eq_l * EF::from_base(b0_val[lane]),
            fa_slot.masked[lane],
            fa_slot.offset + lane,
        );
        add_packed_zero_mask_lane::<F, EF>(&mut expr, EF::one(), ext_mask_off, &ext_shape, &chal, lane)
            .map_err(convert)?;
        aux.add_zero_eq(expr);
    }

    let borrow_len = decomposition.borrow_commitments.len();
    let fa_queries = final_acc_half_queries(pp.input.width(), acc_base_coeff_query)?;
    let (real_stages_opt, masked_stages, stage_otp_offsets) = build_role2_hvzk_stage_claims(
        d,
        cfg.n,
        borrow_len,
        Some((iv, neg_iv)),
        (
            iq,
            iq_a,
            iv_slot.masked.clone(),
            iv_slot.offset,
            neg_iv_slot.masked.clone(),
            neg_iv_slot.offset,
        ),
        Some(acc_final_evals_real.clone()),
        (
            fa_queries,
            acc_final_evals_masked.clone(),
            acc_final_evals_otp_offsets,
        ),
        Some(prod_rv),
        (prod_q, prod_mv, prod_off),
        Some((lin_rv, gkr_rv)),
        ((lin_q, lin_mv, lin_off), (gkr_reps, gkr_q, gkr_mv, gkr_off)),
        Some((co_value, final_acc_value)),
        (
            subclaim.query,
            co_slot.masked.clone(),
            co_slot.offset,
            fa_slot.masked.clone(),
            fa_slot.offset,
        ),
    )?;
    let real_stages = real_stages_opt.unwrap();
    let stage_otps: Vec<Vec<Vec<Vec<F>>>> = masked_stages
        .iter()
        .zip(&real_stages)
        .map(|(ms, rs)| {
            ms.values_per_table
                .iter()
                .zip(&rs.values_per_table)
                .map(|(mt, rt)| {
                    mt.iter()
                        .zip(rt)
                        .map(|(mv, rv)| {
                            mv.iter()
                                .zip(rv)
                                .map(|(&m, &r)| (m - r).canonicalized())
                                .collect()
                        })
                        .collect()
                })
                .collect()
        })
        .collect();

    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 3 + borrow_len);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(2 * d + 3 + borrow_len);
    for (c, st) in roots.iter().zip(&states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &ko {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    all_roots.push(&input_root);
    all_states.push(&input_state);
    for (c, st) in decomposition.borrow_commitments.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    all_roots.push(final_acc_root);
    all_states.push(final_acc_state);

    let (role2_opening, checks) = pp
        .coefficients
        .open_deferred_multi_root_blinded(
            trans,
            &all_roots,
            &all_states,
            &real_stages,
            &masked_stages,
            &stage_otp_offsets,
            &stage_otps,
            None,
            &mut |len| aux.alloc_base(len).map_err(|e| e.to_string()),
        )
        .map_err(convert)?;
    for chk in checks {
        aux.add_blinded_linear_check(chk).map_err(convert)?;
    }

    Ok(DeferredBackendProof {
        coefficients: roots,
        input: input_root,
        product,
        decomposition,
        extraction: HiddenHvzkExtraction {
            zero,
            masked_co_value: co_slot.masked,
            masked_final_acc_value: fa_slot.masked,
            masked_input_link_value: iv_slot.masked,
            masked_neg_input_link_value: neg_iv_slot.masked,
        },
        role2_opening,
    })
}

#[allow(clippy::too_many_arguments)]
fn verify_deferred_gkr_hvzk_hidden_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    final_acc_root: &Commitment<H::Output>,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals_masked: &[Vec<F>; 2],
    acc_final_evals_otp_offsets: [usize; 2],
    a: &[F],
    b: F,
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &DeferredBackendProof<
        H::Output,
        packed_relation::HvzkDeferredRelationProof<F>,
        packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, H::Output>,
        P::MultiRootProof,
        HiddenHvzkExtraction<F>,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::{AuxExpr, add_packed_zero_mask_lane};
    use sumcheck::packed_zero::zk_mask;

    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    preflight_hidden::<F, EF, H, P>(pp, key, &a)?;
    check_uniform_role2_context::<F, H, P>(pp)?;
    trans.append_message(
        b"packed canonical deferred virtual-ntt hidden-hvzk key switch v1",
        &(),
    );
    bind_virtual_ntt_hidden::<F, EF, H, P>(
        trans,
        pp,
        key,
        final_acc_root,
        &a,
        b,
        &proof.coefficients,
        &proof.input,
    )?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    let w = pp.coefficients.width();
    if proof.extraction.masked_co_value.len() != w
        || proof.extraction.masked_final_acc_value.len() != w
        || proof.extraction.masked_input_link_value.len() != pp.input.width()
        || proof.extraction.masked_neg_input_link_value.len() != pp.input.width()
    {
        return Err(error("hidden hvzk extraction value width mismatch"));
    }
    pp.coefficients
        .validate_values(&proof.extraction.masked_co_value)
        .map_err(convert)?;
    pp.coefficients
        .validate_values(&proof.extraction.masked_final_acc_value)
        .map_err(convert)?;
    pp.input
        .validate_values(&proof.extraction.masked_input_link_value)
        .map_err(convert)?;
    pp.input
        .validate_values(&proof.extraction.masked_neg_input_link_value)
        .map_err(convert)?;

    let (iq, iq_a) =
        hidden_input_link_query::<F, H, P>(trans, pp.input, &proof.input, final_acc_root)?;
    let m_iv = pp
        .input
        .normalize_values(proof.extraction.masked_input_link_value.clone());
    let m_neg_iv = pp
        .input
        .normalize_values(proof.extraction.masked_neg_input_link_value.clone());
    let iv_slot = aux.register_blinded_base_vec(m_iv).map_err(convert)?;
    let neg_iv_slot = aux.register_blinded_base_vec(m_neg_iv).map_err(convert)?;
    for lane in 0..pp.input.width() {
        let mut eq = AuxExpr::zero();
        eq.add_unmasked_base(EF::one(), iv_slot.masked[lane], iv_slot.offset + lane);
        eq.add_unmasked_base(EF::one(), neg_iv_slot.masked[lane], neg_iv_slot.offset + lane);
        aux.add_zero_eq(eq);
    }
    trans.append_message(
        b"canonical key-switch hidden-final hvzk input link eval v1",
        &(&iv_slot.masked, &neg_iv_slot.masked),
    );

    let co = public(pp.coefficients, &proof.coefficients);
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let factors: Vec<_> = (0..d)
        .flat_map(|i| [&co[i], &ko[i]])
        .chain(std::iter::once(&co[d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let prod_masked = packed_relation::verify_deferred_hvzk_canonical::<F, EF, H, P>(
        trans,
        &product_shape_dimensions(pp.evaluations.num_vars(), pp.evaluations.width(), d),
        &factors,
        aux,
        &proof.product,
    )
    .map_err(convert)?;
    let decomp_masked =
        packed_decomposition::canonical::gkr::verify_single_deferred_hvzk::<F, EF, H, P>(
            trans,
            &cfg.decomposition::<F>()?,
            &CanonicalVerifierOracle {
                parameters: pp.input,
                commitment: &proof.input,
            },
            pp.borrows,
            pp.helper,
            &co[..d]
                .iter()
                .map(|s| CanonicalVerifierOracle {
                    parameters: s.parameters,
                    commitment: s.commitment,
                })
                .collect::<Vec<_>>(),
            aux,
            &proof.decomposition,
        )
        .map_err(convert)?;

    let (mask, b0_ind, target_pub) = extraction_hidden_tables_dimensions(
        pp.coefficients.num_vars(),
        w,
        cfg,
        &a,
        b,
    )?;
    let ext_shape = extraction_hidden_shape_dimensions(pp.coefficients.num_vars(), w);
    let ext_mask_off = aux.alloc_packed_zero_mask(&ext_shape).map_err(convert)?;
    trans.append_message(
        b"canonical key-switch hvzk extraction mask offset v1",
        &(ext_mask_off as u64),
    );
    let (subclaim, chal) =
        zk_mask::verify_with_mask(trans, &ext_shape, &proof.extraction.zero).map_err(convert)?;
    let mask_val = mask.evaluate(&subclaim.query).map_err(convert)?;
    let b0_val = b0_ind.evaluate(&subclaim.query).map_err(convert)?;
    let target_val = target_pub.evaluate(&subclaim.query).map_err(convert)?;

    let co_slot = aux
        .register_blinded_base_vec(proof.extraction.masked_co_value.clone())
        .map_err(convert)?;
    let fa_slot = aux
        .register_blinded_base_vec(proof.extraction.masked_final_acc_value.clone())
        .map_err(convert)?;
    trans.append_message(
        b"canonical key-switch hvzk extraction masked values v1",
        &(&co_slot.masked, &fa_slot.masked),
    );
    for lane in 0..w {
        let eq_l = EF::from_base(subclaim.equality[lane]);
        let mut expr = AuxExpr::constant(
            -EF::from_base(subclaim.expected[lane]) - eq_l * EF::from_base(target_val[lane]),
        );
        expr.add_unmasked_base(
            eq_l * EF::from_base(mask_val[lane]),
            co_slot.masked[lane],
            co_slot.offset + lane,
        );
        expr.add_unmasked_base(
            eq_l * EF::from_base(b0_val[lane]),
            fa_slot.masked[lane],
            fa_slot.offset + lane,
        );
        add_packed_zero_mask_lane::<F, EF>(&mut expr, EF::one(), ext_mask_off, &ext_shape, &chal, lane)
            .map_err(convert)?;
        aux.add_zero_eq(expr);
    }

    let borrow_len = proof.decomposition.borrow_commitments.len();
    let fa_queries = final_acc_half_queries(pp.input.width(), acc_base_coeff_query)?;
    let (_, masked_stages, stage_otp_offsets) = build_role2_hvzk_stage_claims(
        d,
        cfg.n,
        borrow_len,
        None,
        (
            iq,
            iq_a,
            iv_slot.masked,
            iv_slot.offset,
            neg_iv_slot.masked,
            neg_iv_slot.offset,
        ),
        None,
        (
            fa_queries,
            acc_final_evals_masked.clone(),
            acc_final_evals_otp_offsets,
        ),
        None,
        prod_masked,
        None,
        decomp_masked,
        None,
        (
            subclaim.query,
            co_slot.masked,
            co_slot.offset,
            fa_slot.masked,
            fa_slot.offset,
        ),
    )?;

    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(2 * d + 3 + borrow_len);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(ko.iter().map(|k| k.commitment));
    all_roots.push(&proof.input);
    all_roots.extend(proof.decomposition.borrow_commitments.iter());
    all_roots.push(final_acc_root);
    let checks = pp
        .coefficients
        .verify_deferred_multi_root_blinded(
            trans,
            &all_roots,
            &masked_stages,
            &stage_otp_offsets,
            None,
            &proof.role2_opening,
            &mut |len| aux.alloc_base(len).map_err(|e| e.to_string()),
        )
        .map_err(convert)?;
    for chk in checks {
        aux.add_blinded_linear_check(chk).map_err(convert)?;
    }
    Ok(())
}

/// Constant-size-in-`K` **Protocol-18 Wave-7 Hypercube-Stacked Zero-Acc Role-2 Key-Switch Proof**:
/// Stacks all `K` gates' key-switch witness tables along `[half (1) | gate (g_bits) | poly (N)]`
/// into CONSTANT `d + 1 + borrow_len` (`26`) tables instead of `26 * K` separate tables, and
/// eliminates `final_accumulators_per_gate` (`-16.0 KiB/gate`) by binding directly to the
/// Blind-Rotation `a_final(q_poly, q_gate)` wire evaluation!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HypercubeKeySwitchProof<F: Field, EF: Field, O, M> {
    pub ks_stacked_coefficients: Vec<Commitment<O>>,
    pub ks_stacked_borrows: Vec<Commitment<O>>,
    pub input_digit_evals: Vec<Vec<F>>,
    pub product_checks: Vec<sumcheck::packed_zero::ZeroProof<F>>,
    pub product_key_values: Vec<Vec<Vec<F>>>,
    pub product_stacked_co_ntt_values: Vec<Vec<Vec<F>>>,
    pub decomposition: crate::packed_extension_lookup::canonical::mult_gkr::Proof<F, EF, ()>,
    pub extraction_zero: sumcheck::packed_zero::ZeroProof<F>,
    pub extraction_value: Vec<F>,
    pub ks_witness_opening: M,
    /// `None` when `ks_key` is embedded in `br_key`'s joint LiftWHIR Merkle tree (Wave-10
    /// Cross-Role Static-Key Batching: opened together inside `role0_key_opening`, 3 total
    /// WHIR openings!); `Some(...)` for legacy non-batched `preprocess_gkr_with_hash`.
    pub ks_key_opening: Option<M>,
}

/// Committed prover state for Phase 1 of Hypercube-Stacked Zero-Acc Role-2 Key-Switching
/// (committed BEFORE squeezing the cross-role zero-acc handoff challenge `(q_poly, q_gate, q_half)`).
pub struct HypercubeKsCommitted<F, H, P>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    pub stacked_pp: P,
    pub stacked_helper: P,
    pub commits: Vec<Commitment<H::Output>>,
    pub states: Vec<P::State>,
    pub d: usize,
    pub borrow_len: usize,
    pub num_gates: usize,
    pub g_bits: usize,
    _marker: std::marker::PhantomData<F>,
}

fn expand_ks_query_with_tau<F: algebra::PrimeField>(
    base_q: &[algebra::matrix_weighted::MatrixPair<F>],
    c_vars: usize,
    g_bits: usize,
    width: usize,
    tau: F,
) -> Result<Vec<algebra::matrix_weighted::MatrixPair<F>>, Error> {
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    if g_bits == 0 {
        return Ok(base_q.to_vec());
    }
    let id = Matrix::identity(width).map_err(convert)?;
    let mut out = Vec::with_capacity(base_q.len() + g_bits);
    out.extend_from_slice(&base_q[..c_vars]);
    let mut cur = tau;
    for _ in 0..g_bits {
        let scaled = Matrix::new(
            width,
            id.values().iter().map(|&v| cur * v).collect(),
        )
        .map_err(convert)?;
        out.push(MatrixPair {
            zero: id.clone(),
            one: scaled,
        });
        cur *= cur;
    }
    out.extend_from_slice(&base_q[c_vars..]);
    Ok(out)
}

fn build_hypercube_ks_extraction_mask<F: NTTField>(
    stacked_vars: usize,
    width: usize,
    cfg: &Config,
    num_gates: usize,
) -> Result<PackedTable<F>, Error> {
    let k_pad = num_gates.next_power_of_two();
    let n = cfg.n;
    let half_len = k_pad * n;
    let total_len = 2 * half_len;
    let mut mask = vec![F::zero(); total_len];
    for g in 0..num_gates {
        let lo_off = g * n;
        let hi_off = half_len + g * n;
        mask[lo_off] = F::one();
        for i in 1..cfg.lwe {
            mask[lo_off + n - i] = F::one();
        }
        mask[hi_off] = F::one();
    }
    PackedTable::new(stacked_vars, width, mask).map_err(convert)
}

fn build_hypercube_ks_extraction_tables<F: NTTField>(
    stacked_vars: usize,
    width: usize,
    cfg: &Config,
    num_gates: usize,
    out_as: &[&[F]],
    out_bs: &[F],
    final_acc_b0s: &[F],
) -> Result<(PackedTable<F>, PackedTable<F>), Error> {
    let k_pad = num_gates.next_power_of_two();
    let n = cfg.n;
    let half_len = k_pad * n;
    let total_len = 2 * half_len;
    let bias = packed_monomial::nand_lut::<F>(n, 1).map_err(convert)?[0];
    let mut mask = vec![F::zero(); total_len];
    let mut target = vec![F::zero(); total_len];
    for g in 0..num_gates {
        if out_as[g].len() != cfg.lwe {
            return Err(error("hypercube KS extraction out_a length mismatch"));
        }
        let lo_off = g * n;
        let hi_off = half_len + g * n;
        mask[lo_off] = F::one();
        target[lo_off] = out_as[g][0];
        for i in 1..cfg.lwe {
            mask[lo_off + n - i] = F::one();
            target[lo_off + n - i] = -out_as[g][i];
        }
        mask[hi_off] = F::one();
        target[hi_off] = out_bs[g] - final_acc_b0s[g] - bias;
    }
    Ok((
        PackedTable::new(stacked_vars, width, mask).map_err(convert)?,
        PackedTable::new(stacked_vars, width, target).map_err(convert)?,
    ))
}

/// Phase 1: Stack `K` gates' KS witness tables along `[half | gate | poly]`, compute stacked
/// borrows, and commit all CONSTANT `d + 1 + borrow_len` (`26`) tables in ONE joint tree!
pub(crate) fn commit_hypercube_ks_stacked_inner<F, H, P, R>(
    pp: &Parameters<'_, P>,
    cfg: &Config,
    coefficients_per_gate: &[Vec<PackedTable<F>>],
    rng: &mut R,
) -> Result<HypercubeKsCommitted<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let num_gates = coefficients_per_gate.len();
    if num_gates == 0 {
        return Err(error("hypercube KS requires num_gates >= 1"));
    }
    check_uniform_role2_context::<F, H, P>(pp)?;
    let d = cfg.digits::<F>()?;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let width = pp.coefficients.width();
    let base_vars = pp.coefficients.num_vars();
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + g_bits;
    let n = cfg.n;
    let half_len = k_pad * n;
    let total_len = 2 * half_len;

    let stacked_pp = pp
        .coefficients
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("backend does not support hypercube KS stacking"))?
        .map_err(convert)?;
    let stacked_helper = pp
        .helper
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("helper backend does not support hypercube KS stacking"))?
        .map_err(convert)?;

    for coeffs in coefficients_per_gate {
        if coeffs.len() != d + 1
            || coeffs
                .iter()
                .any(|t| t.num_vars() != base_vars || t.width() != width)
        {
            return Err(error("hypercube KS private coefficient source shape mismatch"));
        }
    }

    let mut stacked_tables: Vec<PackedTable<F>> = (0..d + 1)
        .into_par_iter()
        .map(|slot| -> Result<PackedTable<F>, Error> {
            let mut vals = vec![F::zero(); total_len];
            let (lo, hi) = vals.split_at_mut(half_len);
            for g in 0..num_gates {
                let src = coefficients_per_gate[g][slot].values();
                lo[g * n..(g + 1) * n].copy_from_slice(&src[..n]);
                hi[g * n..(g + 1) * n].copy_from_slice(&src[n..2 * n]);
            }
            PackedTable::new(stacked_vars, width, vals).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let stacked_decomp_cfg = packed_decomposition::Config::new::<F>(
        decomp_cfg.radix().map_err(convert)?.ilog2(),
        total_len,
        decomp_cfg.repetitions(),
    )
    .map_err(convert)?;
    let pre_borrows =
        packed_decomposition::canonical::gkr::precompute_single_borrow_tables_from_digits::<F>(
            &stacked_decomp_cfg,
            stacked_vars,
            width,
            &stacked_tables[..d],
        )
        .map_err(convert)?;
    let borrow_len = pre_borrows.len();
    stacked_tables.extend(pre_borrows);

    let (commits, states) = stacked_pp.commit_group(&stacked_tables, rng).map_err(convert)?;
    Ok(HypercubeKsCommitted {
        stacked_pp,
        stacked_helper,
        commits,
        states,
        d,
        borrow_len,
        num_gates,
        g_bits,
        _marker: std::marker::PhantomData,
    })
}

/// Phase 2: Prove Hypercube-Stacked Zero-Acc Role-2 Key-Switching directly against the committed
/// `26` stacked tables and the Blind-Rotation `a_final(q_poly, q_gate)` wire evaluation!
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_hypercube_ks_zero_acc_committed_inner<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    committed: HypercubeKsCommitted<F, H, P>,
    out_as: &[&[F]],
    out_bs: &[F],
    final_acc_b0s: &[F],
    q_fin_poly: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_gate: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_half: &algebra::matrix_weighted::MatrixPair<F>,
    a_final_at_q: &[F],
    defer_ks_key_opening: bool,
    zero_wire_mode: bool,
    rng: &mut R,
) -> Result<
    (
        HypercubeKeySwitchProof<F, EF, H::Output, P::MultiRootProof>,
        Option<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_monomial::canonical::VirtualNttQueryPlan;
    let HypercubeKsCommitted {
        stacked_pp,
        stacked_helper,
        commits,
        states,
        d,
        borrow_len,
        num_gates,
        g_bits,
        ..
    } = committed;
    let cfg = &key.expected.config;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let radix = usize_to_field_ks::<F>(decomp_cfg.radix().map_err(convert)?);
    let width = pp.coefficients.width();
    let base_vars = pp.coefficients.num_vars();
    let stacked_vars = base_vars + g_bits;
    let c_vars = (cfg.n / width).ilog2() as usize;
    let k_pad = num_gates.next_power_of_two();
    let n = cfg.n;
    let half_len = k_pad * n;

    let norm_as: Vec<Vec<F>> = out_as
        .iter()
        .map(|a| pp.coefficients.normalize_values(a.to_vec()))
        .collect();
    let norm_bs: Vec<F> = out_bs
        .iter()
        .map(|&b| pp.coefficients.normalize_values(vec![b])[0])
        .collect();
    let norm_b0s: Vec<F> = final_acc_b0s
        .iter()
        .map(|&b0| pp.coefficients.normalize_values(vec![b0])[0])
        .collect();
    let norm_a_refs: Vec<&[F]> = norm_as.iter().map(Vec::as_slice).collect();

    let ks_stacked_coefficients = commits[..d + 1].to_vec();
    let ks_stacked_borrows = commits[d + 1..].to_vec();

    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    if zero_wire_mode {
        trans.append_message(
            b"HasteBoots Hypercube Stacked Zero-Acc Role-2 KS zero-wire v18",
            &(
                num_gates as u64,
                key.expected(),
                EF::D as u64,
                contexts,
                stacked_pp.context().map_err(convert)?,
                &norm_b0s,
                &ks_stacked_coefficients,
                &ks_stacked_borrows,
            ),
        );
    } else {
        trans.append_message(
            b"HasteBoots Hypercube Stacked Zero-Acc Role-2 KS v18",
            &(
                num_gates as u64,
                key.expected(),
                EF::D as u64,
                contexts,
                stacked_pp.context().map_err(convert)?,
                &norm_as,
                &norm_bs,
                &norm_b0s,
                &ks_stacked_coefficients,
                &ks_stacked_borrows,
            ),
        );
    }

    // 1. Zero-Acc Virtual-Input Check at `q_ks_in = [q_fin_poly | q_fin_gate | q_fin_half]`!
    let mut q_ks_in = Vec::with_capacity(c_vars + g_bits + 1);
    q_ks_in.extend_from_slice(q_fin_poly);
    q_ks_in.extend_from_slice(q_fin_gate);
    q_ks_in.push(q_fin_half.clone());

    let co_tables: Vec<&PackedTable<F>> = (0..d + 1).map(|i| P::table(&states[i])).collect();
    let input_digit_evals: Vec<Vec<F>> = (0..d)
        .into_par_iter()
        .map(|j| co_tables[j].evaluate(&q_ks_in).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .map(|v| stacked_pp.normalize_values(v))
        .collect();
    trans.append_message(
        b"HasteBoots Hypercube KS virtual input digit evals v18",
        &input_digit_evals,
    );
    // Sanity-check exact radix identity against `-(q_fin_half.0 + q_fin_half.1) * a_final_at_q`!
    {
        let neg_a: Vec<F> = a_final_at_q.iter().map(|&v| -v).collect();
        let mut expected_iv = vec![F::zero(); width];
        q_fin_half.zero.add_mul(&neg_a, &mut expected_iv);
        q_fin_half.one.add_mul(&neg_a, &mut expected_iv);
        let mut recon = vec![F::zero(); width];
        let mut power = F::one();
        for dv in &input_digit_evals {
            for lane in 0..width {
                recon[lane] += power * dv[lane];
            }
            power *= radix;
        }
        if stacked_pp.normalize_values(recon) != stacked_pp.normalize_values(expected_iv) {
            return Err(error("hypercube KS zero-acc input reconstruction mismatch"));
        }
    }

    // 2. Shared-Key Folded Product (`3` folds for `E3`, `5` for `E5`, CONSTANT `d + 1` stacked tables!)
    let ko = key.oracles(pp.key)?;
    let log_n = n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let tau_powers = build_fold_tau_powers(trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let prod_shape = product_shape_dimensions(pp.evaluations.num_vars(), width, d);
    let base_table_len = 2 * n;

    let mut product_checks = Vec::with_capacity(num_folds);
    let mut prod_queries = Vec::with_capacity(num_folds);
    let mut prod_queries_stacked = Vec::with_capacity(num_folds);
    let mut product_key_values: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_folds); d];

    for c in 0..num_folds {
        let tp = &tau_powers[c];
        let tau = if num_gates > 1 { tp[1] } else { F::one() };
        let folded_ev: Vec<PackedTable<F>> = (0..d + 1)
            .into_par_iter()
            .map(|i| {
                let src = co_tables[i].values();
                let mut v = vec![F::zero(); base_table_len];
                let (v_lo, v_hi) = v.split_at_mut(n);
                for g in 0..num_gates {
                    let sc = tp[g];
                    F::add_scaled_slice(v_lo, &src[g * n..(g + 1) * n], sc);
                    F::add_scaled_slice(v_hi, &src[half_len + g * n..half_len + (g + 1) * n], sc);
                }
                let native = F::get_ntt_table(log_n).map_err(convert)?;
                native.transform_slice(v_lo);
                native.transform_slice(v_hi);
                PackedTable::new(base_vars, width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let eval_factors: Vec<&PackedTable<F>> = (0..d)
            .flat_map(|i| [&folded_ev[i], ko[i].table()])
            .chain(std::iter::once(&folded_ev[d]))
            .collect();
        let (zero, subclaim, terminals) =
            packed_zero::prove_with_borrowed_terminal_values(trans, &prod_shape, &eval_factors)
                .map_err(convert)?;
        for i in 0..d {
            product_key_values[i].push(pp.key.normalize_values(terminals[2 * i + 1].clone()));
        }
        let q_stacked = expand_ks_query_with_tau(&subclaim.query, c_vars, g_bits, width, tau)?;
        product_checks.push(zero);
        prod_queries.push(subclaim.query);
        prod_queries_stacked.push(q_stacked);
    }

    let prod_plans: Vec<VirtualNttQueryPlan<F>> = prod_queries_stacked
        .iter()
        .map(|q| VirtualNttQueryPlan::new(n, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let product_stacked_co_ntt_values: Vec<Vec<Vec<F>>> = co_tables
        .par_iter()
        .map(|&t| {
            prod_plans
                .iter()
                .map(|pl| pl.evaluate(t).map_err(convert))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .map(|per_fold| {
            per_fold
                .into_iter()
                .map(|v| stacked_pp.normalize_values(v))
                .collect()
        })
        .collect();
    trans.append_message(
        b"HasteBoots Hypercube KS shared-key product evals v18",
        &(&product_key_values, &product_stacked_co_ntt_values),
    );

    // 3. ONE Stacked Multiplicative-GKR directly on the CONSTANT `d + borrow_len` (`25`) tables!
    let gkr_oracles_owned: Vec<CanonicalProverOracle<'_, F, H, P>> = (0..d)
        .chain(d + 1..d + 1 + borrow_len)
        .map(|slot| CanonicalProverOracle {
            parameters: &stacked_pp,
            commitment: &commits[slot],
            state: &states[slot],
        })
        .collect();
    let gkr_refs: Vec<&CanonicalProverOracle<'_, F, H, P>> = gkr_oracles_owned.iter().collect();
    let (decomposition, gkr_claims) =
        packed_decomposition::canonical::gkr::prove_hypercube_stacked_single_virtual_deferred::<
            F,
            EF,
            H,
            P,
            R,
        >(
            trans,
            &decomp_cfg,
            &stacked_helper,
            &gkr_refs,
            &mut crate::packed_extension_lookup::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)?;
    drop(gkr_refs);
    drop(gkr_oracles_owned);

    // 4. ONE Hypercube-Stacked Extraction ZeroCheck across all `K` gates!
    let ext_shape = extraction_shape_dimensions(stacked_vars, width);
    let (stacked_mask, stacked_target) = build_hypercube_ks_extraction_tables(
        stacked_vars,
        width,
        cfg,
        num_gates,
        &norm_a_refs,
        &norm_bs,
        &norm_b0s,
    )?;
    let (extraction_zero, ext_subclaim, ext_terminals) =
        packed_zero::prove_with_borrowed_terminal_values(
            trans,
            &ext_shape,
            &[co_tables[d], &stacked_mask, &stacked_target],
        )
        .map_err(convert)?;
    let extraction_value = stacked_pp.normalize_values(ext_terminals[0].clone());
    let target_at_ext_q = stacked_pp.normalize_values(
        stacked_target
            .evaluate(&ext_subclaim.query)
            .map_err(convert)?,
    );
    ext_subclaim
        .check(
            &ext_shape,
            &[
                extraction_value.clone(),
                stacked_mask.evaluate(&ext_subclaim.query).map_err(convert)?,
                target_at_ext_q.clone(),
            ],
        )
        .map_err(convert)?;
    let ext_query_out = ext_subclaim.query.clone();

    // 5. Execute ONE opening of the CONSTANT `d + 1 + borrow_len` (`26`) stacked KS witness tables
    //    + ONE tiny opening of the `d` (`13`) preprocessed `ks_key` tables!
    let (gkr_reps, gkr_queries, gkr_vals) = gkr_claims;
    let gkr_indices: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < d {
                Ok(reg_idx)
            } else if reg_idx - d < borrow_len {
                Ok(d + 1 + (reg_idx - d))
            } else {
                Err(error("hypercube KS GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let wit_stages = vec![
        DeferredStageClaim {
            table_indices: (0..d).collect(),
            queries: vec![q_ks_in],
            values_per_table: input_digit_evals.iter().cloned().map(|v| vec![v]).collect(),
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: (0..d + 1).collect(),
            queries: prod_queries_stacked,
            values_per_table: product_stacked_co_ntt_values.clone(),
            ntt_poly_size: Some(n),
        },
        DeferredStageClaim {
            table_indices: gkr_indices,
            queries: gkr_queries,
            values_per_table: gkr_vals,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![d],
            queries: vec![ext_subclaim.query],
            values_per_table: vec![vec![extraction_value.clone()]],
            ntt_poly_size: None,
        },
    ];
    let wit_roots: Vec<&Commitment<H::Output>> = commits.iter().collect();
    let wit_states: Vec<&P::State> = states.iter().collect();
    let ks_witness_opening = stacked_pp
        .open_deferred_multi_root(trans, &wit_roots, &wit_states, &wit_stages)
        .map_err(convert)?;
    P::drop_states(states);

    let (ks_key_opening, deferred_prod_queries) = if defer_ks_key_opening {
        (None, Some(prod_queries))
    } else {
        let key_roots: Vec<&Commitment<H::Output>> = ko.iter().map(|k| k.commitment).collect();
        let key_states: Vec<&P::State> = ko.iter().map(|k| k.state).collect();
        let key_stages = vec![DeferredStageClaim {
            table_indices: (0..d).collect(),
            queries: prod_queries,
            values_per_table: product_key_values.clone(),
            ntt_poly_size: None,
        }];
        let opening = pp
            .key
            .open_deferred_multi_root(trans, &key_roots, &key_states, &key_stages)
            .map_err(convert)?;
        (Some(opening), None)
    };

    Ok((
        HypercubeKeySwitchProof {
            ks_stacked_coefficients,
            ks_stacked_borrows,
            input_digit_evals,
            product_checks,
            product_key_values,
            product_stacked_co_ntt_values,
            decomposition,
            extraction_zero,
            extraction_value,
            ks_witness_opening,
            ks_key_opening,
        },
        deferred_prod_queries,
        ext_query_out,
        target_at_ext_q,
    ))
}

/// Verify a Wave-7 Hypercube-Stacked Zero-Acc Role-2 Key-Switch proof!
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_hypercube_ks_zero_acc_inner<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    out_as: Option<&[&[F]]>,
    out_bs: Option<&[F]>,
    target_eval_override: Option<&[F]>,
    final_acc_b0s: &[F],
    q_fin_poly: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_gate: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_half: &algebra::matrix_weighted::MatrixPair<F>,
    a_final_at_q: &[F],
    proof: &HypercubeKeySwitchProof<F, EF, H::Output, P::MultiRootProof>,
    defer_ks_key_opening: bool,
) -> Result<
    (
        Option<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = final_acc_b0s.len();
    let zero_wire_mode = target_eval_override.is_some();
    if num_gates == 0 {
        return Err(error("hypercube KS verify gate count mismatch"));
    }
    if zero_wire_mode {
        if out_as.is_some() || out_bs.is_some() {
            return Err(error("hypercube KS zero-wire mode does not accept public outputs"));
        }
    } else if out_as.map_or(true, |v| v.len() != num_gates)
        || out_bs.map_or(true, |v| v.len() != num_gates)
    {
        return Err(error("hypercube KS verify gate count mismatch"));
    }
    check_uniform_role2_context::<F, H, P>(pp)?;
    let cfg = &key.config;
    let d = cfg.digits::<F>()?;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let radix = usize_to_field_ks::<F>(decomp_cfg.radix().map_err(convert)?);
    let goldilocks_1bit = packed_decomposition::canonical::gkr::is_goldilocks_radix8::<F>(&decomp_cfg);
    let borrow_len = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    let width = pp.coefficients.width();
    let base_vars = pp.coefficients.num_vars();
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + g_bits;
    let c_vars = (cfg.n / width).ilog2() as usize;
    let n = cfg.n;

    if proof.ks_stacked_coefficients.len() != d + 1
        || proof.ks_stacked_borrows.len() != borrow_len
        || proof.input_digit_evals.len() != d
    {
        return Err(error("hypercube KS proof shape mismatch"));
    }

    let stacked_pp = pp
        .coefficients
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("backend does not support hypercube KS stacking"))?
        .map_err(convert)?;
    let stacked_helper = pp
        .helper
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("helper backend does not support hypercube KS stacking"))?
        .map_err(convert)?;

    let norm_b0s: Vec<F> = final_acc_b0s
        .iter()
        .map(|&b0| pp.coefficients.normalize_values(vec![b0])[0])
        .collect();
    let (norm_as_opt, norm_bs_opt) = if let (Some(oa), Some(ob)) = (out_as, out_bs) {
        let norm_as: Vec<Vec<F>> = oa
            .iter()
            .map(|a| pp.coefficients.normalize_values(a.to_vec()))
            .collect();
        let norm_bs: Vec<F> = ob
            .iter()
            .map(|&b| pp.coefficients.normalize_values(vec![b])[0])
            .collect();
        (Some(norm_as), Some(norm_bs))
    } else {
        (None, None)
    };

    let contexts = [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.input,
        pp.borrows,
        pp.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect::<Result<Vec<_>, _>>()?;
    if zero_wire_mode {
        trans.append_message(
            b"HasteBoots Hypercube Stacked Zero-Acc Role-2 KS zero-wire v18",
            &(
                num_gates as u64,
                key,
                EF::D as u64,
                contexts,
                stacked_pp.context().map_err(convert)?,
                &norm_b0s,
                &proof.ks_stacked_coefficients,
                &proof.ks_stacked_borrows,
            ),
        );
    } else {
        trans.append_message(
            b"HasteBoots Hypercube Stacked Zero-Acc Role-2 KS v18",
            &(
                num_gates as u64,
                key,
                EF::D as u64,
                contexts,
                stacked_pp.context().map_err(convert)?,
                norm_as_opt.as_ref().unwrap(),
                norm_bs_opt.as_ref().unwrap(),
                &norm_b0s,
                &proof.ks_stacked_coefficients,
                &proof.ks_stacked_borrows,
            ),
        );
    }

    // 1. Verify Zero-Acc Virtual-Input radix identity against `a_final_at_q`!
    let mut q_ks_in = Vec::with_capacity(c_vars + g_bits + 1);
    q_ks_in.extend_from_slice(q_fin_poly);
    q_ks_in.extend_from_slice(q_fin_gate);
    q_ks_in.push(q_fin_half.clone());

    for dv in &proof.input_digit_evals {
        stacked_pp.validate_values(dv).map_err(convert)?;
    }
    trans.append_message(
        b"HasteBoots Hypercube KS virtual input digit evals v18",
        &proof.input_digit_evals,
    );
    {
        let neg_a: Vec<F> = a_final_at_q.iter().map(|&v| -v).collect();
        let mut expected_iv = vec![F::zero(); width];
        q_fin_half.zero.add_mul(&neg_a, &mut expected_iv);
        q_fin_half.one.add_mul(&neg_a, &mut expected_iv);
        let mut recon = vec![F::zero(); width];
        let mut power = F::one();
        for dv in &proof.input_digit_evals {
            for lane in 0..width {
                recon[lane] += power * dv[lane];
            }
            power *= radix;
        }
        if stacked_pp.normalize_values(recon) != stacked_pp.normalize_values(expected_iv) {
            return Err(error("hypercube KS zero-acc input reconstruction mismatch"));
        }
    }

    // 2. Verify Shared-Key Folded Product ZeroChecks!
    let ko = public_oracles::<F, H, P>(pp.key, key)?;
    let tau_powers = build_fold_tau_powers(trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let prod_shape = product_shape_dimensions(pp.evaluations.num_vars(), width, d);
    if proof.product_checks.len() != num_folds
        || proof.product_key_values.len() != d
        || proof.product_stacked_co_ntt_values.len() != d + 1
    {
        return Err(error("hypercube KS product proof shape mismatch"));
    }
    for kv in &proof.product_key_values {
        if kv.len() != num_folds {
            return Err(error("hypercube KS key_values fold count mismatch"));
        }
        for v in kv {
            pp.key.validate_values(v).map_err(convert)?;
        }
    }
    for cv in &proof.product_stacked_co_ntt_values {
        if cv.len() != num_folds {
            return Err(error("hypercube KS stacked_co_ntt fold count mismatch"));
        }
        for v in cv {
            stacked_pp.validate_values(v).map_err(convert)?;
        }
    }
    let mut prod_queries = Vec::with_capacity(num_folds);
    let mut prod_queries_stacked = Vec::with_capacity(num_folds);
    for c in 0..num_folds {
        let tau = if num_gates > 1 { tau_powers[c][1] } else { F::one() };
        let subclaim = packed_zero::verify(trans, &prod_shape, &proof.product_checks[c])
            .map_err(convert)?;
        let mut terms = Vec::with_capacity(2 * d + 1);
        for i in 0..d {
            terms.push(proof.product_stacked_co_ntt_values[i][c].clone());
            terms.push(proof.product_key_values[i][c].clone());
        }
        terms.push(proof.product_stacked_co_ntt_values[d][c].clone());
        subclaim.check(&prod_shape, &terms).map_err(convert)?;
        let q_stacked = expand_ks_query_with_tau(&subclaim.query, c_vars, g_bits, width, tau)?;
        prod_queries.push(subclaim.query);
        prod_queries_stacked.push(q_stacked);
    }
    trans.append_message(
        b"HasteBoots Hypercube KS shared-key product evals v18",
        &(&proof.product_key_values, &proof.product_stacked_co_ntt_values),
    );

    // 3. Verify Stacked Multiplicative-GKR!
    let gkr_oracles: Vec<CanonicalVerifierOracle<'_, H::Output, P>> = proof
        .ks_stacked_coefficients[..d]
        .iter()
        .chain(proof.ks_stacked_borrows.iter())
        .map(|commitment| CanonicalVerifierOracle {
            parameters: &stacked_pp,
            commitment,
        })
        .collect();
    let gkr_claims =
        packed_decomposition::canonical::gkr::verify_hypercube_stacked_single_virtual_deferred::<
            F,
            EF,
            H,
            P,
        >(
            trans,
            &decomp_cfg,
            &stacked_helper,
            &gkr_oracles,
            &proof.decomposition,
        )
        .map_err(convert)?;

    // 4. Verify Stacked Extraction ZeroCheck!
    let ext_shape = extraction_shape_dimensions(stacked_vars, width);
    let ext_subclaim =
        packed_zero::verify(trans, &ext_shape, &proof.extraction_zero).map_err(convert)?;
    stacked_pp
        .validate_values(&proof.extraction_value)
        .map_err(convert)?;
    let (mask_eval, target_eval) = if let Some(target_ov) = target_eval_override {
        if target_ov.len() != width {
            return Err(error("hypercube KS zero-wire target_eval_override width mismatch"));
        }
        stacked_pp.validate_values(target_ov).map_err(convert)?;
        let stacked_mask = build_hypercube_ks_extraction_mask(stacked_vars, width, cfg, num_gates)?;
        (
            stacked_mask.evaluate(&ext_subclaim.query).map_err(convert)?,
            stacked_pp.normalize_values(target_ov.to_vec()),
        )
    } else {
        let norm_as = norm_as_opt.as_ref().unwrap();
        let norm_bs = norm_bs_opt.as_ref().unwrap();
        let norm_a_refs: Vec<&[F]> = norm_as.iter().map(Vec::as_slice).collect();
        let (stacked_mask, stacked_target) = build_hypercube_ks_extraction_tables(
            stacked_vars,
            width,
            cfg,
            num_gates,
            &norm_a_refs,
            norm_bs,
            &norm_b0s,
        )?;
        (
            stacked_mask.evaluate(&ext_subclaim.query).map_err(convert)?,
            stacked_target
                .evaluate(&ext_subclaim.query)
                .map_err(convert)?,
        )
    };
    ext_subclaim
        .check(
            &ext_shape,
            &[proof.extraction_value.clone(), mask_eval, target_eval],
        )
        .map_err(convert)?;
    let ext_query_out = ext_subclaim.query.clone();

    // 5. Verify both deferred multi-root openings (`26` stacked witness tables + `13` key tables)!
    let (gkr_reps, gkr_queries, gkr_vals) = gkr_claims;
    let gkr_indices: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < d {
                Ok(reg_idx)
            } else if reg_idx - d < borrow_len {
                Ok(d + 1 + (reg_idx - d))
            } else {
                Err(error("hypercube KS GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let wit_stages = vec![
        DeferredStageClaim {
            table_indices: (0..d).collect(),
            queries: vec![q_ks_in],
            values_per_table: proof
                .input_digit_evals
                .iter()
                .cloned()
                .map(|v| vec![v])
                .collect(),
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: (0..d + 1).collect(),
            queries: prod_queries_stacked,
            values_per_table: proof.product_stacked_co_ntt_values.clone(),
            ntt_poly_size: Some(n),
        },
        DeferredStageClaim {
            table_indices: gkr_indices,
            queries: gkr_queries,
            values_per_table: gkr_vals,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![d],
            queries: vec![ext_subclaim.query],
            values_per_table: vec![vec![proof.extraction_value.clone()]],
            ntt_poly_size: None,
        },
    ];
    let wit_roots: Vec<&Commitment<H::Output>> = proof
        .ks_stacked_coefficients
        .iter()
        .chain(proof.ks_stacked_borrows.iter())
        .collect();
    stacked_pp
        .verify_deferred_multi_root(trans, &wit_roots, &wit_stages, &proof.ks_witness_opening)
        .map_err(convert)?;

    if defer_ks_key_opening {
        if proof.ks_key_opening.is_some() {
            return Err(error(
                "unexpected standalone ks_key_opening when ks_key is batched into br_key",
            ));
        }
        return Ok((Some(prod_queries), ext_query_out));
    }

    let ks_key_opening = proof
        .ks_key_opening
        .as_ref()
        .ok_or_else(|| error("missing standalone ks_key_opening"))?;
    let key_roots: Vec<&Commitment<H::Output>> = ko.iter().map(|k| k.commitment).collect();
    let key_stages = vec![DeferredStageClaim {
        table_indices: (0..d).collect(),
        queries: prod_queries,
        values_per_table: proof.product_key_values.clone(),
        ntt_poly_size: None,
    }];
    pp.key
        .verify_deferred_multi_root(trans, &key_roots, &key_stages, ks_key_opening)
        .map_err(convert)?;

    Ok((None, ext_query_out))
}

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) mod audit;

/// Final key switching with shared canonical limb comparisons.
pub mod shared;

/// Final key switching with zero-helper-commitment LogUp-GKR limb comparisons.
pub mod gkr;
