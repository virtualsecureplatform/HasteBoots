//! Canonical negative-a digits, native key products and original LWE extraction.
//! This is a final-stage component, not a complete PBS or hiding certificate.
use super::*;
use algebra::{AbstractExtensionField, Field};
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

    // Virtual-NTT: compute `ev_tables` transiently without committing them.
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
        packed_decomposition::canonical::gkr::prove_single_deferred_with_statistics::<F, EF, H, P, R>(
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

    // Virtual-NTT: compute `ev_tables` transiently without committing them.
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

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) mod audit;

/// Final key switching with shared canonical limb comparisons.
pub mod shared;

/// Final key switching with zero-helper-commitment LogUp-GKR limb comparisons.
pub mod gkr;
