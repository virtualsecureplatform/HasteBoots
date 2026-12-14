//! Versioned complete binary NAND PBS composition over canonical PCS backends.
//! This is an experimental proof path, not a whole-proof hiding/security claim.
use super::*;
use crate::packed_oracle::{CanonicalProverOracle, CanonicalVerifierOracle};
use algebra::{AbstractExtensionField, Field};
use ks::canonical::protocol as final_stage;
use pcs::matrix_weighted::backend::{CanonicalPcs, DeferredStageClaim, LiftRowLayout};
use rand::{CryptoRng, Rng};
use rayon::prelude::*;

/// Distinct complete proof framing. Backend and parameters remain caller inputs.
pub const PROTOCOL_VERSION: u32 = 10;
/// Per-role trusted logical geometries, physical capacities and opening budgets.
pub struct Parameters<'a, P> {
    pub coefficients: &'a P,
    pub evaluations: &'a P,
    pub key: &'a P,
    pub inputs: &'a P,
    pub borrows: &'a P,
    pub helper: &'a P,
    pub accumulators: [&'a P; 4],
    pub monomial: &'a P,
    pub final_stage: final_stage::Parameters<'a, P>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BackendProof<
    F: Field,
    O,
    S,
    B,
    D,
    K,
    Had = relation::CanonicalRelationProof<F, S>,
    NttP = Vec<ntt::CanonicalProof<F, B>>,
    Acc = acc::CanonicalProof<F, B>,
    Mono = mono::canonical::Proof<F, O, B, S>,
> {
    pub protocol_version: u32,
    pub coefficients: Vec<Commitment<O>>,
    pub evaluations: Vec<Commitment<O>>,
    pub decomposition_inputs: Vec<Commitment<O>>,
    pub accumulators: Vec<Commitment<O>>,
    pub final_accumulator: Vec<F>,
    pub hadamard: Had,
    pub ntt: NttP,
    pub decomposition: Vec<D>,
    pub accumulator: Acc,
    pub monomial: Mono,
    pub key_switch: K,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}
/// Existing complete version-10 spelling and serialized field order.
pub type Proof<F, EF, O, S, B> = BackendProof<
    F,
    O,
    S,
    B,
    decomp::canonical::Proof<F, EF, O, S, B>,
    final_stage::Proof<F, EF, O, S, B>,
>;
/// Trusted per-source opening allowances derived from the public PBS shape.
pub mod budget;
mod stages;
#[derive(Serialize)]
struct PublicStatement<F> {
    left_a: Vec<F>,
    left_b: F,
    right_a: Vec<F>,
    right_b: F,
    output_a: Vec<F>,
    output_b: F,
}
impl<F: Copy> PublicStatement<F> {
    fn borrowed(&self) -> Statement<'_, F> {
        Statement {
            left_a: &self.left_a,
            left_b: self.left_b,
            right_a: &self.right_a,
            right_b: self.right_b,
            output_a: &self.output_a,
            output_b: self.output_b,
        }
    }
}
fn statement<F, H, P>(pp: &P, s: &Statement<'_, F>) -> PublicStatement<F>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let scalars = pp.normalize_values(vec![s.left_b, s.right_b, s.output_b]);
    PublicStatement {
        left_a: pp.normalize_values(s.left_a.to_vec()),
        left_b: scalars[0],
        right_a: pp.normalize_values(s.right_a.to_vec()),
        right_b: scalars[1],
        output_a: pp.normalize_values(s.output_a.to_vec()),
        output_b: scalars[2],
    }
}
fn validate<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let width = pp.coefficients.width();
    let dims = setup.config.variables(width)?;
    if EF::D == 0 || width < EF::D {
        return Err(error("extension degree/packed width"));
    }
    for p in [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.inputs,
        pp.borrows,
        pp.monomial,
    ]
    .into_iter()
    .chain(pp.accumulators)
    {
        if p.width() != width || p.num_vars() != dims[0] {
            return Err(error("incompatible trusted source geometry"));
        }
        p.context().map_err(convert)?;
    }
    // Source packing stays power-of-two. Helpers may remove only the unused
    // basis padding, and their trusted contexts bind their actual width.
    for (helper, vars) in [(pp.helper, dims[1]), (pp.final_stage.helper, dims[3])] {
        if (helper.width() != width && helper.width() != EF::D) || helper.num_vars() != vars {
            return Err(error("incompatible trusted helper geometry"));
        }
        helper.context().map_err(convert)?;
    }
    let d = setup
        .config
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    if setup.br.roots().len() != 2 * d
        || setup.br.polynomial_size() != setup.config.n
        || setup.br.rounds() != setup.config.lwe
        || setup.br.basis_bits() != setup.config.br_bits
    {
        return Err(error("bootstrapping key/configuration mismatch"));
    }
    for p in [
        pp.final_stage.coefficients,
        pp.final_stage.evaluations,
        pp.final_stage.input,
        pp.final_stage.borrows,
    ] {
        if p.width() != width || p.num_vars() != dims[2] {
            return Err(error("incompatible trusted final-stage geometry"));
        }
        p.context().map_err(convert)?;
    }
    canonical_setup::validate::<F, H, P>(
        &canonical_setup::Parameters {
            source: pp.key,
            helper: pp.helper,
            final_source: pp.final_stage.key,
            final_helper: pp.final_stage.helper,
        },
        setup,
    )?;
    pp.check_opening_limits::<F, H>(&setup.config)?;
    Ok(())
}
fn contexts<F, H, P>(pp: &Parameters<'_, P>) -> Result<Vec<H::Output>, Error>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    [
        pp.coefficients,
        pp.evaluations,
        pp.key,
        pp.inputs,
        pp.borrows,
        pp.helper,
        pp.accumulators[0],
        pp.accumulators[1],
        pp.accumulators[2],
        pp.accumulators[3],
        pp.monomial,
        pp.final_stage.coefficients,
        pp.final_stage.evaluations,
        pp.final_stage.key,
        pp.final_stage.input,
        pp.final_stage.borrows,
        pp.final_stage.helper,
    ]
    .iter()
    .map(|p| p.context().map_err(convert))
    .collect()
}
fn bind_inner<F, EF, H, P, M>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &PublicStatement<F>,
    co: &[Commitment<H::Output>],
    ev: &[Commitment<H::Output>],
    inputs: &[Commitment<H::Output>],
    acc: &[Commitment<H::Output>],
    final_acc: &[F],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    M: stages::Mode,
{
    validate::<F, EF, H, P>(pp, setup)?;
    let count = 2 * setup
        .config
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?
        + 1;
    if co.len() != count
        || ev.len() != count
        || inputs.len() != 2
        || acc.len() != 4
        || final_acc.len() != 2 * setup.config.n
    {
        return Err(error("canonical source or endpoint counts"));
    }
    trans.append_message(
        M::DOMAIN,
        &(
            M::VERSION,
            EF::D,
            setup,
            contexts::<F, H, P>(pp)?,
            s,
            co,
            ev,
            inputs,
            acc,
            final_acc,
        ),
    );
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn bind_virtual_ntt_inner<F, EF, H, P, M>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &PublicStatement<F>,
    co: &[Commitment<H::Output>],
    inputs: &[Commitment<H::Output>],
    acc: &[Commitment<H::Output>],
    final_acc: &[F],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    M: stages::Mode,
{
    validate::<F, EF, H, P>(pp, setup)?;
    let count = 2 * setup
        .config
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?
        + 1;
    if co.len() != count
        || inputs.len() != 2
        || acc.len() != 4
        || final_acc.len() != 2 * setup.config.n
    {
        return Err(error("canonical source or endpoint counts"));
    }
    trans.append_message(
        M::DOMAIN,
        &(
            M::VERSION,
            EF::D,
            setup,
            contexts::<F, H, P>(pp)?,
            s,
            co,
            inputs,
            acc,
            final_acc,
        ),
    );
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn bind_virtual_ntt_hidden_inner<F, EF, H, P, M>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &PublicStatement<F>,
    co: &[Commitment<H::Output>],
    inputs: &[Commitment<H::Output>],
    acc: &[Commitment<H::Output>],
    final_acc_root: &Commitment<H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    M: stages::Mode,
{
    validate::<F, EF, H, P>(pp, setup)?;
    let count = 2 * setup
        .config
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?
        + 1;
    if co.len() != count || inputs.len() != 2 || acc.len() != 4 {
        return Err(error("canonical source counts"));
    }
    trans.append_message(
        M::DOMAIN,
        &(
            M::VERSION,
            EF::D,
            setup,
            contexts::<F, H, P>(pp)?,
            s,
            co,
            inputs,
            acc,
            final_acc_root,
        ),
    );
    Ok(())
}
fn shape<F: NTTField>(vars: usize, width: usize, count: usize) -> PackedShape<F> {
    let mut terms = (0..count)
        .map(|i| (F::one(), vec![2 * i, 2 * i + 1]))
        .collect::<Vec<_>>();
    terms.push((-F::one(), vec![2 * count]));
    PackedShape {
        num_vars: vars,
        width,
        num_factors: 2 * count + 1,
        terms,
    }
}
fn commit<F, H, P, R>(
    pp: &P,
    tables: &[PackedTable<F>],
    rng: &mut R,
) -> Result<(Vec<Commitment<H::Output>>, Vec<P::State>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    Ok(tables
        .iter()
        .map(|t| pp.commit(t, rng).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip())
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
/// Prove every original NAND PBS stage against trusted key owners and ciphertexts.
pub fn prove<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_with_statistics::<F, EF, H, P, R>(
        pp,
        setup,
        s,
        trace,
        rng,
        &mut ProverStatistics::default(),
    )
}
/// Complete phase counters; not proof data or a security-matched timing claim.
pub fn prove_with_statistics<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_inner::<F, EF, H, P, R, stages::PerLimb>(pp, setup, s, trace, rng, stats, None)
}
fn prove_inner<F, EF, H, P, R, D>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    BackendProof<
        F,
        H::Output,
        P::SingleProof,
        P::BatchProof,
        D::Decomposition,
        D::KeySwitch,
        D::Hadamard,
        D::Ntt,
        D::Accumulator,
        D::Monomial,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
    D: stages::Stages<F, EF, H, P>,
{
    let timer = Instant::now();
    let expected = setup.verifier();
    validate::<F, EF, H, P>(pp, &expected)?;
    for oracle in setup
        .br_oracles(pp.key)
        .map_err(convert)?
        .into_iter()
        .chain(setup.ks_oracles(pp.final_stage.key).map_err(convert)?)
    {
        if oracle
            .parameters
            .remaining_openings(oracle.state)
            .map_err(convert)?
            .is_some_and(|n| n < 1)
        {
            return Err(error("exhausted retained native key allowance"));
        }
    }
    let cfg = &expected.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s)?;
    let (co_tables, ac_tables, in_tables, final_acc) = witness(cfg, width, trace)?;
    if co_tables.len() != 2 * d + 1 {
        return Err(error("native digit count"));
    }
    let final_acc = pp.coefficients.normalize_values(final_acc);
    let (coefficients, co_states) = if D::USE_JOINT_GROUPS {
        let (mut c0, mut s0) = pp
            .coefficients
            .commit_group(&co_tables[..2 * d], rng)
            .map_err(convert)?;
        let (c_last, s_last) = pp.coefficients.commit(&co_tables[2 * d], rng).map_err(convert)?;
        c0.push(c_last);
        s0.push(s_last);
        (c0, s0)
    } else {
        commit::<F, H, P, R>(pp.coefficients, &co_tables, rng)?
    };
    drop(co_tables);
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = co_states.iter().map(|state| P::table(state).values()).collect();
    let eval_num_vars = pp.evaluations.num_vars();
    let poly_len = cfg.n;
    let tables = co_slices
        .par_iter()
        .map(|&src| {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let mut v = src.to_vec();
            for poly in v.chunks_exact_mut(poly_len) {
                native.transform_slice(poly);
            }
            PackedTable::new(eval_num_vars, width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, ev_states) = if D::USE_JOINT_GROUPS {
        pp.evaluations.commit_group(&tables, rng).map_err(convert)?
    } else {
        commit::<F, H, P, R>(pp.evaluations, &tables, rng)?
    };
    drop(tables);
    let (accumulators, ac_states) = if D::USE_JOINT_GROUPS {
        let (mut c0, mut s0) = pp.accumulators[0]
            .commit_group(&ac_tables[..2], rng)
            .map_err(convert)?;
        let (c1, s1) = pp.accumulators[2]
            .commit_group(&ac_tables[2..4], rng)
            .map_err(convert)?;
        c0.extend(c1);
        s0.extend(s1);
        (c0, s0)
    } else {
        let pairs = ac_tables
            .iter()
            .zip(pp.accumulators)
            .map(|(t, p)| p.commit(t, rng).map_err(convert))
            .collect::<Result<Vec<_>, _>>()?;
        pairs.into_iter().unzip()
    };
    drop(ac_tables);
    let (decomposition_inputs, in_states) = if D::USE_JOINT_GROUPS {
        pp.inputs.commit_group(&in_tables, rng).map_err(convert)?
    } else {
        commit::<F, H, P, R>(pp.inputs, &in_tables, rng)?
    };
    drop(in_tables);
    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    bind_inner::<F, EF, H, P, D>(
        &mut trans,
        pp,
        &expected,
        &normalized,
        &coefficients,
        &evaluations,
        &decomposition_inputs,
        &accumulators,
        &final_acc,
    )?;
    let co = oracles::<F, H, P>(pp.coefficients, &coefficients, &co_states);
    let ev = oracles::<F, H, P>(pp.evaluations, &evaluations, &ev_states);
    let ac: Vec<_> = accumulators
        .iter()
        .zip(&ac_states)
        .zip(pp.accumulators)
        .map(
            |((commitment, state), parameters)| CanonicalProverOracle::<F, H, P> {
                parameters,
                commitment,
                state,
            },
        )
        .collect();
    let input = oracles::<F, H, P>(pp.inputs, &decomposition_inputs, &in_states);
    let key = setup.br_oracles(pp.key).map_err(convert)?;
    stats.preparation += timer.elapsed();
    let timer = Instant::now();
    let factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [&ev[i], &key[i]])
        .chain(std::iter::once(&ev[2 * d]))
        .collect();
    let hadamard = D::hadamard(
        &mut trans,
        &shape(pp.evaluations.num_vars(), width, 2 * d),
        &factors,
    )?;
    stats.hadamard += timer.elapsed();
    let timer = Instant::now();
    let ntt_shape =
        ntt::Shape::new_canonical::<F, H, P>(pp.coefficients, cfg.n).map_err(convert)?;
    let ntt = D::ntt(&mut trans, &ntt_shape, &co, &ev)?;
    stats.ntt += timer.elapsed();
    let timer = Instant::now();
    let config = cfg.decomposition::<F>()?;
    let d0_refs: Vec<_> = co[..d].iter().collect();
    let d1_refs: Vec<_> = co[d..2 * d].iter().collect();
    let decomposition = D::decompose_pair(
        &mut trans,
        &config,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_refs, &d1_refs],
        &mut stats.canonical_lookup,
        rng,
    )?;
    stats.decomposition += timer.elapsed();
    let timer = Instant::now();
    let sources = [
        &ac[0],
        &ac[1],
        &ac[2],
        &ac[3],
        &co[2 * d],
        &input[0],
        &input[1],
    ];
    let accumulator = D::accumulator(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &final_acc,
        &sources,
    )?;
    stats.accumulator += timer.elapsed();
    let timer = Instant::now();
    let monomial = D::monomial(&mut trans, &plan, pp.monomial, &[&ac[0], &ac[1]], rng)?;
    stats.monomial += timer.elapsed();
    // Every blind-rotation relation now owns its proof messages. Only public
    // roots and final_acc cross into key switching; release the private witness
    // owners before allocating that independent stage's source codewords.
    drop(factors);
    drop((co, ev, input, ac));
    drop((co_states, ev_states, in_states, ac_states));
    let timer = Instant::now();
    let ks_tables = ks::from_native(width, &trace.key_switching_trace).map_err(convert)?;
    let key_switch = D::key_switch(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &final_acc,
        s.output_a,
        s.output_b,
        &ks_tables,
        rng,
    )?;
    stats.key_switch += timer.elapsed();
    Ok(BackendProof {
        protocol_version: D::VERSION,
        coefficients,
        evaluations,
        decomposition_inputs,
        accumulators,
        final_accumulator: final_acc,
        hadamard,
        ntt,
        decomposition,
        accumulator,
        monomial,
        key_switch,
        _marker: std::marker::PhantomData,
    })
}
/// Standalone complete verifier: no native trace, private state or endpoint inputs.
pub fn verify<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &Statement<'_, F>,
    proof: &Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verify_inner::<F, EF, H, P, stages::PerLimb>(pp, setup, s, proof, None)
}
fn verify_inner<F, EF, H, P, D>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &Statement<'_, F>,
    proof: &BackendProof<
        F,
        H::Output,
        P::SingleProof,
        P::BatchProof,
        D::Decomposition,
        D::KeySwitch,
        D::Hadamard,
        D::Ntt,
        D::Accumulator,
        D::Monomial,
    >,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    D: stages::Stages<F, EF, H, P>,
{
    if proof.protocol_version != D::VERSION {
        return Err(error("unsupported canonical complete PBS protocol version"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    pp.coefficients
        .validate_values(&proof.final_accumulator)
        .map_err(convert)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s)?;
    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    bind_inner::<F, EF, H, P, D>(
        &mut trans,
        pp,
        setup,
        &normalized,
        &proof.coefficients,
        &proof.evaluations,
        &proof.decomposition_inputs,
        &proof.accumulators,
        &proof.final_accumulator,
    )?;
    let co = public(pp.coefficients, &proof.coefficients);
    let ev = public(pp.evaluations, &proof.evaluations);
    let input = public(pp.inputs, &proof.decomposition_inputs);
    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;
    let factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [&ev[i], &key[i]])
        .chain(std::iter::once(&ev[2 * d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    D::verify_hadamard(
        &mut trans,
        &shape(pp.evaluations.num_vars(), width, 2 * d),
        &factors,
        &proof.hadamard,
    )?;
    let ntt_shape =
        ntt::Shape::new_canonical::<F, H, P>(pp.coefficients, cfg.n).map_err(convert)?;
    D::verify_ntt(&mut trans, &ntt_shape, &co, &ev, &proof.ntt)?;
    let d0_pub: Vec<_> = co[..d]
        .iter()
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let d1_pub: Vec<_> = co[d..2 * d]
        .iter()
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    D::verify_decomposition_pair(
        &mut trans,
        &cfg.decomposition::<F>()?,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_pub, &d1_pub],
        &proof.decomposition,
    )?;
    let ac: Vec<_> = proof
        .accumulators
        .iter()
        .zip(pp.accumulators)
        .map(|(commitment, parameters)| CanonicalVerifierOracle {
            parameters,
            commitment,
        })
        .collect();
    let sources = [
        &ac[0],
        &ac[1],
        &ac[2],
        &ac[3],
        &co[2 * d],
        &input[0],
        &input[1],
    ]
    .into_iter()
    .map(|s| CanonicalVerifierOracle {
        parameters: s.parameters,
        commitment: s.commitment,
    })
    .collect::<Vec<_>>();
    D::verify_accumulator(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &proof.final_accumulator,
        &sources,
        &proof.accumulator,
    )?;
    D::verify_monomial(
        &mut trans,
        &plan,
        pp.monomial,
        &ac[..2]
            .iter()
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect::<Vec<_>>(),
        &proof.monomial,
    )?;
    D::verify_key_switch(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &proof.final_accumulator,
        s.output_a,
        s.output_b,
        &proof.key_switch,
    )
}

/// Deferred-Role-0 complete PBS payload for Protocol-13 (`ClassicalGkr`) with
/// Virtual-NTT oracle elimination:
/// - ZERO `evaluations[0..2d+1]` or `mono_ev[0..2]` commitments (`504 -> 372` Role-0 physical rows)
/// - ZERO `packed_ntt` sub-proof (`NTT_N^T` folded directly into `role0_opening` stage weights)
/// - Collapses all remaining Role-0 PCS openings into ONE single `role0_opening`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredGkrPayload<
    F: Field,
    O,
    D,
    K,
    M,
    Had = relation::BatchedCanonicalRelationProof<F, ()>,
    Mono = mono::canonical::VirtualDeferredProof<F>,
> {
    pub protocol_version: u32,
    pub coefficients: Vec<Commitment<O>>,
    pub decomposition_inputs: Vec<Commitment<O>>,
    pub accumulators: Vec<Commitment<O>>,
    pub final_accumulator: Vec<F>,
    pub hadamard: Had,
    pub decomposition: D,
    pub accumulator: acc::BatchedCanonicalProof<F, ()>,
    pub monomial: Mono,
    pub role0_opening: M,
    pub key_switch: K,
}

/// Hidden-`final_accumulator` deferred-Role-0 complete PBS payload for Protocol-14 (`ClassicalGkrZk`):
/// replaces the 2048-element plaintext `final_accumulator: Vec<F>` with a 64-byte hiding
/// Role-2 ZK-WHIR commitment `final_accumulator: Commitment<O>`, linked across blind rotation
/// and key switching via Schwartz-Zippel random-point openings inside `key_switch.role2_opening`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredGkrZkPayload<
    F: Field,
    O,
    D,
    K,
    M,
    Had,
    Mono,
    Aux,
> {
    pub protocol_version: u32,
    pub coefficients: Vec<Commitment<O>>,
    pub decomposition_inputs: Vec<Commitment<O>>,
    pub accumulators: Vec<Commitment<O>>,
    pub final_accumulator: Commitment<O>,
    pub hadamard: Had,
    pub decomposition: D,
    pub accumulator: acc::HiddenFinalProof<F, ()>,
    pub monomial: Mono,
    pub role0_opening: M,
    pub key_switch: K,
    pub aux_batch: Aux,
}

fn check_uniform_role0_context<F, H, P>(pp: &Parameters<'_, P>) -> Result<(), Error>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let ctx0 = pp.coefficients.context().map_err(convert)?;
    for p in [
        pp.evaluations,
        pp.key,
        pp.inputs,
        pp.borrows,
        pp.monomial,
        pp.accumulators[0],
        pp.accumulators[1],
        pp.accumulators[2],
        pp.accumulators[3],
    ] {
        if p.context().map_err(convert)? != ctx0 {
            return Err(error(
                "deferred Role-0 opening requires uniform Role-0 PCS context",
            ));
        }
    }
    Ok(())
}

/// Deterministic Virtual-NTT Role-0 stage-claim index mapping shared verbatim by prover and verifier.
/// Registry order (`41` tables for `d = 8, borrow_len = 2` -> `372` physical LiftWHIR rows):
///   `0..2d+1`                 -> `co[0..2d+1]`
///   `2d+1..2d+5`              -> `ac[0..4]`
///   `2d+5..2d+7`              -> `in[0..2]`
///   `2d+7..4d+7`              -> `br_key[0..2d]`
///   `4d+7..4d+7+borrow_len`   -> `borrows[0..borrow_len]`
#[allow(clippy::too_many_arguments)]
fn build_role0_stage_claims<F: NTTField>(
    d: usize,
    poly_size: usize,
    borrow_len: usize,
    hadamard_claims: relation::DeferredClaims<F>,
    decomp_claims: decomp::canonical::gkr::DeferredPairClaims<F>,
    acc_claims: acc::DeferredClaims<F>,
    mono_claims: relation::DeferredClaims<F>,
) -> Result<Vec<DeferredStageClaim<F>>, Error> {
    let ac_off = 2 * d + 1;
    let in_off = 2 * d + 5;
    let key_off = 2 * d + 7;
    let borrow_off = 4 * d + 7;

    let (had_q, had_v) = hadamard_claims;
    if had_v.len() != 4 * d + 1 {
        return Err(error("deferred Role-0 hadamard factor count mismatch"));
    }
    let had_ev_idx: Vec<usize> = (0..2 * d + 1).collect();
    let had_key_idx: Vec<usize> = (key_off..key_off + 2 * d).collect();
    let mut had_ev_v = Vec::with_capacity(2 * d + 1);
    let mut had_key_v = Vec::with_capacity(2 * d);
    for i in 0..2 * d {
        had_ev_v.push(had_v[2 * i].clone());
        had_key_v.push(had_v[2 * i + 1].clone());
    }
    had_ev_v.push(had_v[4 * d].clone());

    let ((lin_q, lin_v), (gkr_reps, gkr_q, gkr_v)) = decomp_claims;
    let mut lin_idx = Vec::with_capacity(2 * d + 2);
    lin_idx.push(in_off);
    lin_idx.push(in_off + 1);
    lin_idx.extend(0..2 * d);

    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < 2 * d {
                Ok(reg_idx)
            } else if reg_idx - 2 * d < borrow_len {
                Ok(borrow_off + (reg_idx - 2 * d))
            } else {
                Err(error("deferred GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let (acc_q, acc_v) = acc_claims;
    let acc_idx = vec![
        ac_off,
        ac_off + 1,
        ac_off + 2,
        ac_off + 3,
        2 * d,
        in_off,
        in_off + 1,
    ];

    let (mono_prod_q, mono_prod_v) = mono_claims;
    let mono_prod_idx = vec![ac_off, ac_off + 1];

    Ok(vec![
        DeferredStageClaim {
            table_indices: had_ev_idx,
            queries: had_q.clone(),
            values_per_table: had_ev_v,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: had_key_idx,
            queries: had_q,
            values_per_table: had_key_v,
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
            table_indices: acc_idx,
            queries: acc_q,
            values_per_table: acc_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: mono_prod_idx,
            queries: mono_prod_q,
            values_per_table: mono_prod_v,
            ntt_poly_size: Some(poly_size),
        },
    ])
}

/// Build the deterministic per-table `LiftRowLayout` vector matching the Virtual-NTT Role-0 registry:
/// `[co[0..2d+1], ac[0..4], in[0..2], br_key[0..2d], borrows[0..borrow_len]]`.
/// Reduces the 41 × 16 = 656 logical Role-0 LiftWHIR rows (down from 60 × 16 = 960)
/// to **372 unique physical rows** (21 full_padded × 12 + 20 half_dup × 6 = 252 + 120 = 372,
/// of which only 180 are prover-committed vs 312 before = -42.3% prover-committed rows!).
fn build_role0_layouts(
    d: usize,
    borrow_len: usize,
    full_padded: &LiftRowLayout,
    half_dup: &LiftRowLayout,
) -> Vec<LiftRowLayout> {
    let mut layouts = Vec::with_capacity(4 * d + 7 + borrow_len);
    // co[0..2d] (half_dup) + co[2d] (full_padded)
    layouts.extend((0..2 * d).map(|_| half_dup.clone()));
    layouts.push(full_padded.clone());
    // ac[0..4] (full_padded)
    layouts.extend((0..4).map(|_| full_padded.clone()));
    // in[0..2] (half_dup)
    layouts.extend((0..2).map(|_| half_dup.clone()));
    // br_key[0..2d] (full_padded)
    layouts.extend((0..2 * d).map(|_| full_padded.clone()));
    // borrows[0..borrow_len] (half_dup)
    layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
    layouts
}

pub(super) struct PreparedWitness<F> {
    co_tables: Vec<PackedTable<F>>,
    ac_tables: Vec<PackedTable<F>>,
    in_tables: Vec<PackedTable<F>>,
    final_acc: Vec<F>,
    ks_tables: Vec<PackedTable<F>>,
}

pub(super) fn prepare_witness<F: NTTField>(
    cfg: &Config,
    width: usize,
    trace: &PBSTrace<F>,
) -> Result<PreparedWitness<F>, Error> {
    let (co_tables, ac_tables, in_tables, final_acc) = witness(cfg, width, trace)?;
    let ks_tables = ks::from_native(width, &trace.key_switching_trace).map_err(convert)?;
    Ok(PreparedWitness {
        co_tables,
        ac_tables,
        in_tables,
        final_acc,
        ks_tables,
    })
}

fn prove_deferred_gkr_inner<F, EF, H, P, R, D>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    DeferredGkrPayload<
        F,
        H::Output,
        D::DeferredDecomposition,
        D::DeferredKeySwitch,
        P::MultiRootProof,
        D::DeferredHadamard,
        D::DeferredMonomial,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
    D: stages::DeferredGkrStages<F, EF, H, P>,
{
    let expected = setup.verifier();
    let prepared = prepare_witness(&expected.config, pp.coefficients.width(), trace)?;
    prove_deferred_gkr_prepared::<F, EF, H, P, R, D>(
        pp, setup, s, prepared, rng, stats, transcript,
    )
}

fn prove_deferred_gkr_prepared<F, EF, H, P, R, D>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    prepared: PreparedWitness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    DeferredGkrPayload<
        F,
        H::Output,
        D::DeferredDecomposition,
        D::DeferredKeySwitch,
        P::MultiRootProof,
        D::DeferredHadamard,
        D::DeferredMonomial,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
    D: stages::DeferredGkrStages<F, EF, H, P>,
{
    let timer = Instant::now();
    let expected = setup.verifier();
    validate::<F, EF, H, P>(pp, &expected)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    for oracle in setup
        .br_oracles(pp.key)
        .map_err(convert)?
        .into_iter()
        .chain(setup.ks_oracles(pp.final_stage.key).map_err(convert)?)
    {
        if oracle
            .parameters
            .remaining_openings(oracle.state)
            .map_err(convert)?
            .is_some_and(|n| n < 1)
        {
            return Err(error("exhausted retained native key allowance"));
        }
    }
    let cfg = &expected.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s)?;
    let PreparedWitness {
        co_tables,
        ac_tables,
        in_tables,
        final_acc,
        ks_tables,
    } = prepared;
    if co_tables.len() != 2 * d + 1 || ac_tables.len() != 4 || in_tables.len() != 2 {
        return Err(error("native witness table count"));
    }
    let final_acc = pp.coefficients.normalize_values(final_acc);

    let role0_layout_pair = pp
        .coefficients
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    // Commit `[co_tables, ac_tables, in_tables]` (23 tables) in ONE joint Merkle tree
    // since all three are already materialized simultaneously and opened together in the
    // single deferred Role-0 opening.
    let mut first_group = Vec::with_capacity(2 * d + 7);
    first_group.extend(co_tables);
    first_group.extend(ac_tables);
    first_group.extend(in_tables);
    let (mut c_all, mut s_all) = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let mut first_layouts = Vec::with_capacity(2 * d + 7);
        first_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        first_layouts.push(full_padded.clone());
        first_layouts.extend((0..4).map(|_| full_padded.clone()));
        first_layouts.extend((0..2).map(|_| half_dup.clone()));
        pp.coefficients
            .commit_group_with_layouts_owned(first_group, &first_layouts, rng)
            .map_err(convert)?
    } else {
        pp.coefficients
            .commit_group(&first_group, rng)
            .map_err(convert)?
    };
    let decomposition_inputs = c_all.split_off(2 * d + 5);
    let in_states = s_all.split_off(2 * d + 5);
    let accumulators = c_all.split_off(2 * d + 1);
    let ac_states = s_all.split_off(2 * d + 1);
    let coefficients = c_all;
    let co_states = s_all;

    // Virtual-NTT: compute `ev_tables` transiently (ZERO commitment, ZERO Merkle tree,
    // ZERO codeword memory!). Dropped immediately after `hadamard`.
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = co_states.iter().map(|state| P::table(state).values()).collect();
    let eval_num_vars = pp.evaluations.num_vars();
    let poly_len = cfg.n;
    let active_len = cfg.n * cfg.lwe;
    let ev_tables = co_slices
        .par_iter()
        .enumerate()
        .map(|(idx, &src)| {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let half = src.len() / 2;
            let mut v = vec![F::zero(); src.len()];
            if idx < 2 * d && active_len <= half {
                // `co[0..2d]` is `[pad(x), pad(x)]`: NTT only `0..active_len`, then mirror.
                v[..active_len].copy_from_slice(&src[..active_len]);
                for poly in v[..active_len].chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
                v.copy_within(0..active_len, half);
            } else if active_len <= half {
                // `co[2d]` is `[pad(a), pad(b)]`: NTT only active prefix of each half.
                v[..active_len].copy_from_slice(&src[..active_len]);
                v[half..half + active_len].copy_from_slice(&src[half..half + active_len]);
                for poly in v[..active_len].chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
                for poly in v[half..half + active_len].chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
            } else {
                v.copy_from_slice(src);
                for poly in v.chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
            }
            PackedTable::new(eval_num_vars, width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(b"HasteBoots Virtual-NTT Role-0 v2", &());
    bind_virtual_ntt_inner::<F, EF, H, P, D>(
        &mut trans,
        pp,
        &expected,
        &normalized,
        &coefficients,
        &decomposition_inputs,
        &accumulators,
        &final_acc,
    )?;
    let co = oracles::<F, H, P>(pp.coefficients, &coefficients, &co_states);
    let ac: Vec<_> = accumulators
        .iter()
        .zip(&ac_states)
        .zip(pp.accumulators)
        .map(
            |((commitment, state), parameters)| CanonicalProverOracle::<F, H, P> {
                parameters,
                commitment,
                state,
            },
        )
        .collect();
    let input = oracles::<F, H, P>(pp.inputs, &decomposition_inputs, &in_states);
    let key = setup.br_oracles(pp.key).map_err(convert)?;
    stats.preparation += timer.elapsed();

    let timer = Instant::now();
    let bound_factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [co[i].verifier(), key[i].verifier()])
        .chain(std::iter::once(co[2 * d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..2 * d)
        .flat_map(|i| [&ev_tables[i], key[i].table()])
        .chain(std::iter::once(&ev_tables[2 * d]))
        .collect();
    let (hadamard, hadamard_claims) = D::hadamard_deferred(
        &mut trans,
        &shape(pp.evaluations.num_vars(), width, 2 * d),
        &bound_factors,
        &eval_factors,
        pp.helper,
        rng,
    )?;
    drop(eval_factors);
    drop(ev_tables);
    stats.hadamard += timer.elapsed();

    let timer = Instant::now();
    let config = cfg.decomposition::<F>()?;
    let d0_refs: Vec<_> = co[..d].iter().collect();
    let d1_refs: Vec<_> = co[d..2 * d].iter().collect();
    let (decomposition, borrow_states, decomp_claims) = D::decompose_pair_deferred(
        &mut trans,
        &config,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_refs, &d1_refs],
        role0_layout_pair.as_ref().map(|(_, half_dup)| half_dup),
        &mut stats.canonical_lookup,
        rng,
    )?;
    stats.decomposition += timer.elapsed();

    let timer = Instant::now();
    let sources = [
        &ac[0],
        &ac[1],
        &ac[2],
        &ac[3],
        &co[2 * d],
        &input[0],
        &input[1],
    ];
    let (accumulator, acc_claims) = acc::prove_deferred_canonical::<F, H, P>(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &final_acc,
        &sources,
    )
    .map_err(convert)?;
    stats.accumulator += timer.elapsed();

    let timer = Instant::now();
    let (monomial, mono_claims) = D::monomial_deferred(
        &mut trans,
        &plan,
        pp.monomial,
        &[&ac[0], &ac[1]],
        pp.helper,
        rng,
    )?;
    stats.monomial += timer.elapsed();

    let timer = Instant::now();
    let borrow_roots = D::borrow_commitments(&decomposition);
    let borrow_len = borrow_roots.len();
    let stage_claims = build_role0_stage_claims(
        d,
        cfg.n,
        borrow_len,
        hadamard_claims,
        decomp_claims,
        acc_claims,
        mono_claims,
    )?;
    let total_tables = 4 * d + 7 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_tables);
    for (c, st) in coefficients.iter().zip(&co_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for (c, st) in accumulators.iter().zip(&ac_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for (c, st) in decomposition_inputs.iter().zip(&in_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &key {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    for (c, st) in borrow_roots.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    let role0_opening = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let all_layouts = build_role0_layouts(d, borrow_len, full_padded, half_dup);
        pp.coefficients
            .open_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_states,
                &stage_claims,
                &all_layouts,
            )
            .map_err(convert)?
    } else {
        pp.coefficients
            .open_deferred_multi_root(&mut trans, &all_roots, &all_states, &stage_claims)
            .map_err(convert)?
    };
    stats.role0_opening += timer.elapsed();

    // Release all blind-rotation witness owners before allocating key-switch codewords.
    drop(all_states);
    drop(all_roots);
    drop(bound_factors);
    drop((co, input, ac, key));
    drop((co_states, in_states, ac_states, borrow_states));

    let timer = Instant::now();
    let key_switch = D::deferred_key_switch(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &final_acc,
        s.output_a,
        s.output_b,
        &ks_tables,
        rng,
    )?;
    stats.key_switch += timer.elapsed();

    Ok(DeferredGkrPayload {
        protocol_version: D::VERSION,
        coefficients,
        decomposition_inputs,
        accumulators,
        final_accumulator: final_acc,
        hadamard,
        decomposition,
        accumulator,
        monomial,
        role0_opening,
        key_switch,
    })
}

fn verify_deferred_gkr_inner<F, EF, H, P, D>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &Statement<'_, F>,
    proof: &DeferredGkrPayload<
        F,
        H::Output,
        D::DeferredDecomposition,
        D::DeferredKeySwitch,
        P::MultiRootProof,
        D::DeferredHadamard,
        D::DeferredMonomial,
    >,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    D: stages::DeferredGkrStages<F, EF, H, P>,
{
    if proof.protocol_version != D::VERSION {
        return Err(error("unsupported canonical complete PBS protocol version"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    pp.coefficients
        .validate_values(&proof.final_accumulator)
        .map_err(convert)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s)?;
    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(b"HasteBoots Virtual-NTT Role-0 v2", &());
    bind_virtual_ntt_inner::<F, EF, H, P, D>(
        &mut trans,
        pp,
        setup,
        &normalized,
        &proof.coefficients,
        &proof.decomposition_inputs,
        &proof.accumulators,
        &proof.final_accumulator,
    )?;
    let co = public(pp.coefficients, &proof.coefficients);
    let input = public(pp.inputs, &proof.decomposition_inputs);
    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;
    let factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [&co[i], &key[i]])
        .chain(std::iter::once(&co[2 * d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let hadamard_claims = D::verify_hadamard_deferred(
        &mut trans,
        &shape(pp.evaluations.num_vars(), width, 2 * d),
        &factors,
        pp.helper,
        &proof.hadamard,
    )?;
    let d0_pub: Vec<_> = co[..d]
        .iter()
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let d1_pub: Vec<_> = co[d..2 * d]
        .iter()
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let decomp_claims = D::verify_decomposition_pair_deferred(
        &mut trans,
        &cfg.decomposition::<F>()?,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_pub, &d1_pub],
        &proof.decomposition,
    )?;
    let ac: Vec<_> = proof
        .accumulators
        .iter()
        .zip(pp.accumulators)
        .map(|(commitment, parameters)| CanonicalVerifierOracle {
            parameters,
            commitment,
        })
        .collect();
    let sources = [
        &ac[0],
        &ac[1],
        &ac[2],
        &ac[3],
        &co[2 * d],
        &input[0],
        &input[1],
    ]
    .into_iter()
    .map(|s| CanonicalVerifierOracle {
        parameters: s.parameters,
        commitment: s.commitment,
    })
    .collect::<Vec<_>>();
    let acc_claims = acc::verify_deferred_canonical::<F, H, P>(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &proof.final_accumulator,
        &sources,
        &proof.accumulator,
    )
    .map_err(convert)?;
    let mono_claims = D::verify_monomial_deferred(
        &mut trans,
        &plan,
        pp.monomial,
        &ac[..2]
            .iter()
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect::<Vec<_>>(),
        pp.helper,
        &proof.monomial,
    )?;

    let borrow_roots = D::borrow_commitments(&proof.decomposition);
    let borrow_len = borrow_roots.len();
    let stage_claims = build_role0_stage_claims(
        d,
        cfg.n,
        borrow_len,
        hadamard_claims,
        decomp_claims,
        acc_claims,
        mono_claims,
    )?;
    let total_tables = 4 * d + 7 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_tables);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(proof.accumulators.iter());
    all_roots.extend(proof.decomposition_inputs.iter());
    all_roots.extend(key.iter().map(|k| k.commitment));
    all_roots.extend(borrow_roots.iter());
    if let Some(num_rows) = pp.coefficients.lift_logical_rows() {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        let all_layouts = build_role0_layouts(d, borrow_len, &full_padded, &half_dup);
        pp.coefficients
            .verify_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &stage_claims,
                &all_layouts,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    } else {
        pp.coefficients
            .verify_deferred_multi_root(&mut trans, &all_roots, &stage_claims, &proof.role0_opening)
            .map_err(convert)?;
    }

    D::verify_deferred_key_switch(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &proof.final_accumulator,
        s.output_a,
        s.output_b,
        &proof.key_switch,
    )
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn build_role0_hvzk_stage_claims<F: NTTField>(
    d: usize,
    poly_size: usize,
    borrow_len: usize,
    hadamard_real: Option<Vec<Vec<Vec<F>>>>,
    hadamard_masked: relation::VerifierBlindedDeferredClaims<F>,
    decomp_real: Option<(Vec<Vec<Vec<F>>>, Vec<Vec<Vec<F>>>)>,
    decomp_masked: decomp::canonical::gkr::VerifierBlindedDecompClaims<F>,
    acc_real: Option<Vec<Vec<Vec<F>>>>,
    acc_masked: relation::VerifierBlindedDeferredClaims<F>,
    mono_real: Option<Vec<Vec<Vec<F>>>>,
    mono_masked: relation::VerifierBlindedDeferredClaims<F>,
) -> Result<
    (
        Option<Vec<DeferredStageClaim<F>>>,
        Vec<DeferredStageClaim<F>>,
        Vec<Vec<Vec<usize>>>,
    ),
    Error,
> {
    let ac_off = 2 * d + 1;
    let in_off = 2 * d + 5;
    let key_off = 2 * d + 7;
    let borrow_off = 4 * d + 7;

    let (had_q, had_mv, had_off) = hadamard_masked;
    if had_mv.len() != 4 * d + 1 {
        return Err(error("deferred Role-0 hadamard factor count mismatch"));
    }
    let had_ev_idx: Vec<usize> = (0..2 * d + 1).collect();
    let had_key_idx: Vec<usize> = (key_off..key_off + 2 * d).collect();
    let mut had_ev_mv = Vec::with_capacity(2 * d + 1);
    let mut had_key_mv = Vec::with_capacity(2 * d);
    let mut had_ev_off = Vec::with_capacity(2 * d + 1);
    let mut had_key_off = Vec::with_capacity(2 * d);
    for i in 0..2 * d {
        had_ev_mv.push(had_mv[2 * i].clone());
        had_key_mv.push(had_mv[2 * i + 1].clone());
        had_ev_off.push(had_off[2 * i].clone());
        had_key_off.push(had_off[2 * i + 1].clone());
    }
    had_ev_mv.push(had_mv[4 * d].clone());
    had_ev_off.push(had_off[4 * d].clone());

    let ((lin_q, lin_mv, lin_off), (gkr_reps, gkr_q, gkr_mv, gkr_off)) = decomp_masked;
    let mut lin_idx = Vec::with_capacity(2 * d + 2);
    lin_idx.push(in_off);
    lin_idx.push(in_off + 1);
    lin_idx.extend(0..2 * d);
    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < 2 * d {
                Ok(reg_idx)
            } else if reg_idx - 2 * d < borrow_len {
                Ok(borrow_off + (reg_idx - 2 * d))
            } else {
                Err(error("deferred GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let (acc_q, acc_mv, acc_off) = acc_masked;
    let acc_idx = vec![
        ac_off,
        ac_off + 1,
        ac_off + 2,
        ac_off + 3,
        2 * d,
        in_off,
        in_off + 1,
    ];
    let (mono_q, mono_mv, mono_off) = mono_masked;
    let mono_idx = vec![ac_off, ac_off + 1];

    let masked_stages = vec![
        DeferredStageClaim {
            table_indices: had_ev_idx.clone(),
            queries: had_q.clone(),
            values_per_table: had_ev_mv,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: had_key_idx.clone(),
            queries: had_q.clone(),
            values_per_table: had_key_mv,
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
            table_indices: acc_idx.clone(),
            queries: acc_q.clone(),
            values_per_table: acc_mv,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: mono_idx.clone(),
            queries: mono_q.clone(),
            values_per_table: mono_mv,
            ntt_poly_size: Some(poly_size),
        },
    ];
    let otp_offsets = vec![
        had_ev_off,
        had_key_off,
        lin_off,
        gkr_off,
        acc_off,
        mono_off,
    ];

    let real_stages = if let (
        Some(had_rv),
        Some((lin_rv, gkr_rv)),
        Some(acc_rv),
        Some(mono_rv),
    ) = (hadamard_real, decomp_real, acc_real, mono_real)
    {
        let mut had_ev_rv = Vec::with_capacity(2 * d + 1);
        let mut had_key_rv = Vec::with_capacity(2 * d);
        for i in 0..2 * d {
            had_ev_rv.push(had_rv[2 * i].clone());
            had_key_rv.push(had_rv[2 * i + 1].clone());
        }
        had_ev_rv.push(had_rv[4 * d].clone());
        Some(vec![
            DeferredStageClaim {
                table_indices: had_ev_idx,
                queries: had_q.clone(),
                values_per_table: had_ev_rv,
                ntt_poly_size: Some(poly_size),
            },
            DeferredStageClaim {
                table_indices: had_key_idx,
                queries: had_q,
                values_per_table: had_key_rv,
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
                table_indices: acc_idx,
                queries: acc_q,
                values_per_table: acc_rv,
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: mono_idx,
                queries: mono_q,
                values_per_table: mono_rv,
                ntt_poly_size: Some(poly_size),
            },
        ])
    } else {
        None
    };

    Ok((real_stages, masked_stages, otp_offsets))
}

fn compute_pbs_aux_pad_vars<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    cfg: &Config,
    ks_cfg: &crate::packed_key_switch::Config,
    initial_queries: usize,
) -> Result<usize, Error>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let w = pp.coefficients.width();
    let ext_d = EF::D;
    let d_br = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let d_ks = ks_cfg.digits::<F>().map_err(convert)?;
    let n_br = pp.helper.num_vars();
    let n_ks = pp.final_stage.helper.num_vars();
    let count_br = 2 * d_br + 2;
    let count_ks = d_ks + 1;
    let zero_masks = 4 * (w * (2 * w + 4) + (n_br + n_ks) * (3 * w + 2));
    let layer_masks =
        (n_br * (3 * n_br + 2) / 2 + n_ks * (3 * n_ks + 2) / 2) * ext_d;
    let br_mult_bound = (1usize << cfg.br_bits) * 2 + 1025;
    let ks_mult_bound = (1usize << cfg.ks_bits) * 2 + 16;
    let mult_r = br_mult_bound + ks_mult_bound + 2 * ext_d;
    let num_gates_bound = (5 + 3 * n_br.saturating_sub(1)) * count_br
        + (5 + 3 * n_ks.saturating_sub(1)) * count_ks
        + 16;
    let gate_and_top_child = (num_gates_bound
        + (7 + 4 * n_br.saturating_sub(1)) * count_br
        + (7 + 4 * n_ks.saturating_sub(1)) * count_ks
        + (1 + 3 * 12)
        + 32)
        * ext_d;
    let role0_phys_rows = pp
        .coefficients
        .lift_logical_rows()
        .map_or(4 * d_br + 9, |nr| {
            let (l_all, l_half) = pcs::whir::LiftRowLayout::pbs_padded_pair(cfg.lwe, nr);
            (2 * d_br + 5) * l_all.phys_rows + (2 * d_br + 4) * l_half.phys_rows
        });
    let eval_and_pcs = (8 * d_br + 8 * d_ks + 128) * w
        + (3 * role0_phys_rows * w)
        + (6 * (2 * d_ks + 5) + 32) * ext_d;
    let total_bound = zero_masks + layer_masks + mult_r + gate_and_top_child + eval_and_pcs;
    let max_active = total_bound.max(num_gates_bound.next_power_of_two() * ext_d);
    Ok(crate::zk_aux::compute_aux_pad_vars(
        max_active,
        initial_queries,
        ext_d,
    ))
}

fn prove_deferred_gkr_zk_hidden_inner<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    DeferredGkrZkPayload<
        F,
        H::Output,
        crate::packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, H::Output>,
        final_stage::gkr::DeferredHiddenHvzkProof<F, EF, H::Output, P::MultiRootProof>,
        P::MultiRootProof,
        relation::HvzkDeferredRelationProof<F>,
        mono::canonical::VirtualHvzkDeferredProof<F>,
        crate::zk_aux::AuxBatchProof<F, EF, H::Output>,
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
    let expected = setup.verifier();
    let prepared = prepare_witness(&expected.config, pp.coefficients.width(), trace)?;
    prove_deferred_gkr_zk_hidden_prepared::<F, EF, H, P, R>(
        pp, setup, s, prepared, rng, stats, transcript,
    )
}

fn prove_deferred_gkr_zk_hidden_prepared<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    prepared: PreparedWitness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    DeferredGkrZkPayload<
        F,
        H::Output,
        crate::packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, H::Output>,
        final_stage::gkr::DeferredHiddenHvzkProof<F, EF, H::Output, P::MultiRootProof>,
        P::MultiRootProof,
        relation::HvzkDeferredRelationProof<F>,
        mono::canonical::VirtualHvzkDeferredProof<F>,
        crate::zk_aux::AuxBatchProof<F, EF, H::Output>,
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
    use stages::{ClassicalGkrZk as D, Mode};
    let timer = Instant::now();
    let expected = setup.verifier();
    validate::<F, EF, H, P>(pp, &expected)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    for oracle in setup
        .br_oracles(pp.key)
        .map_err(convert)?
        .into_iter()
        .chain(setup.ks_oracles(pp.final_stage.key).map_err(convert)?)
    {
        if oracle
            .parameters
            .remaining_openings(oracle.state)
            .map_err(convert)?
            .is_some_and(|n| n < 1)
        {
            return Err(error("exhausted retained native key allowance"));
        }
    }
    let cfg = &expected.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s)?;
    let PreparedWitness {
        co_tables,
        ac_tables,
        in_tables,
        final_acc,
        ks_tables,
    } = prepared;
    if co_tables.len() != 2 * d + 1 || ac_tables.len() != 4 || in_tables.len() != 2 {
        return Err(error("native witness table count"));
    }
    let final_acc = pp.coefficients.normalize_values(final_acc);

    // Commit upfront uniform `aux_mask` polynomial (`m_pad = 15..16`) BEFORE Stage 1.
    let (aux_blowup, aux_queries, aux_pow) = pp.helper.zk_mask_params();
    let aux_m_pad = compute_pbs_aux_pad_vars::<F, EF, H, P>(
        pp,
        cfg,
        setup.switching_key().expected().config(),
        aux_queries,
    )?;
    let mut aux = crate::zk_aux::AuxZkProver::<F, EF, H>::new(
        aux_m_pad,
        aux_blowup,
        aux_queries,
        aux_pow,
        rng,
    )
    .map_err(convert)?;

    // Commit `final_accumulator` as a hiding Role-2 ZK-WHIR oracle BEFORE blind rotation
    // so NO plaintext `final_accumulator` coordinates are ever serialized on the wire.
    let (final_acc_root, final_acc_state) = final_stage::commit_hidden_final_acc::<F, H, P, R>(
        pp.final_stage.input,
        setup.switching_key().expected().config(),
        &final_acc,
        rng,
    )
    .map_err(convert)?;

    let role0_layout_pair = pp
        .coefficients
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    let mut first_group = Vec::with_capacity(2 * d + 7);
    first_group.extend(co_tables);
    first_group.extend(ac_tables);
    first_group.extend(in_tables);
    let (mut c_all, mut s_all) = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let mut first_layouts = Vec::with_capacity(2 * d + 7);
        first_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        first_layouts.push(full_padded.clone());
        first_layouts.extend((0..4).map(|_| full_padded.clone()));
        first_layouts.extend((0..2).map(|_| half_dup.clone()));
        pp.coefficients
            .commit_group_with_layouts_owned(first_group, &first_layouts, rng)
            .map_err(convert)?
    } else {
        pp.coefficients
            .commit_group(&first_group, rng)
            .map_err(convert)?
    };
    let decomposition_inputs = c_all.split_off(2 * d + 5);
    let in_states = s_all.split_off(2 * d + 5);
    let accumulators = c_all.split_off(2 * d + 1);
    let ac_states = s_all.split_off(2 * d + 1);
    let coefficients = c_all;
    let co_states = s_all;

    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = co_states.iter().map(|state| P::table(state).values()).collect();
    let eval_num_vars = pp.evaluations.num_vars();
    let poly_len = cfg.n;
    let active_len = cfg.n * cfg.lwe;
    let ev_tables = co_slices
        .par_iter()
        .enumerate()
        .map(|(idx, &src)| {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let half = src.len() / 2;
            let mut v = vec![F::zero(); src.len()];
            if idx < 2 * d && active_len <= half {
                v[..active_len].copy_from_slice(&src[..active_len]);
                for poly in v[..active_len].chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
                v.copy_within(0..active_len, half);
            } else if active_len <= half {
                v[..active_len].copy_from_slice(&src[..active_len]);
                v[half..half + active_len].copy_from_slice(&src[half..half + active_len]);
                for poly in v[..active_len].chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
                for poly in v[half..half + active_len].chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
            } else {
                v.copy_from_slice(src);
                for poly in v.chunks_exact_mut(poly_len) {
                    native.transform_slice(poly);
                }
            }
            PackedTable::new(eval_num_vars, width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(b"HasteBoots Virtual-NTT Role-0 hidden-final v3", &());
    trans.append_message(
        b"HasteBoots Protocol-14 HVZK aux_mask root v1",
        &(aux_m_pad as u64, aux.aux_mask_root()),
    );
    bind_virtual_ntt_hidden_inner::<F, EF, H, P, D>(
        &mut trans,
        pp,
        &expected,
        &normalized,
        &coefficients,
        &decomposition_inputs,
        &accumulators,
        &final_acc_root,
    )?;
    let co = oracles::<F, H, P>(pp.coefficients, &coefficients, &co_states);
    let ac: Vec<_> = accumulators
        .iter()
        .zip(&ac_states)
        .zip(pp.accumulators)
        .map(
            |((commitment, state), parameters)| CanonicalProverOracle::<F, H, P> {
                parameters,
                commitment,
                state,
            },
        )
        .collect();
    let input = oracles::<F, H, P>(pp.inputs, &decomposition_inputs, &in_states);
    let key = setup.br_oracles(pp.key).map_err(convert)?;
    stats.preparation += timer.elapsed();

    let timer = Instant::now();
    let bound_factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [co[i].verifier(), key[i].verifier()])
        .chain(std::iter::once(co[2 * d].verifier()))
        .collect();
    let eval_factors: Vec<&PackedTable<F>> = (0..2 * d)
        .flat_map(|i| [&ev_tables[i], key[i].table()])
        .chain(std::iter::once(&ev_tables[2 * d]))
        .collect();
    let (hadamard, (had_q, had_rv, had_mv, had_off)) =
        relation::prove_deferred_hvzk_virtual_canonical::<F, EF, H, P>(
            &mut trans,
            &shape(pp.evaluations.num_vars(), width, 2 * d),
            &bound_factors,
            &eval_factors,
            &mut aux,
            &mut relation::ProverStatistics::default(),
        )
        .map_err(convert)?;
    drop(eval_factors);
    drop(ev_tables);
    stats.hadamard += timer.elapsed();

    let timer = Instant::now();
    let config = cfg.decomposition::<F>()?;
    let d0_refs: Vec<_> = co[..d].iter().collect();
    let d1_refs: Vec<_> = co[d..2 * d].iter().collect();
    let (
        decomposition,
        borrow_states,
        ((lin_q, lin_rv, lin_mv, lin_off), (gkr_reps, gkr_q, gkr_rv, gkr_mv, gkr_off)),
    ) = decomp::canonical::gkr::prove_pair_deferred_hvzk_with_statistics::<F, EF, H, P, R>(
        &mut trans,
        &config,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_refs, &d1_refs],
        role0_layout_pair.as_ref().map(|(_, half_dup)| half_dup),
        &mut aux,
        &mut stats.canonical_lookup,
        rng,
    )
    .map_err(convert)?;
    stats.decomposition += timer.elapsed();

    let timer = Instant::now();
    let sources = [
        &ac[0],
        &ac[1],
        &ac[2],
        &ac[3],
        &co[2 * d],
        &input[0],
        &input[1],
    ];
    let (
        accumulator,
        (acc_q, acc_rv, acc_mv, acc_off),
        acc_base_coeff_query,
        real_final_acc_evals,
        final_acc_otp_offsets,
    ) = acc::prove_deferred_hidden_final_hvzk::<F, EF, H, P>(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &final_acc,
        &final_acc_root,
        &sources,
        &mut aux,
    )
    .map_err(convert)?;
    stats.accumulator += timer.elapsed();

    let timer = Instant::now();
    let (monomial, (mono_q, mono_rv, mono_mv, mono_off)) =
        mono::canonical::prove_virtual_deferred_hvzk::<F, EF, H, P>(
            &mut trans,
            &plan,
            pp.monomial,
            &[&ac[0], &ac[1]],
            &mut aux,
        )
        .map_err(convert)?;
    stats.monomial += timer.elapsed();

    let timer = Instant::now();
    let borrow_roots = &decomposition.borrow_commitments;
    let borrow_len = borrow_roots.len();
    let (real_stages_opt, masked_stages, stage_otp_offsets) = build_role0_hvzk_stage_claims(
        d,
        cfg.n,
        borrow_len,
        Some(had_rv),
        (had_q, had_mv, had_off),
        Some((lin_rv, gkr_rv)),
        ((lin_q, lin_mv, lin_off), (gkr_reps, gkr_q, gkr_mv, gkr_off)),
        Some(acc_rv),
        (acc_q, acc_mv, acc_off),
        Some(mono_rv),
        (mono_q, mono_mv, mono_off),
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

    let total_tables = 4 * d + 7 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_tables);
    for (c, st) in coefficients.iter().zip(&co_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for (c, st) in accumulators.iter().zip(&ac_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for (c, st) in decomposition_inputs.iter().zip(&in_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &key {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    for (c, st) in borrow_roots.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    let all_layouts_opt = role0_layout_pair
        .as_ref()
        .map(|(full_padded, half_dup)| build_role0_layouts(d, borrow_len, full_padded, half_dup));
    let (role0_opening, role0_checks) = pp
        .coefficients
        .open_deferred_multi_root_blinded(
            &mut trans,
            &all_roots,
            &all_states,
            &real_stages,
            &masked_stages,
            &stage_otp_offsets,
            &stage_otps,
            all_layouts_opt.as_deref(),
            &mut |len| aux.alloc_base(len).map_err(|e| e.to_string()),
        )
        .map_err(convert)?;
    for chk in role0_checks {
        aux.add_blinded_linear_check(chk).map_err(convert)?;
    }
    stats.role0_opening += timer.elapsed();

    drop(all_states);
    drop(all_roots);
    drop(bound_factors);
    drop((co, input, ac, key));
    drop((co_states, in_states, ac_states, borrow_states));

    let timer = Instant::now();
    let key_switch = final_stage::gkr::prove_deferred_hvzk_hidden::<F, EF, H, P, R>(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &final_acc,
        &final_acc_root,
        &final_acc_state,
        &acc_base_coeff_query,
        &real_final_acc_evals,
        &accumulator.final_acc_evals,
        final_acc_otp_offsets,
        s.output_a,
        s.output_b,
        &ks_tables,
        &mut aux,
        rng,
    )
    .map_err(convert)?;
    let aux_batch = aux.finish(&mut trans, rng).map_err(convert)?;
    stats.key_switch += timer.elapsed();

    Ok(DeferredGkrZkPayload {
        protocol_version: D::VERSION,
        coefficients,
        decomposition_inputs,
        accumulators,
        final_accumulator: final_acc_root,
        hadamard,
        decomposition,
        accumulator,
        monomial,
        role0_opening,
        key_switch,
        aux_batch,
    })
}

fn verify_deferred_gkr_zk_hidden_inner<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &Statement<'_, F>,
    proof: &DeferredGkrZkPayload<
        F,
        H::Output,
        crate::packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, H::Output>,
        final_stage::gkr::DeferredHiddenHvzkProof<F, EF, H::Output, P::MultiRootProof>,
        P::MultiRootProof,
        relation::HvzkDeferredRelationProof<F>,
        mono::canonical::VirtualHvzkDeferredProof<F>,
        crate::zk_aux::AuxBatchProof<F, EF, H::Output>,
    >,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use stages::{ClassicalGkrZk as D, Mode};
    if proof.protocol_version != D::VERSION {
        return Err(error("unsupported canonical complete PBS protocol version"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s)?;

    let (aux_blowup, aux_queries, aux_pow) = pp.helper.zk_mask_params();
    let aux_m_pad =
        compute_pbs_aux_pad_vars::<F, EF, H, P>(pp, cfg, setup.ks.config(), aux_queries)?;
    let mut aux = crate::zk_aux::AuxZkVerifier::<F, EF, H>::new(
        aux_m_pad,
        aux_blowup,
        aux_queries,
        aux_pow,
        proof.aux_batch.aux_mask_root,
    )
    .map_err(convert)?;

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(b"HasteBoots Virtual-NTT Role-0 hidden-final v3", &());
    trans.append_message(
        b"HasteBoots Protocol-14 HVZK aux_mask root v1",
        &(aux_m_pad as u64, proof.aux_batch.aux_mask_root),
    );
    bind_virtual_ntt_hidden_inner::<F, EF, H, P, D>(
        &mut trans,
        pp,
        setup,
        &normalized,
        &proof.coefficients,
        &proof.decomposition_inputs,
        &proof.accumulators,
        &proof.final_accumulator,
    )?;
    let co = public(pp.coefficients, &proof.coefficients);
    let input = public(pp.inputs, &proof.decomposition_inputs);
    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;
    let factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [&co[i], &key[i]])
        .chain(std::iter::once(&co[2 * d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let hadamard_masked = relation::verify_deferred_hvzk_canonical::<F, EF, H, P>(
        &mut trans,
        &shape(pp.evaluations.num_vars(), width, 2 * d),
        &factors,
        &mut aux,
        &proof.hadamard,
    )
    .map_err(convert)?;
    let d0_pub: Vec<_> = co[..d]
        .iter()
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let d1_pub: Vec<_> = co[d..2 * d]
        .iter()
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let decomp_masked = decomp::canonical::gkr::verify_pair_deferred_hvzk::<F, EF, H, P>(
        &mut trans,
        &cfg.decomposition::<F>()?,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_pub, &d1_pub],
        &mut aux,
        &proof.decomposition,
    )
    .map_err(convert)?;
    let ac: Vec<_> = proof
        .accumulators
        .iter()
        .zip(pp.accumulators)
        .map(|(commitment, parameters)| CanonicalVerifierOracle {
            parameters,
            commitment,
        })
        .collect();
    let sources = [
        &ac[0],
        &ac[1],
        &ac[2],
        &ac[3],
        &co[2 * d],
        &input[0],
        &input[1],
    ]
    .into_iter()
    .map(|s| CanonicalVerifierOracle {
        parameters: s.parameters,
        commitment: s.commitment,
    })
    .collect::<Vec<_>>();
    let (acc_masked, acc_base_coeff_query, final_acc_otp_offsets) =
        acc::verify_deferred_hidden_final_hvzk::<F, EF, H, P>(
            &mut trans,
            &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
            &initial,
            &proof.final_accumulator,
            &sources,
            &mut aux,
            &proof.accumulator,
        )
        .map_err(convert)?;
    let mono_masked = mono::canonical::verify_virtual_deferred_hvzk::<F, EF, H, P>(
        &mut trans,
        &plan,
        pp.monomial,
        &ac[..2]
            .iter()
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect::<Vec<_>>(),
        &mut aux,
        &proof.monomial,
    )
    .map_err(convert)?;

    let borrow_roots = &proof.decomposition.borrow_commitments;
    let borrow_len = borrow_roots.len();
    let (_, masked_stages, stage_otp_offsets) = build_role0_hvzk_stage_claims(
        d,
        cfg.n,
        borrow_len,
        None,
        hadamard_masked,
        None,
        decomp_masked,
        None,
        acc_masked,
        None,
        mono_masked,
    )?;
    let total_tables = 4 * d + 7 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_tables);
    all_roots.extend(proof.coefficients.iter());
    all_roots.extend(proof.accumulators.iter());
    all_roots.extend(proof.decomposition_inputs.iter());
    all_roots.extend(key.iter().map(|k| k.commitment));
    all_roots.extend(borrow_roots.iter());
    let all_layouts_opt = pp.coefficients.lift_logical_rows().map(|num_rows| {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        build_role0_layouts(d, borrow_len, &full_padded, &half_dup)
    });
    let role0_checks = pp
        .coefficients
        .verify_deferred_multi_root_blinded(
            &mut trans,
            &all_roots,
            &masked_stages,
            &stage_otp_offsets,
            all_layouts_opt.as_deref(),
            &proof.role0_opening,
            &mut |len| aux.alloc_base(len).map_err(|e| e.to_string()),
        )
        .map_err(convert)?;
    for chk in role0_checks {
        aux.add_blinded_linear_check(chk).map_err(convert)?;
    }

    final_stage::gkr::verify_deferred_hvzk_hidden::<F, EF, H, P>(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &proof.final_accumulator,
        &acc_base_coeff_query,
        &proof.accumulator.final_acc_evals,
        final_acc_otp_offsets,
        s.output_a,
        s.output_b,
        &mut aux,
        &proof.key_switch,
    )
    .map_err(convert)?;

    aux.verify(&mut trans, &proof.aux_batch).map_err(convert)
}

#[cfg(test)]
mod audit;

/// Complete version-11 PBS with shared canonical comparisons.
pub mod shared;
/// Profile-bound SHA-512 / framed-SHAKE256 complete PBS version 12.
pub mod classical;
