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
    let (br_res, ks_res) = rayon::join(
        || witness(cfg, width, trace),
        || ks::from_native(width, &trace.key_switching_trace).map_err(convert),
    );
    let (co_tables, ac_tables, in_tables, final_acc) = br_res?;
    let ks_tables = ks_res?;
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

    // Precompute paired decomposition borrow tables right away so `[co, ac, in, borrows]`
    // (all 25 Role-0 witness tables!) share ONE single Joint Witness Merkle Tree — eliminating
    // a separate borrow Merkle tree build AND an entire 122-query Merkle multiproof (~95 KiB)!
    let decomp_cfg = cfg.decomposition::<F>()?;
    let pre_borrow_tables = D::precompute_pair_borrows(
        &decomp_cfg,
        pp.borrows.num_vars(),
        width,
        [&in_tables[0], &in_tables[1]],
        [&co_tables[..d], &co_tables[d..2 * d]],
    )?;
    let pre_borrow_cnt = pre_borrow_tables.as_ref().map_or(0, Vec::len);

    let mut first_group = Vec::with_capacity(2 * d + 7 + pre_borrow_cnt);
    first_group.extend(co_tables);
    first_group.extend(ac_tables);
    first_group.extend(in_tables);
    if let Some(bt) = pre_borrow_tables {
        first_group.extend(bt);
    }
    let (mut c_all, mut s_all) = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let mut first_layouts = Vec::with_capacity(2 * d + 7 + pre_borrow_cnt);
        first_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        first_layouts.push(full_padded.clone());
        first_layouts.extend((0..4).map(|_| full_padded.clone()));
        first_layouts.extend((0..2).map(|_| half_dup.clone()));
        first_layouts.extend((0..pre_borrow_cnt).map(|_| half_dup.clone()));
        pp.coefficients
            .commit_group_with_layouts_owned(first_group, &first_layouts, rng)
            .map_err(convert)?
    } else {
        pp.coefficients
            .commit_group(&first_group, rng)
            .map_err(convert)?
    };
    let precommitted_borrows = if pre_borrow_cnt > 0 {
        let bc = c_all.split_off(2 * d + 7);
        let bs = s_all.split_off(2 * d + 7);
        Some((bc, bs))
    } else {
        None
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
    let ntt_batch = poly_len * 32;
    let ev_tables = co_slices
        .par_iter()
        .enumerate()
        .map(|(idx, &src)| {
            let half = src.len() / 2;
            let mut v = vec![F::zero(); src.len()];
            if idx < 2 * d && active_len <= half {
                // `co[0..2d]` is `[pad(x), pad(x)]`: NTT only `0..active_len`, then mirror.
                v[..active_len].copy_from_slice(&src[..active_len]);
                v[..active_len]
                    .par_chunks_mut(ntt_batch)
                    .try_for_each(|batch| {
                        let native = F::get_ntt_table(log_n).map_err(convert)?;
                        for poly in batch.chunks_exact_mut(poly_len) {
                            native.transform_slice(poly);
                        }
                        Ok::<(), Error>(())
                    })?;
                v.copy_within(0..active_len, half);
            } else if active_len <= half {
                // `co[2d]` is `[pad(a), pad(b)]`: NTT both halves in parallel across work-stealing chunks
                // so `co[2d]` never straggles on 1 thread!
                let (lo_half, hi_half) = v.split_at_mut(half);
                let (r0, r1) = rayon::join(
                    || {
                        lo_half[..active_len].copy_from_slice(&src[..active_len]);
                        lo_half[..active_len]
                            .par_chunks_mut(ntt_batch)
                            .try_for_each(|batch| {
                                let native = F::get_ntt_table(log_n).map_err(convert)?;
                                for poly in batch.chunks_exact_mut(poly_len) {
                                    native.transform_slice(poly);
                                }
                                Ok::<(), Error>(())
                            })
                    },
                    || {
                        hi_half[..active_len].copy_from_slice(&src[half..half + active_len]);
                        hi_half[..active_len]
                            .par_chunks_mut(ntt_batch)
                            .try_for_each(|batch| {
                                let native = F::get_ntt_table(log_n).map_err(convert)?;
                                for poly in batch.chunks_exact_mut(poly_len) {
                                    native.transform_slice(poly);
                                }
                                Ok::<(), Error>(())
                            })
                    },
                );
                r0?;
                r1?;
            } else {
                v.copy_from_slice(src);
                v.par_chunks_mut(ntt_batch).try_for_each(|batch| {
                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                    for poly in batch.chunks_exact_mut(poly_len) {
                        native.transform_slice(poly);
                    }
                    Ok::<(), Error>(())
                })?;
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
    let d0_refs: Vec<_> = co[..d].iter().collect();
    let d1_refs: Vec<_> = co[d..2 * d].iter().collect();
    let (decomposition, borrow_states, decomp_claims) = D::decompose_pair_deferred_precommitted(
        &mut trans,
        &decomp_cfg,
        [&input[0], &input[1]],
        pp.borrows,
        pp.helper,
        [&d0_refs, &d1_refs],
        role0_layout_pair.as_ref().map(|(_, half_dup)| half_dup),
        precommitted_borrows,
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

    // Release all blind-rotation witness owners in parallel before allocating key-switch codewords
    // (eliminates ~0.11s single-threaded `munmap` stall on ~2.5 GiB of cached LiftWHIR states).
    drop(all_states);
    drop(all_roots);
    drop(bound_factors);
    drop((co, input, ac, key));
    P::drop_states(
        co_states
            .into_iter()
            .chain(in_states)
            .chain(ac_states)
            .chain(borrow_states)
            .collect(),
    );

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

/// Dedicated wire/transcript version for `K`-gate Shared-Key Batched Multi-PBS (`Protocol-15`).
pub const PROTOCOL_VERSION_GKR_BATCH: u32 = 15;

/// Shared-key `K`-gate complete TFHE PBS payload (`Protocol-15`):
/// - All `K` gates' Role-0 witnesses (`25 * K` tables) share ONE Joint Role-0 Witness Merkle Tree
/// - All `K` gates' Role-2 witnesses (`27 * K` tables) share ONE Joint Role-2 Witness Merkle Tree
/// - Preprocessed `br_key` and `ks_key` are opened ONCE across all `K` gates in ONE `role0_opening`
///   and ONE `key_switches.role2_opening`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedDeferredGkrPayload<F: Field, EF: Field, O, M> {
    pub protocol_version: u32,
    pub gates: Vec<
        DeferredGkrPayload<
            F,
            O,
            decomp::canonical::gkr::MultProof<F, EF, O, ()>,
            (),
            (),
        >,
    >,
    pub role0_opening: M,
    pub key_switches: final_stage::gkr::BatchedDeferredProof<F, EF, O, M>,
}

#[inline]
fn remap_role0_batch_idx(g: usize, d: usize, borrow_len: usize, num_gates: usize, idx: usize) -> usize {
    let gate_witness_len = 2 * d + 7 + borrow_len;
    let base_g = g * gate_witness_len;
    let key_base = num_gates * gate_witness_len;
    if idx < 2 * d + 7 {
        base_g + idx
    } else if idx < 4 * d + 7 {
        key_base + (idx - (2 * d + 7))
    } else {
        base_g + (2 * d + 7) + (idx - (4 * d + 7))
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_batch_deferred_gkr_prepared<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    statements: &[Statement<'_, F>],
    prepared_gates: Vec<PreparedWitness<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<BatchedDeferredGkrPayload<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let timer = Instant::now();
    let num_gates = statements.len();
    if num_gates == 0 || prepared_gates.len() != num_gates {
        return Err(error("batched PBS empty or statement/trace count mismatch"));
    }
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
    let decomp_cfg = cfg.decomposition::<F>()?;
    let role0_layout_pair = pp
        .coefficients
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    let normalized_stmts: Vec<_> = statements
        .iter()
        .map(|s| statement::<F, H, P>(pp.coefficients, s))
        .collect();

    // Precompute borrows for all `K` gates in parallel, then stack all `K * (2d + 7 + borrow_len)`
    // witness tables into ONE single Role-0 Joint Witness Merkle Tree!
    let borrow_num_vars = pp.borrows.num_vars();
    let pre_borrows_all: Vec<Vec<PackedTable<F>>> = prepared_gates
        .par_iter()
        .map(|pw| {
            if pw.co_tables.len() != 2 * d + 1 || pw.ac_tables.len() != 4 || pw.in_tables.len() != 2
            {
                return Err(error("native witness table count"));
            }
            decomp::canonical::gkr::precompute_pair_borrow_tables::<F>(
                &decomp_cfg,
                borrow_num_vars,
                width,
                [&pw.in_tables[0], &pw.in_tables[1]],
                [&pw.co_tables[..d], &pw.co_tables[d..2 * d]],
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let borrow_len = pre_borrows_all[0].len();
    let gate_witness_len = 2 * d + 7 + borrow_len;

    let mut all_first_group = Vec::with_capacity(num_gates * gate_witness_len);
    let mut final_accs = Vec::with_capacity(num_gates);
    let mut ks_tables_per_gate = Vec::with_capacity(num_gates);
    for (pw, bt) in prepared_gates.into_iter().zip(pre_borrows_all) {
        if bt.len() != borrow_len {
            return Err(error("inconsistent Role-0 borrow count across gates"));
        }
        all_first_group.extend(pw.co_tables);
        all_first_group.extend(pw.ac_tables);
        all_first_group.extend(pw.in_tables);
        all_first_group.extend(bt);
        final_accs.push(pp.coefficients.normalize_values(pw.final_acc));
        ks_tables_per_gate.push(pw.ks_tables);
    }

    let (all_commits, all_states_owned) =
        if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
            let mut all_first_layouts = Vec::with_capacity(num_gates * gate_witness_len);
            for _ in 0..num_gates {
                all_first_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
                all_first_layouts.push(full_padded.clone());
                all_first_layouts.extend((0..4).map(|_| full_padded.clone()));
                all_first_layouts.extend((0..2).map(|_| half_dup.clone()));
                all_first_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
            }
            pp.coefficients
                .commit_group_with_layouts_owned(all_first_group, &all_first_layouts, rng)
                .map_err(convert)?
        } else {
            pp.coefficients
                .commit_group(&all_first_group, rng)
                .map_err(convert)?
        };

    // Unpack per-gate commitments so the batch header binds all `K` statements & commitments upfront.
    let mut gate_co_commits = Vec::with_capacity(num_gates);
    let mut gate_ac_commits = Vec::with_capacity(num_gates);
    let mut gate_in_commits = Vec::with_capacity(num_gates);
    let mut gate_borrow_commits = Vec::with_capacity(num_gates);
    for chunk in all_commits.chunks_exact(gate_witness_len) {
        gate_co_commits.push(chunk[..2 * d + 1].to_vec());
        gate_ac_commits.push(chunk[2 * d + 1..2 * d + 5].to_vec());
        gate_in_commits.push(chunk[2 * d + 5..2 * d + 7].to_vec());
        gate_borrow_commits.push(chunk[2 * d + 7..].to_vec());
    }

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(
        b"HasteBoots Batched Virtual-NTT Role-0 v1",
        &(
            PROTOCOL_VERSION_GKR_BATCH,
            num_gates as u64,
            EF::D,
            &expected,
            contexts::<F, H, P>(pp)?,
            &normalized_stmts,
            &gate_co_commits,
            &gate_in_commits,
            &gate_ac_commits,
            &final_accs,
        ),
    );
    let key = setup.br_oracles(pp.key).map_err(convert)?;
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let eval_num_vars = pp.evaluations.num_vars();
    let poly_len = cfg.n;
    let active_len = cfg.n * cfg.lwe;
    let ntt_batch = poly_len * 32;
    stats.preparation += timer.elapsed();

    let mut s_iter = all_states_owned.into_iter();
    let mut kept_states: Vec<P::State> = Vec::with_capacity(num_gates * gate_witness_len);
    let mut gate_payloads = Vec::with_capacity(num_gates);
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::new();
    let mut shared_had_key_queries = Vec::with_capacity(num_gates);
    let mut shared_had_key_vals: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_gates); 2 * d];

    for g in 0..num_gates {
        let mut gs: Vec<P::State> = s_iter.by_ref().take(gate_witness_len).collect();
        let pre_bs = gs.split_off(2 * d + 7);
        let in_states = gs.split_off(2 * d + 5);
        let ac_states = gs.split_off(2 * d + 1);
        let co_states = gs;

        let t_had = Instant::now();
        let co_slices: Vec<&[F]> = co_states.iter().map(|st| P::table(st).values()).collect();
        let ev_tables = co_slices
            .par_iter()
            .enumerate()
            .map(|(idx, &src)| {
                let half = src.len() / 2;
                let mut v = vec![F::zero(); src.len()];
                if idx < 2 * d && active_len <= half {
                    v[..active_len].copy_from_slice(&src[..active_len]);
                    v[..active_len]
                        .par_chunks_mut(ntt_batch)
                        .try_for_each(|batch| {
                            let native = F::get_ntt_table(log_n).map_err(convert)?;
                            for poly in batch.chunks_exact_mut(poly_len) {
                                native.transform_slice(poly);
                            }
                            Ok::<(), Error>(())
                        })?;
                    v.copy_within(0..active_len, half);
                } else if active_len <= half {
                    let (lo_half, hi_half) = v.split_at_mut(half);
                    let (r0, r1) = rayon::join(
                        || {
                            lo_half[..active_len].copy_from_slice(&src[..active_len]);
                            lo_half[..active_len].par_chunks_mut(ntt_batch).try_for_each(
                                |batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                },
                            )
                        },
                        || {
                            hi_half[..active_len]
                                .copy_from_slice(&src[half..half + active_len]);
                            hi_half[..active_len].par_chunks_mut(ntt_batch).try_for_each(
                                |batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                },
                            )
                        },
                    );
                    r0?;
                    r1?;
                } else {
                    v.copy_from_slice(src);
                    v.par_chunks_mut(ntt_batch).try_for_each(|batch| {
                        let native = F::get_ntt_table(log_n).map_err(convert)?;
                        for poly in batch.chunks_exact_mut(poly_len) {
                            native.transform_slice(poly);
                        }
                        Ok::<(), Error>(())
                    })?;
                }
                PackedTable::new(eval_num_vars, width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;

        let co = oracles::<F, H, P>(pp.coefficients, &gate_co_commits[g], &co_states);
        let ac: Vec<_> = gate_ac_commits[g]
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
        let input = oracles::<F, H, P>(pp.inputs, &gate_in_commits[g], &in_states);
        let bound_factors: Vec<_> = (0..2 * d)
            .flat_map(|i| [co[i].verifier(), key[i].verifier()])
            .chain(std::iter::once(co[2 * d].verifier()))
            .collect();
        let eval_factors: Vec<&PackedTable<F>> = (0..2 * d)
            .flat_map(|i| [&ev_tables[i], key[i].table()])
            .chain(std::iter::once(&ev_tables[2 * d]))
            .collect();
        let (hadamard, hadamard_claims) =
            <stages::ClassicalGkr as stages::DeferredGkrStages<F, EF, H, P>>::hadamard_deferred(
                &mut trans,
                &shape(eval_num_vars, width, 2 * d),
                &bound_factors,
                &eval_factors,
                pp.helper,
                rng,
            )?;
        drop(eval_factors);
        drop(ev_tables);
        stats.hadamard += t_had.elapsed();

        let t_dec = Instant::now();
        let d0_refs: Vec<_> = co[..d].iter().collect();
        let d1_refs: Vec<_> = co[d..2 * d].iter().collect();
        let (decomposition, borrow_states, decomp_claims) =
            decomp::canonical::gkr::prove_pair_deferred_precommitted_with_statistics::<
                F,
                EF,
                H,
                P,
                R,
            >(
                &mut trans,
                &decomp_cfg,
                [&input[0], &input[1]],
                pp.borrows,
                pp.helper,
                [&d0_refs, &d1_refs],
                role0_layout_pair.as_ref().map(|(_, half_dup)| half_dup),
                Some((gate_borrow_commits[g].clone(), pre_bs)),
                &mut stats.canonical_lookup,
                rng,
            )
            .map_err(convert)?;
        stats.decomposition += t_dec.elapsed();

        let t_acc = Instant::now();
        let s_borrowed = normalized_stmts[g].borrowed();
        let (plan, initial) = public_inputs(cfg, &s_borrowed)?;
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
            &final_accs[g],
            &sources,
        )
        .map_err(convert)?;
        stats.accumulator += t_acc.elapsed();

        let t_mono = Instant::now();
        let (monomial, mono_claims) =
            <stages::ClassicalGkr as stages::DeferredGkrStages<F, EF, H, P>>::monomial_deferred(
                &mut trans,
                &plan,
                pp.monomial,
                &[&ac[0], &ac[1]],
                pp.helper,
                rng,
            )?;
        stats.monomial += t_mono.elapsed();

        drop(bound_factors);
        drop((co, ac, input));

        let mut gate_stages = build_role0_stage_claims(
            d,
            cfg.n,
            borrow_len,
            hadamard_claims,
            decomp_claims,
            acc_claims,
            mono_claims,
        )?;
        // Stage 1 is `had_key` on `br_key[0..2d]` (`queries.len() == 1`, `ntt = None`):
        // merge all `K` gates' `had_key` claims into ONE multi-query stage on shared `br_key`!
        let key_stage = gate_stages.remove(1);
        debug_assert_eq!(key_stage.queries.len(), 1);
        shared_had_key_queries.push(key_stage.queries.into_iter().next().unwrap());
        for (ki, mut kv) in key_stage.values_per_table.into_iter().enumerate() {
            shared_had_key_vals[ki].push(kv.pop().unwrap());
        }
        for mut stg in gate_stages {
            for idx in &mut stg.table_indices {
                *idx = remap_role0_batch_idx(g, d, borrow_len, num_gates, *idx);
            }
            all_stage_claims.push(stg);
        }

        kept_states.extend(co_states);
        kept_states.extend(ac_states);
        kept_states.extend(in_states);
        kept_states.extend(borrow_states);

        gate_payloads.push(DeferredGkrPayload {
            protocol_version: PROTOCOL_VERSION_GKR_BATCH,
            coefficients: gate_co_commits[g].clone(),
            decomposition_inputs: gate_in_commits[g].clone(),
            accumulators: gate_ac_commits[g].clone(),
            final_accumulator: final_accs[g].clone(),
            hadamard,
            decomposition,
            accumulator,
            monomial,
            role0_opening: (),
            key_switch: (),
        });
    }

    let t_open = Instant::now();
    let key_base = num_gates * gate_witness_len;
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + 2 * d).collect(),
        queries: shared_had_key_queries,
        values_per_table: shared_had_key_vals,
        ntt_poly_size: None,
    });
    let total_role0_tables = key_base + 2 * d;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_role0_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_role0_tables);
    for (c, st) in all_commits.iter().zip(&kept_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &key {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    let role0_opening = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let mut all_layouts = Vec::with_capacity(total_role0_tables);
        for _ in 0..num_gates {
            all_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            all_layouts.push(full_padded.clone());
            all_layouts.extend((0..4).map(|_| full_padded.clone()));
            all_layouts.extend((0..2).map(|_| half_dup.clone()));
            all_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        all_layouts.extend((0..2 * d).map(|_| full_padded.clone()));
        pp.coefficients
            .open_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_states,
                &all_stage_claims,
                &all_layouts,
            )
            .map_err(convert)?
    } else {
        pp.coefficients
            .open_deferred_multi_root(&mut trans, &all_roots, &all_states, &all_stage_claims)
            .map_err(convert)?
    };
    stats.role0_opening += t_open.elapsed();

    drop(all_states);
    drop(all_roots);
    drop(key);
    P::drop_states(kept_states);

    let t_ks = Instant::now();
    let acc_refs: Vec<&[F]> = final_accs.iter().map(Vec::as_slice).collect();
    let out_as: Vec<&[F]> = normalized_stmts
        .iter()
        .map(|ns| ns.output_a.as_slice())
        .collect();
    let out_bs: Vec<F> = normalized_stmts.iter().map(|ns| ns.output_b).collect();
    let key_switches = final_stage::gkr::prove_batch_deferred::<F, EF, H, P, R>(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &acc_refs,
        &out_as,
        &out_bs,
        &ks_tables_per_gate,
        rng,
    )
    .map_err(convert)?;
    stats.key_switch += t_ks.elapsed();

    Ok(BatchedDeferredGkrPayload {
        protocol_version: PROTOCOL_VERSION_GKR_BATCH,
        gates: gate_payloads,
        role0_opening,
        key_switches,
    })
}

fn verify_batch_deferred_gkr_inner<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[Statement<'_, F>],
    proof: &BatchedDeferredGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if proof.protocol_version != PROTOCOL_VERSION_GKR_BATCH {
        return Err(error("unsupported batched PBS protocol version"));
    }
    let num_gates = statements.len();
    if num_gates == 0 || proof.gates.len() != num_gates {
        return Err(error("batched PBS statement/proof gate count mismatch"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let d = cfg
        .decomposition::<F>()?
        .num_digits::<F>()
        .map_err(convert)?;

    let normalized_stmts: Vec<_> = statements
        .iter()
        .map(|s| statement::<F, H, P>(pp.coefficients, s))
        .collect();
    let mut gate_co_commits = Vec::with_capacity(num_gates);
    let mut gate_in_commits = Vec::with_capacity(num_gates);
    let mut gate_ac_commits = Vec::with_capacity(num_gates);
    let mut final_accs = Vec::with_capacity(num_gates);

    for gp in &proof.gates {
        if gp.protocol_version != PROTOCOL_VERSION_GKR_BATCH
            || gp.coefficients.len() != 2 * d + 1
            || gp.decomposition_inputs.len() != 2
            || gp.accumulators.len() != 4
            || gp.final_accumulator.len() != 2 * cfg.n
        {
            return Err(error("batched PBS gate commitment or accumulator dimensions"));
        }
        pp.coefficients
            .validate_values(&gp.final_accumulator)
            .map_err(convert)?;
        gate_co_commits.push(gp.coefficients.clone());
        gate_in_commits.push(gp.decomposition_inputs.clone());
        gate_ac_commits.push(gp.accumulators.clone());
        final_accs.push(gp.final_accumulator.clone());
    }

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(
        b"HasteBoots Batched Virtual-NTT Role-0 v1",
        &(
            PROTOCOL_VERSION_GKR_BATCH,
            num_gates as u64,
            EF::D,
            setup,
            contexts::<F, H, P>(pp)?,
            &normalized_stmts,
            &gate_co_commits,
            &gate_in_commits,
            &gate_ac_commits,
            &final_accs,
        ),
    );
    drop((gate_co_commits, gate_in_commits, gate_ac_commits, final_accs));

    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;
    let decomp_cfg = cfg.decomposition::<F>()?;
    let borrow_len = proof.gates[0].decomposition.borrow_commitments.len();
    let gate_witness_len = 2 * d + 7 + borrow_len;

    let mut all_roots: Vec<&Commitment<H::Output>> =
        Vec::with_capacity(num_gates * gate_witness_len + 2 * d);
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::new();
    let mut shared_had_key_queries = Vec::with_capacity(num_gates);
    let mut shared_had_key_vals: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_gates); 2 * d];

    for g in 0..num_gates {
        let gp = &proof.gates[g];
        if gp.decomposition.borrow_commitments.len() != borrow_len {
            return Err(error("inconsistent Role-0 borrow commitment count across gates"));
        }
        let co = public(pp.coefficients, &gp.coefficients);
        let input = public(pp.inputs, &gp.decomposition_inputs);
        let factors: Vec<_> = (0..2 * d)
            .flat_map(|i| [&co[i], &key[i]])
            .chain(std::iter::once(&co[2 * d]))
            .map(|s| CanonicalVerifierOracle {
                parameters: s.parameters,
                commitment: s.commitment,
            })
            .collect();
        let hadamard_claims =
            <stages::ClassicalGkr as stages::DeferredGkrStages<F, EF, H, P>>::verify_hadamard_deferred(
                &mut trans,
                &shape(pp.evaluations.num_vars(), width, 2 * d),
                &factors,
                pp.helper,
                &gp.hadamard,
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
        let decomp_claims = decomp::canonical::gkr::verify_pair_deferred::<F, EF, H, P>(
            &mut trans,
            &decomp_cfg,
            [&input[0], &input[1]],
            pp.borrows,
            pp.helper,
            [&d0_pub, &d1_pub],
            &gp.decomposition,
        )
        .map_err(convert)?;
        let ac: Vec<_> = gp
            .accumulators
            .iter()
            .zip(pp.accumulators)
            .map(|(commitment, parameters)| CanonicalVerifierOracle {
                parameters,
                commitment,
            })
            .collect();
        let s_borrowed = normalized_stmts[g].borrowed();
        let (plan, initial) = public_inputs(cfg, &s_borrowed)?;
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
            &gp.final_accumulator,
            &sources,
            &gp.accumulator,
        )
        .map_err(convert)?;
        let mono_claims =
            <stages::ClassicalGkr as stages::DeferredGkrStages<F, EF, H, P>>::verify_monomial_deferred(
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
                &gp.monomial,
            )?;

        let mut gate_stages = build_role0_stage_claims(
            d,
            cfg.n,
            borrow_len,
            hadamard_claims,
            decomp_claims,
            acc_claims,
            mono_claims,
        )?;
        let key_stage = gate_stages.remove(1);
        shared_had_key_queries.push(key_stage.queries.into_iter().next().unwrap());
        for (ki, mut kv) in key_stage.values_per_table.into_iter().enumerate() {
            shared_had_key_vals[ki].push(kv.pop().unwrap());
        }
        for mut stg in gate_stages {
            for idx in &mut stg.table_indices {
                *idx = remap_role0_batch_idx(g, d, borrow_len, num_gates, *idx);
            }
            all_stage_claims.push(stg);
        }

        all_roots.extend(gp.coefficients.iter());
        all_roots.extend(gp.accumulators.iter());
        all_roots.extend(gp.decomposition_inputs.iter());
        all_roots.extend(gp.decomposition.borrow_commitments.iter());
    }

    let key_base = num_gates * gate_witness_len;
    all_roots.extend(key.iter().map(|k| k.commitment));
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + 2 * d).collect(),
        queries: shared_had_key_queries,
        values_per_table: shared_had_key_vals,
        ntt_poly_size: None,
    });

    if let Some(num_rows) = pp.coefficients.lift_logical_rows() {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        let mut all_layouts = Vec::with_capacity(key_base + 2 * d);
        for _ in 0..num_gates {
            all_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            all_layouts.push(full_padded.clone());
            all_layouts.extend((0..4).map(|_| full_padded.clone()));
            all_layouts.extend((0..2).map(|_| half_dup.clone()));
            all_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        all_layouts.extend((0..2 * d).map(|_| full_padded.clone()));
        pp.coefficients
            .verify_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_stage_claims,
                &all_layouts,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    } else {
        pp.coefficients
            .verify_deferred_multi_root(
                &mut trans,
                &all_roots,
                &all_stage_claims,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    }

    let acc_refs: Vec<&[F]> = proof
        .gates
        .iter()
        .map(|gp| gp.final_accumulator.as_slice())
        .collect();
    let out_as: Vec<&[F]> = normalized_stmts
        .iter()
        .map(|ns| ns.output_a.as_slice())
        .collect();
    let out_bs: Vec<F> = normalized_stmts.iter().map(|ns| ns.output_b).collect();
    final_stage::gkr::verify_batch_deferred::<F, EF, H, P>(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &acc_refs,
        &out_as,
        &out_bs,
        &proof.key_switches,
    )
    .map_err(convert)
}

/// Dedicated wire/transcript version for Virtual-CMux + Virtual-Input Complete PBS (`Protocol-16`):
/// - Drops the 5 algebraically redundant Role-0 witness tables (`ac[1..4], in[0..2]` = `48` physical rows,
///   shrinking Role-0 committed witness rows from `180 -> 132` = `-26.7%`!)
/// - Drops Role-2's `input` commitment (`27 -> 26` witness tables)
/// - Eliminates BOTH Role-0 and Role-2 `packed_linear` subproofs and reuses Hadamard digit NTTs in Monomial!
pub const PROTOCOL_VERSION_GKR_VIRTUAL: u32 = 16;

/// Complete PBS payload for `Protocol-16` (`PROTOCOL_VERSION_GKR_VIRTUAL = 16`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualGkrPayload<F: Field, EF: Field, O, M> {
    pub protocol_version: u32,
    /// `2d + 1` Role-0 CMux digit & sum-product roots (`co[0..2d+1]`).
    pub coefficients: Vec<Commitment<O>>,
    /// Single Role-0 `INPUT_ACC` (`ac[0]`) commitment (`ac[1..4]` and `in[0..2]` are virtual!).
    pub input_accumulator: Commitment<O>,
    pub final_accumulator: Vec<F>,
    pub hadamard: relation::BatchedCanonicalRelationProof<F, ()>,
    pub decomposition: decomp::canonical::gkr::VirtualMultProof<F, EF, O, ()>,
    pub accumulator: acc::VirtualCmuxProof<F>,
    pub monomial: mono::canonical::VirtualCmuxDeferredProof<F>,
    pub role0_opening: M,
    pub key_switch: final_stage::gkr::VirtualDeferredProof<F, EF, O, M>,
}

pub(super) struct PreparedVirtualWitness<F> {
    pub(super) co_tables: Vec<PackedTable<F>>,
    pub(super) ac0_table: PackedTable<F>,
    pub(super) final_acc: Vec<F>,
    pub(super) ks_tables: Vec<PackedTable<F>>,
}

fn usize_to_field_pbs<F: Field>(mut n: usize) -> F {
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

/// Extract ONLY the independent witness tables `(co[0..2d+1], ac[0], final_acc, ks_tables)` for
/// `Protocol-16`, skipping allocation & copying of `ac[1..4]` and `in[0..2]` (~80 MiB saved/gate).
pub(super) fn prepare_virtual_witness<F: NTTField>(
    cfg: &Config,
    width: usize,
    trace: &PBSTrace<F>,
) -> Result<PreparedVirtualWitness<F>, Error> {
    let extract_br = || -> Result<(Vec<PackedTable<F>>, PackedTable<F>, Vec<F>), Error> {
        let shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
        let active = cfg.n * cfg.lwe;
        let half = cfg.n * shape.padded_rounds();
        let vars = (2 * half / width).ilog2() as usize;
        let pair = |a: &[F], b: &[F]| -> Result<PackedTable<F>, Error> {
            if (a.len() != active && a.len() != half) || (b.len() != active && b.len() != half) {
                return Err(error("native active/padded source length"));
            }
            let mut v = vec![F::zero(); 2 * half];
            v[..active].copy_from_slice(&a[..active]);
            v[half..half + active].copy_from_slice(&b[..active]);
            PackedTable::new(vars, width, v).map_err(convert)
        };
        let h = &trace.blind_rotation_trace.hadamard_trace;
        let d = cfg
            .decomposition::<F>()?
            .num_digits::<F>()
            .map_err(convert)?;
        if h.num_hadamard != 2 * d || h.vec_hadamard.len() != 2 * d {
            return Err(error("native blind-rotation digit count"));
        }
        let (co_res, ac0_res) = rayon::join(
            || -> Result<(Vec<PackedTable<F>>, PackedTable<F>), Error> {
                let digits = h
                    .vec_hadamard
                    .par_iter()
                    .map(|hv| pair(&hv.bit.poly, &hv.bit.poly))
                    .collect::<Result<Vec<_>, _>>()?;
                let sp = pair(&h.sum_prod.poly.0, &h.sum_prod.poly.1)?;
                Ok((digits, sp))
            },
            || {
                let a = &trace.blind_rotation_trace.acc_trace;
                pair(&a.input_acc.poly.0, &a.input_acc.poly.1)
            },
        );
        let (mut co, sum_prod) = co_res?;
        co.push(sum_prod);
        let ac0 = ac0_res?;
        let a = &trace.blind_rotation_trace.acc_trace;
        if a.final_acc.poly.0.len() != cfg.n || a.final_acc.poly.1.len() != cfg.n {
            return Err(error("native final accumulator length"));
        }
        let final_acc = a
            .final_acc
            .poly
            .0
            .iter()
            .chain(&a.final_acc.poly.1)
            .copied()
            .collect();
        Ok((co, ac0, final_acc))
    };
    let (br_res, ks_res) = rayon::join(extract_br, || {
        ks::from_native(width, &trace.key_switching_trace).map_err(convert)
    });
    let (co_tables, ac0_table, final_acc) = br_res?;
    let ks_tables = ks_res?;
    Ok(PreparedVirtualWitness {
        co_tables,
        ac0_table,
        final_acc,
        ks_tables,
    })
}

fn build_role0_virtual_layouts(
    d: usize,
    borrow_len: usize,
    full_padded: &LiftRowLayout,
    half_dup: &LiftRowLayout,
) -> Vec<LiftRowLayout> {
    let mut layouts = Vec::with_capacity(4 * d + 2 + borrow_len);
    // co[0..2d] (`half_dup`, 96 rows) + co[2d] (`full_padded`, 12 rows)
    layouts.extend((0..2 * d).map(|_| half_dup.clone()));
    layouts.push(full_padded.clone());
    // ac[0] (`full_padded`, 12 rows)
    layouts.push(full_padded.clone());
    // br_key[0..2d] (`full_padded`, 192 preprocessed rows)
    layouts.extend((0..2 * d).map(|_| full_padded.clone()));
    // borrows[0..borrow_len] (`half_dup`, 12 rows)
    layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
    layouts
}

/// Deterministic Virtual-CMux Role-0 stage-claim builder (`Protocol-16`).
/// Registry order (`36` tables for `d = 8, borrow_len = 2` -> `132` committed witness rows):
///   `0..2d+1`                 -> `co[0..2d+1]`
///   `2d+1`                    -> `ac[0]`
///   `2d+2..4d+2`              -> `br_key[0..2d]`
///   `4d+2..4d+2+borrow_len`   -> `borrows[0..borrow_len]`
#[allow(clippy::too_many_arguments)]
fn build_role0_virtual_stage_claims<F: NTTField>(
    d: usize,
    width: usize,
    poly_size: usize,
    borrow_len: usize,
    has_lift_half_dup: bool,
    hadamard_claims: relation::DeferredClaims<F>,
    gkr_claims: crate::packed_extension_lookup::canonical::gkr::DeferredClaims<F>,
    acc_claims: acc::VirtualCmuxDeferredClaims<F>,
    mono_claims: mono::canonical::VirtualCmuxMonoClaims<F>,
) -> Result<Vec<DeferredStageClaim<F>>, Error> {
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    let ac0_idx = 2 * d + 1;
    let key_off = 2 * d + 2;
    let borrow_off = 4 * d + 2;

    let (had_q, had_v) = hadamard_claims;
    if had_v.len() != 4 * d + 1 {
        return Err(error("virtual Role-0 hadamard factor count mismatch"));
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

    let (gkr_reps, gkr_q, gkr_v) = gkr_claims;
    let gkr_idx: Vec<usize> = gkr_reps
        .into_iter()
        .map(|reg_idx| {
            if reg_idx < 2 * d {
                Ok(reg_idx)
            } else if reg_idx - 2 * d < borrow_len {
                Ok(borrow_off + (reg_idx - 2 * d))
            } else {
                Err(error("virtual Role-0 GKR registry index out of range"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let ((acc_ac0_q, acc_ac0_v), (acc_sp_q, acc_sp_v), acc_base_q) = acc_claims;
    let ((mono_ac0_q, mono_ac0_v), (mono_da_q, mono_da_v), (mono_db_q, mono_db_v)) = mono_claims;

    let mut stages = vec![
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
            table_indices: gkr_idx,
            queries: gkr_q,
            values_per_table: gkr_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![ac0_idx],
            queries: acc_ac0_q,
            values_per_table: acc_ac0_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![2 * d],
            queries: acc_sp_q,
            values_per_table: acc_sp_v,
            ntt_poly_size: None,
        },
        DeferredStageClaim {
            table_indices: vec![ac0_idx],
            queries: mono_ac0_q,
            values_per_table: mono_ac0_v,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: (0..d).collect(),
            queries: mono_da_q,
            values_per_table: mono_da_v,
            ntt_poly_size: Some(poly_size),
        },
        DeferredStageClaim {
            table_indices: (d..2 * d).collect(),
            queries: mono_db_q,
            values_per_table: mono_db_v,
            ntt_poly_size: Some(poly_size),
        },
    ];

    // On generic non-LiftWHIR PCS backends without `half_dup` layout enforcement, bind a zero-byte
    // half-equality claim `co[j](acc_base[..m-1], (I, -I)) == 0` for all `j in 0..2d`.
    if !has_lift_half_dup {
        let id = Matrix::identity(width).map_err(convert)?;
        let neg_id = Matrix::new(
            width,
            id.values().iter().map(|v: &F| -*v).collect(),
        )
        .map_err(convert)?;
        let mut q_diff = acc_base_q;
        *q_diff
            .last_mut()
            .ok_or_else(|| error("missing top half variable"))? = MatrixPair {
            zero: id,
            one: neg_id,
        };
        stages.push(DeferredStageClaim {
            table_indices: (0..2 * d).collect(),
            queries: vec![q_diff],
            values_per_table: vec![vec![vec![F::zero(); width]]; 2 * d],
            ntt_poly_size: None,
        });
    }
    Ok(stages)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prove_virtual_gkr_prepared<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    s: &Statement<'_, F>,
    prepared: PreparedVirtualWitness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<VirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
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
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s_borrowed = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s_borrowed)?;
    let PreparedVirtualWitness {
        co_tables,
        ac0_table,
        final_acc,
        ks_tables,
    } = prepared;
    if co_tables.len() != 2 * d + 1 {
        return Err(error("virtual witness coefficient table count"));
    }
    let final_acc = pp.coefficients.normalize_values(final_acc);

    let role0_layout_pair = pp
        .coefficients
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    let pre_borrows = decomp::canonical::gkr::precompute_pair_borrow_tables_from_digits::<F>(
        &decomp_cfg,
        pp.borrows.num_vars(),
        width,
        [&co_tables[..d], &co_tables[d..2 * d]],
    )
    .map_err(convert)?;
    let pre_borrow_cnt = pre_borrows.len();

    // Commit ONLY `[co[0..2d+1], ac[0], borrows[0..2]]` (`20` tables = `132` physical rows!)
    // in ONE single Role-0 Joint Witness Merkle Tree!
    let mut first_group = Vec::with_capacity(2 * d + 2 + pre_borrow_cnt);
    first_group.extend(co_tables);
    first_group.push(ac0_table);
    first_group.extend(pre_borrows);

    let (mut c_all, mut s_all) = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let mut first_layouts = Vec::with_capacity(2 * d + 2 + pre_borrow_cnt);
        first_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        first_layouts.push(full_padded.clone());
        first_layouts.push(full_padded.clone());
        first_layouts.extend((0..pre_borrow_cnt).map(|_| half_dup.clone()));
        pp.coefficients
            .commit_group_with_layouts_owned(first_group, &first_layouts, rng)
            .map_err(convert)?
    } else {
        pp.coefficients
            .commit_group(&first_group, rng)
            .map_err(convert)?
    };

    let precommitted_borrows = if pre_borrow_cnt > 0 {
        let bc = c_all.split_off(2 * d + 2);
        let bs = s_all.split_off(2 * d + 2);
        Some((bc, bs))
    } else {
        None
    };
    let input_accumulator = c_all.pop().unwrap();
    let ac0_state = s_all.pop().unwrap();
    let coefficients = c_all;
    let co_states = s_all;

    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let co_slices: Vec<&[F]> = co_states.iter().map(|st| P::table(st).values()).collect();
    let eval_num_vars = pp.evaluations.num_vars();
    let poly_len = cfg.n;
    let active_len = cfg.n * cfg.lwe;
    let ntt_batch = poly_len * 32;
    let ev_tables = co_slices
        .par_iter()
        .enumerate()
        .map(|(idx, &src)| {
            let half = src.len() / 2;
            let mut v = vec![F::zero(); src.len()];
            if idx < 2 * d && active_len <= half {
                v[..active_len].copy_from_slice(&src[..active_len]);
                v[..active_len]
                    .par_chunks_mut(ntt_batch)
                    .try_for_each(|batch| {
                        let native = F::get_ntt_table(log_n).map_err(convert)?;
                        for poly in batch.chunks_exact_mut(poly_len) {
                            native.transform_slice(poly);
                        }
                        Ok::<(), Error>(())
                    })?;
                v.copy_within(0..active_len, half);
            } else if active_len <= half {
                let (lo_half, hi_half) = v.split_at_mut(half);
                let (r0, r1) = rayon::join(
                    || {
                        lo_half[..active_len].copy_from_slice(&src[..active_len]);
                        lo_half[..active_len]
                            .par_chunks_mut(ntt_batch)
                            .try_for_each(|batch| {
                                let native = F::get_ntt_table(log_n).map_err(convert)?;
                                for poly in batch.chunks_exact_mut(poly_len) {
                                    native.transform_slice(poly);
                                }
                                Ok::<(), Error>(())
                            })
                    },
                    || {
                        hi_half[..active_len].copy_from_slice(&src[half..half + active_len]);
                        hi_half[..active_len]
                            .par_chunks_mut(ntt_batch)
                            .try_for_each(|batch| {
                                let native = F::get_ntt_table(log_n).map_err(convert)?;
                                for poly in batch.chunks_exact_mut(poly_len) {
                                    native.transform_slice(poly);
                                }
                                Ok::<(), Error>(())
                            })
                    },
                );
                r0?;
                r1?;
            } else {
                v.copy_from_slice(src);
                v.par_chunks_mut(ntt_batch).try_for_each(|batch| {
                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                    for poly in batch.chunks_exact_mut(poly_len) {
                        native.transform_slice(poly);
                    }
                    Ok::<(), Error>(())
                })?;
            }
            PackedTable::new(eval_num_vars, width, v).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(
        b"HasteBoots Virtual-CMux Role-0 v16",
        &(
            PROTOCOL_VERSION_GKR_VIRTUAL,
            EF::D,
            &expected,
            contexts::<F, H, P>(pp)?,
            &normalized,
            &coefficients,
            &input_accumulator,
            &final_acc,
        ),
    );
    let co = oracles::<F, H, P>(pp.coefficients, &coefficients, &co_states);
    let ac0 = CanonicalProverOracle::<F, H, P> {
        parameters: pp.accumulators[0],
        commitment: &input_accumulator,
        state: &ac0_state,
    };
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
    let (hadamard, hadamard_claims) =
        <stages::ClassicalGkr as stages::DeferredGkrStages<F, EF, H, P>>::hadamard_deferred(
            &mut trans,
            &shape(eval_num_vars, width, 2 * d),
            &bound_factors,
            &eval_factors,
            pp.helper,
            rng,
        )?;
    drop(eval_factors);
    stats.hadamard += timer.elapsed();

    let timer = Instant::now();
    let d0_refs: Vec<_> = co[..d].iter().collect();
    let d1_refs: Vec<_> = co[d..2 * d].iter().collect();
    let (decomposition, borrow_states, gkr_claims) =
        decomp::canonical::gkr::prove_pair_virtual_deferred_precommitted_with_statistics::<
            F,
            EF,
            H,
            P,
            R,
        >(
            &mut trans,
            &decomp_cfg,
            pp.borrows,
            pp.helper,
            [&d0_refs, &d1_refs],
            role0_layout_pair.as_ref().map(|(_, half_dup)| half_dup),
            precommitted_borrows,
            &mut stats.canonical_lookup,
            rng,
        )
        .map_err(convert)?;
    stats.decomposition += timer.elapsed();

    let timer = Instant::now();
    let (accumulator, acc_claims) = acc::prove_virtual_cmux_deferred::<F, H, P>(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &final_acc,
        [&ac0, &co[2 * d]],
    )
    .map_err(convert)?;
    stats.accumulator += timer.elapsed();

    let timer = Instant::now();
    let (monomial, mono_claims) = mono::canonical::prove_virtual_cmux_deferred::<F, H, P>(
        &mut trans,
        &plan,
        pp.monomial,
        &ac0,
        &d0_refs,
        &d1_refs,
        &ev_tables[..d],
        &ev_tables[d..2 * d],
        radix,
    )
    .map_err(convert)?;
    drop(ev_tables);
    stats.monomial += timer.elapsed();

    let timer = Instant::now();
    let borrow_len = decomposition.borrow_commitments.len();
    let stage_claims = build_role0_virtual_stage_claims(
        d,
        width,
        cfg.n,
        borrow_len,
        role0_layout_pair.is_some(),
        hadamard_claims,
        gkr_claims,
        acc_claims,
        mono_claims,
    )?;
    let total_tables = 4 * d + 2 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_tables);
    for (c, st) in coefficients.iter().zip(&co_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    all_roots.push(&input_accumulator);
    all_states.push(&ac0_state);
    for k in &key {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    for (c, st) in decomposition.borrow_commitments.iter().zip(&borrow_states) {
        all_roots.push(c);
        all_states.push(st);
    }
    let role0_opening = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let all_layouts = build_role0_virtual_layouts(d, borrow_len, full_padded, half_dup);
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

    drop(all_states);
    drop(all_roots);
    drop(bound_factors);
    drop((d0_refs, d1_refs));
    drop((co, ac0, key));
    P::drop_states(
        co_states
            .into_iter()
            .chain(std::iter::once(ac0_state))
            .chain(borrow_states)
            .collect(),
    );

    let timer = Instant::now();
    let key_switch = final_stage::gkr::prove_virtual_deferred::<F, EF, H, P, R>(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &final_acc,
        s_borrowed.output_a,
        s_borrowed.output_b,
        &ks_tables,
        rng,
    )
    .map_err(convert)?;
    stats.key_switch += timer.elapsed();

    Ok(VirtualGkrPayload {
        protocol_version: PROTOCOL_VERSION_GKR_VIRTUAL,
        coefficients,
        input_accumulator,
        final_accumulator: final_acc,
        hadamard,
        decomposition,
        accumulator,
        monomial,
        role0_opening,
        key_switch,
    })
}

pub(super) fn verify_virtual_gkr_inner<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    s: &Statement<'_, F>,
    proof: &VirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if proof.protocol_version != PROTOCOL_VERSION_GKR_VIRTUAL {
        return Err(error("unsupported virtual-cmux complete PBS protocol version"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    pp.coefficients
        .validate_values(&proof.final_accumulator)
        .map_err(convert)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    if proof.coefficients.len() != 2 * d + 1 || proof.final_accumulator.len() != 2 * cfg.n {
        return Err(error("virtual-cmux Role-0 source or endpoint counts"));
    }
    let normalized = statement::<F, H, P>(pp.coefficients, s);
    let s_borrowed = normalized.borrowed();
    let (plan, initial) = public_inputs(cfg, &s_borrowed)?;

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(
        b"HasteBoots Virtual-CMux Role-0 v16",
        &(
            PROTOCOL_VERSION_GKR_VIRTUAL,
            EF::D,
            setup,
            contexts::<F, H, P>(pp)?,
            &normalized,
            &proof.coefficients,
            &proof.input_accumulator,
            &proof.final_accumulator,
        ),
    );

    let co = public(pp.coefficients, &proof.coefficients);
    let ac0 = CanonicalVerifierOracle {
        parameters: pp.accumulators[0],
        commitment: &proof.input_accumulator,
    };
    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;
    let factors: Vec<_> = (0..2 * d)
        .flat_map(|i| [&co[i], &key[i]])
        .chain(std::iter::once(&co[2 * d]))
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let hadamard_claims =
        <stages::ClassicalGkr as stages::DeferredGkrStages<F, EF, H, P>>::verify_hadamard_deferred(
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
    let gkr_claims = decomp::canonical::gkr::verify_pair_virtual_deferred::<F, EF, H, P>(
        &mut trans,
        &decomp_cfg,
        pp.borrows,
        pp.helper,
        [&d0_pub, &d1_pub],
        &proof.decomposition,
    )
    .map_err(convert)?;
    let acc_claims = acc::verify_virtual_cmux_deferred::<F, H, P>(
        &mut trans,
        &acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?,
        &initial,
        &proof.final_accumulator,
        [
            CanonicalVerifierOracle {
                parameters: ac0.parameters,
                commitment: ac0.commitment,
            },
            CanonicalVerifierOracle {
                parameters: co[2 * d].parameters,
                commitment: co[2 * d].commitment,
            },
        ],
        &proof.accumulator,
    )
    .map_err(convert)?;
    let mono_claims = mono::canonical::verify_virtual_cmux_deferred::<F, H, P>(
        &mut trans,
        &plan,
        pp.monomial,
        &ac0,
        &d0_pub,
        &d1_pub,
        radix,
        &proof.monomial,
    )
    .map_err(convert)?;

    let borrow_len = proof.decomposition.borrow_commitments.len();
    let has_lift = pp.coefficients.lift_logical_rows().is_some();
    let stage_claims = build_role0_virtual_stage_claims(
        d,
        width,
        cfg.n,
        borrow_len,
        has_lift,
        hadamard_claims,
        gkr_claims,
        acc_claims,
        mono_claims,
    )?;
    let total_tables = 4 * d + 2 + borrow_len;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_tables);
    all_roots.extend(proof.coefficients.iter());
    all_roots.push(&proof.input_accumulator);
    all_roots.extend(key.iter().map(|k| k.commitment));
    all_roots.extend(proof.decomposition.borrow_commitments.iter());
    if let Some(num_rows) = pp.coefficients.lift_logical_rows() {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        let all_layouts = build_role0_virtual_layouts(d, borrow_len, &full_padded, &half_dup);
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
            .verify_deferred_multi_root(
                &mut trans,
                &all_roots,
                &stage_claims,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    }

    final_stage::gkr::verify_virtual_deferred::<F, EF, H, P>(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &proof.final_accumulator,
        s_borrowed.output_a,
        s_borrowed.output_b,
        &proof.key_switch,
    )
    .map_err(convert)
}

/// Fused `K`-gate Shared-Key Virtual-CMux Complete TFHE PBS Payload (`Protocol-16` Multi-PBS):
/// - ONE Joint Role-0 Witness Merkle Tree (`20 * K` tables = `132 * K` physical rows, `-26.7%` vs `v15`)
/// - ONE 3-Challenge Shared-Key Folded Hadamard proof (`<= 3` Virtual-NTT ZeroChecks instead of `K`!)
/// - ONE Cross-Gate Fused `(21 + ceil(log2(K)))`-layer Role-0 Multiplicative-GKR proof (`O(log K)` layers!)
/// - Per-gate Virtual-CMux Accumulator (`16` vectors/gate) & Coefficient-Domain Virtual-CMux Monomial (`2` NTTs/gate)
/// - ONE `role0_opening` + ONE Fused `K`-Gate Virtual-Input `key_switches` (`role2_opening`)!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedVirtualGkrPayload<F: Field, EF: Field, O, M> {
    pub protocol_version: u32,
    pub coefficients_per_gate: Vec<Vec<Commitment<O>>>,
    pub input_accumulators_per_gate: Vec<Commitment<O>>,
    pub final_accumulators_per_gate: Vec<Vec<F>>,
    pub fused_hadamard: final_stage::SharedKeyFoldedRelationProof<F>,
    pub fused_decomposition: decomp::canonical::gkr::FusedBatchVirtualMultProof<F, EF, O>,
    pub accumulators_per_gate: Vec<acc::VirtualCmuxProof<F>>,
    pub monomials_per_gate: Vec<mono::canonical::VirtualCmuxDeferredProof<F>>,
    pub role0_opening: M,
    pub key_switches: final_stage::gkr::BatchedVirtualFusedProof<F, EF, O, M>,
}

#[inline]
fn remap_role0_virtual_batch_witness(
    g: usize,
    d: usize,
    borrow_len: usize,
    local_idx: usize,
) -> usize {
    let gate_witness_len = 2 * d + 2 + borrow_len;
    g * gate_witness_len + local_idx
}

fn build_role0_fold_tau_powers<F: Field>(
    trans: &mut Transcript<F>,
    num_gates: usize,
    ext_deg: usize,
) -> Vec<Vec<F>> {
    if num_gates <= 1 {
        return vec![vec![F::one(); num_gates]];
    }
    let num_taus = if ext_deg >= 6 { 6 } else { 3 };
    let taus = trans.get_vec_challenge(b"HasteBoots Role-0 shared-key fold taus v16", num_taus);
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
pub(super) fn prove_batch_virtual_gkr_prepared<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    statements: &[Statement<'_, F>],
    prepared_gates: Vec<PreparedVirtualWitness<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<BatchedVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_monomial::canonical::VirtualNttQueryPlan;
    use sumcheck::packed_zero;

    let timer = Instant::now();
    let num_gates = statements.len();
    if num_gates == 0 || prepared_gates.len() != num_gates {
        return Err(error("batched v16 PBS empty or statement/trace count mismatch"));
    }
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
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let role0_layout_pair = pp
        .coefficients
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    let normalized_stmts: Vec<_> = statements
        .iter()
        .map(|s| statement::<F, H, P>(pp.coefficients, s))
        .collect();

    let borrow_num_vars = pp.borrows.num_vars();
    let pre_borrows_all: Vec<Vec<PackedTable<F>>> = prepared_gates
        .par_iter()
        .map(|pw| {
            if pw.co_tables.len() != 2 * d + 1 {
                return Err(error("virtual witness coefficient table count"));
            }
            decomp::canonical::gkr::precompute_pair_borrow_tables_from_digits::<F>(
                &decomp_cfg,
                borrow_num_vars,
                width,
                [&pw.co_tables[..d], &pw.co_tables[d..2 * d]],
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let borrow_len = pre_borrows_all[0].len();
    let gate_witness_len = 2 * d + 2 + borrow_len;

    let mut all_first_group = Vec::with_capacity(num_gates * gate_witness_len);
    let mut final_accs = Vec::with_capacity(num_gates);
    let mut ks_tables_per_gate = Vec::with_capacity(num_gates);
    for (pw, bt) in prepared_gates.into_iter().zip(pre_borrows_all) {
        if bt.len() != borrow_len {
            return Err(error("inconsistent Role-0 borrow count across gates"));
        }
        all_first_group.extend(pw.co_tables);
        all_first_group.push(pw.ac0_table);
        all_first_group.extend(bt);
        final_accs.push(pp.coefficients.normalize_values(pw.final_acc));
        ks_tables_per_gate.push(pw.ks_tables);
    }

    let (all_commits, all_states_owned) =
        if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
            let mut all_first_layouts = Vec::with_capacity(num_gates * gate_witness_len);
            for _ in 0..num_gates {
                all_first_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
                all_first_layouts.push(full_padded.clone());
                all_first_layouts.push(full_padded.clone());
                all_first_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
            }
            pp.coefficients
                .commit_group_with_layouts_owned(all_first_group, &all_first_layouts, rng)
                .map_err(convert)?
        } else {
            pp.coefficients
                .commit_group(&all_first_group, rng)
                .map_err(convert)?
        };

    let mut gate_co_commits = Vec::with_capacity(num_gates);
    let mut gate_ac0_commits = Vec::with_capacity(num_gates);
    let mut gate_borrow_commits = Vec::with_capacity(num_gates);
    for chunk in all_commits.chunks_exact(gate_witness_len) {
        gate_co_commits.push(chunk[..2 * d + 1].to_vec());
        gate_ac0_commits.push(chunk[2 * d + 1].clone());
        gate_borrow_commits.push(chunk[2 * d + 2..].to_vec());
    }

    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(
        b"HasteBoots Fused Batched Virtual-CMux Role-0 v16",
        &(
            PROTOCOL_VERSION_GKR_VIRTUAL,
            num_gates as u64,
            EF::D,
            &expected,
            contexts::<F, H, P>(pp)?,
            &normalized_stmts,
            &gate_co_commits,
            &gate_ac0_commits,
            &gate_borrow_commits,
            &final_accs,
        ),
    );
    let key = setup.br_oracles(pp.key).map_err(convert)?;
    let log_n = cfg.n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let eval_num_vars = pp.evaluations.num_vars();
    let poly_len = cfg.n;
    let active_len = cfg.n * cfg.lwe;
    let ntt_batch = poly_len * 32;
    let table_len = (1usize << eval_num_vars) * width;
    let half_len = table_len / 2;
    stats.preparation += timer.elapsed();

    // 1. 3-Challenge Shared-Key Folded Hadamard (`1` fold for K=1, `3` folds for K>=2 — `5.3x` faster at K=16!).
    let t_had = Instant::now();
    let tau_powers = build_role0_fold_tau_powers(&mut trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let had_shape = shape(eval_num_vars, width, 2 * d);

    let gate_co_tables: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            (0..2 * d + 1)
                .map(|i| P::table(&all_states_owned[base + i]))
                .collect()
        })
        .collect();

    let mut had_checks = Vec::with_capacity(num_folds);
    let mut had_queries = Vec::with_capacity(num_folds);
    let mut had_key_values: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_folds); 2 * d];

    for c in 0..num_folds {
        let tp = &tau_powers[c];
        let folded_ev: Vec<PackedTable<F>> = (0..2 * d + 1)
            .into_par_iter()
            .map(|idx| {
                let mut v = vec![F::zero(); table_len];
                if idx < 2 * d && active_len <= half_len {
                    v[..active_len]
                        .par_chunks_mut(4096)
                        .enumerate()
                        .for_each(|(ci, dst)| {
                            let off = ci * 4096;
                            for g in 0..num_gates {
                                let scale = tp[g];
                                let src = &gate_co_tables[g][idx].values()[off..off + dst.len()];
                                F::add_scaled_slice(dst, src, scale);
                            }
                        });
                    v[..active_len]
                        .par_chunks_mut(ntt_batch)
                        .try_for_each(|batch| {
                            let native = F::get_ntt_table(log_n).map_err(convert)?;
                            for poly in batch.chunks_exact_mut(poly_len) {
                                native.transform_slice(poly);
                            }
                            Ok::<(), Error>(())
                        })?;
                    v.copy_within(0..active_len, half_len);
                } else if active_len <= half_len {
                    let (lo_half, hi_half) = v.split_at_mut(half_len);
                    let (r0, r1) = rayon::join(
                        || {
                            lo_half[..active_len]
                                .par_chunks_mut(4096)
                                .enumerate()
                                .for_each(|(ci, dst)| {
                                    let off = ci * 4096;
                                    for g in 0..num_gates {
                                        let scale = tp[g];
                                        let src =
                                            &gate_co_tables[g][idx].values()[off..off + dst.len()];
                                        for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                            *o += scale * s;
                                        }
                                    }
                                });
                            lo_half[..active_len]
                                .par_chunks_mut(ntt_batch)
                                .try_for_each(|batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                        || {
                            hi_half[..active_len]
                                .par_chunks_mut(4096)
                                .enumerate()
                                .for_each(|(ci, dst)| {
                                    let off = half_len + ci * 4096;
                                    for g in 0..num_gates {
                                        let scale = tp[g];
                                        let src =
                                            &gate_co_tables[g][idx].values()[off..off + dst.len()];
                                        for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                            *o += scale * s;
                                        }
                                    }
                                });
                            hi_half[..active_len]
                                .par_chunks_mut(ntt_batch)
                                .try_for_each(|batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                    );
                    r0?;
                    r1?;
                } else {
                    for g in 0..num_gates {
                        let scale = tp[g];
                        let src = gate_co_tables[g][idx].values();
                        for (o, &s) in v.iter_mut().zip(src.iter()) {
                            *o += scale * s;
                        }
                    }
                    v.par_chunks_mut(ntt_batch).try_for_each(|batch| {
                        let native = F::get_ntt_table(log_n).map_err(convert)?;
                        for poly in batch.chunks_exact_mut(poly_len) {
                            native.transform_slice(poly);
                        }
                        Ok::<(), Error>(())
                    })?;
                }
                PackedTable::new(eval_num_vars, width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;

        let eval_factors: Vec<&PackedTable<F>> = (0..2 * d)
            .flat_map(|i| [&folded_ev[i], key[i].table()])
            .chain(std::iter::once(&folded_ev[2 * d]))
            .collect();
        let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
            &mut trans,
            &had_shape,
            &eval_factors,
        )
        .map_err(convert)?;
        for i in 0..2 * d {
            had_key_values[i].push(pp.key.normalize_values(terminals[2 * i + 1].clone()));
        }
        had_checks.push(zero);
        had_queries.push(subclaim.query);
    }

    let had_plans: Vec<VirtualNttQueryPlan<F>> = had_queries
        .iter()
        .map(|q| VirtualNttQueryPlan::new(poly_len, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let flat_co_pairs: Vec<(usize, usize, &PackedTable<F>)> = (0..num_gates)
        .flat_map(|g| (0..2 * d + 1).map(move |i| (g, i)))
        .map(|(g, i)| (g, i, gate_co_tables[g][i]))
        .collect();
    let flat_co_evals: Vec<Vec<Vec<F>>> = flat_co_pairs
        .par_iter()
        .map(|&(_, _, t)| {
            had_plans
                .iter()
                .map(|pl| pl.evaluate(t).map_err(convert))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut gate_coeff_ntt_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_gates);
    for gate_chunk in flat_co_evals.chunks_exact(2 * d + 1) {
        gate_coeff_ntt_values.push(
            gate_chunk
                .iter()
                .map(|it| {
                    it.iter()
                        .map(|v| pp.coefficients.normalize_values(v.clone()))
                        .collect()
                })
                .collect(),
        );
    }
    trans.append_message(
        b"HasteBoots fused Role-0 shared-key hadamard evals v16",
        &(&had_key_values, &gate_coeff_ntt_values),
    );
    let fused_hadamard = final_stage::SharedKeyFoldedRelationProof {
        checks: had_checks,
        key_values: had_key_values.clone(),
        gate_coeff_ntt_values: gate_coeff_ntt_values.clone(),
    };
    stats.hadamard += t_had.elapsed();

    // 2. Cross-Gate Fused `(21 + ceil(log2(K)))`-layer Role-0 Multiplicative-GKR!
    let t_dec = Instant::now();
    let all_co_oracles: Vec<Vec<CanonicalProverOracle<'_, F, H, P>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            oracles::<F, H, P>(
                pp.coefficients,
                &gate_co_commits[g],
                &all_states_owned[base..base + 2 * d + 1],
            )
        })
        .collect();
    let all_ac0_oracles: Vec<CanonicalProverOracle<'_, F, H, P>> = (0..num_gates)
        .map(|g| {
            let idx = g * gate_witness_len + 2 * d + 1;
            CanonicalProverOracle {
                parameters: pp.accumulators[0],
                commitment: &gate_ac0_commits[g],
                state: &all_states_owned[idx],
            }
        })
        .collect();
    let digits_a_per_gate: Vec<Vec<&CanonicalProverOracle<'_, F, H, P>>> = all_co_oracles
        .iter()
        .map(|co| co[..d].iter().collect())
        .collect();
    let digits_b_per_gate: Vec<Vec<&CanonicalProverOracle<'_, F, H, P>>> = all_co_oracles
        .iter()
        .map(|co| co[d..2 * d].iter().collect())
        .collect();
    let borrow_tables_per_gate: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len + 2 * d + 2;
            (0..borrow_len)
                .map(|b| P::table(&all_states_owned[base + b]))
                .collect()
        })
        .collect();
    let (fused_decomposition, shared_gkr_query) =
        decomp::canonical::gkr::prove_batch_pair_virtual_fused_round_outer_deferred::<F, EF, H, P, R>(
            &mut trans,
            &decomp_cfg,
            pp.coefficients,
            cfg.n,
            &digits_a_per_gate,
            &digits_b_per_gate,
            gate_borrow_commits,
            &borrow_tables_per_gate,
            &mut stats.canonical_lookup,
            rng,
        )
        .map_err(convert)?;
    stats.decomposition += t_dec.elapsed();

    // 3. Per-gate Virtual-CMux Accumulator (`16` vectors/gate) & Coefficient-Domain Monomial (`2` NTTs/gate)!
    let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
    let mut accumulators_per_gate = Vec::with_capacity(num_gates);
    let mut monomials_per_gate = Vec::with_capacity(num_gates);
    let mut per_gate_acc_mono_stages: Vec<DeferredStageClaim<F>> = Vec::new();
    let has_lift = role0_layout_pair.is_some();

    for g in 0..num_gates {
        let s_borrowed = normalized_stmts[g].borrowed();
        let (plan, initial) = public_inputs(cfg, &s_borrowed)?;

        let t_acc = Instant::now();
        let (acc_proof, ((ac0_q, ac0_v), (sp_q, sp_v), acc_base_q)) =
            acc::prove_virtual_cmux_deferred::<F, H, P>(
                &mut trans,
                &acc_shape,
                &initial,
                &final_accs[g],
                [&all_ac0_oracles[g], &all_co_oracles[g][2 * d]],
            )
            .map_err(convert)?;
        stats.accumulator += t_acc.elapsed();

        let t_mono = Instant::now();
        let (mono_proof, ((m_ac0_q, m_ac0_v), (m_da_q, m_da_v), (m_db_q, m_db_v))) =
            mono::canonical::prove_virtual_cmux_from_coeff_deferred::<F, H, P>(
                &mut trans,
                &plan,
                pp.monomial,
                &all_ac0_oracles[g],
                &digits_a_per_gate[g],
                &digits_b_per_gate[g],
                radix,
            )
            .map_err(convert)?;
        stats.monomial += t_mono.elapsed();

        let ac0_global = remap_role0_virtual_batch_witness(g, d, borrow_len, 2 * d + 1);
        let sp_global = remap_role0_virtual_batch_witness(g, d, borrow_len, 2 * d);
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: vec![ac0_global],
            queries: ac0_q,
            values_per_table: ac0_v,
            ntt_poly_size: None,
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: vec![sp_global],
            queries: sp_q,
            values_per_table: sp_v,
            ntt_poly_size: None,
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: vec![ac0_global],
            queries: m_ac0_q,
            values_per_table: m_ac0_v,
            ntt_poly_size: Some(cfg.n),
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: (0..d)
                .map(|j| remap_role0_virtual_batch_witness(g, d, borrow_len, j))
                .collect(),
            queries: m_da_q,
            values_per_table: m_da_v,
            ntt_poly_size: Some(cfg.n),
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: (d..2 * d)
                .map(|j| remap_role0_virtual_batch_witness(g, d, borrow_len, j))
                .collect(),
            queries: m_db_q,
            values_per_table: m_db_v,
            ntt_poly_size: Some(cfg.n),
        });
        if !has_lift {
            use algebra::matrix_weighted::{Matrix, MatrixPair};
            let id = Matrix::identity(width).map_err(convert)?;
            let neg_id =
                Matrix::new(width, id.values().iter().map(|v: &F| -*v).collect()).map_err(convert)?;
            let mut q_diff = acc_base_q;
            *q_diff.last_mut().unwrap() = MatrixPair {
                zero: id,
                one: neg_id,
            };
            per_gate_acc_mono_stages.push(DeferredStageClaim {
                table_indices: (0..2 * d)
                    .map(|j| remap_role0_virtual_batch_witness(g, d, borrow_len, j))
                    .collect(),
                queries: vec![q_diff],
                values_per_table: vec![vec![vec![F::zero(); width]]; 2 * d],
                ntt_poly_size: None,
            });
        }

        accumulators_per_gate.push(acc_proof);
        monomials_per_gate.push(mono_proof);
    }
    drop((digits_a_per_gate, digits_b_per_gate));
    drop((all_co_oracles, all_ac0_oracles, gate_co_tables));

    // 4. Assemble global Role-0 stage claims (1 fused Hadamard coeff stage + 1 shared `br_key` stage
    //    + 1 fused GKR stage + per-gate acc/mono stages) and run ONE `role0_opening`!
    let t_open = Instant::now();
    let key_base = num_gates * gate_witness_len;
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> =
        Vec::with_capacity(3 + per_gate_acc_mono_stages.len());

    let mut had_co_indices = Vec::with_capacity(num_gates * (2 * d + 1));
    let mut had_co_vals = Vec::with_capacity(num_gates * (2 * d + 1));
    for g in 0..num_gates {
        for i in 0..2 * d + 1 {
            had_co_indices.push(remap_role0_virtual_batch_witness(g, d, borrow_len, i));
            had_co_vals.push(gate_coeff_ntt_values[g][i].clone());
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: had_co_indices,
        queries: had_queries.clone(),
        values_per_table: had_co_vals,
        ntt_poly_size: Some(cfg.n),
    });
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + 2 * d).collect(),
        queries: had_queries,
        values_per_table: had_key_values,
        ntt_poly_size: None,
    });

    let mut gkr_indices = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    let mut gkr_vals = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    for g in 0..num_gates {
        for j in 0..2 * d {
            gkr_indices.push(remap_role0_virtual_batch_witness(g, d, borrow_len, j));
            gkr_vals.push(vec![fused_decomposition.per_gate_evals[g][j].clone()]);
        }
        for b in 0..borrow_len {
            gkr_indices.push(remap_role0_virtual_batch_witness(
                g,
                d,
                borrow_len,
                2 * d + 2 + b,
            ));
            gkr_vals.push(vec![fused_decomposition.per_gate_evals[g][2 * d + b].clone()]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: vec![shared_gkr_query],
        values_per_table: gkr_vals,
        ntt_poly_size: None,
    });
    all_stage_claims.extend(per_gate_acc_mono_stages);

    let total_role0_tables = key_base + 2 * d;
    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(total_role0_tables);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(total_role0_tables);
    for (c, st) in all_commits.iter().zip(&all_states_owned) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &key {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }
    let role0_opening = if let Some((ref full_padded, ref half_dup)) = role0_layout_pair {
        let mut all_layouts = Vec::with_capacity(total_role0_tables);
        for _ in 0..num_gates {
            all_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            all_layouts.push(full_padded.clone());
            all_layouts.push(full_padded.clone());
            all_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        all_layouts.extend((0..2 * d).map(|_| full_padded.clone()));
        pp.coefficients
            .open_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_states,
                &all_stage_claims,
                &all_layouts,
            )
            .map_err(convert)?
    } else {
        pp.coefficients
            .open_deferred_multi_root(&mut trans, &all_roots, &all_states, &all_stage_claims)
            .map_err(convert)?
    };
    stats.role0_opening += t_open.elapsed();

    drop(all_states);
    drop(all_roots);
    drop(key);
    P::drop_states(all_states_owned);

    // 5. Fused `K`-Gate Virtual-Input Role-2 Key-Switch!
    let t_ks = Instant::now();
    let acc_refs: Vec<&[F]> = final_accs.iter().map(Vec::as_slice).collect();
    let out_as: Vec<&[F]> = normalized_stmts
        .iter()
        .map(|ns| ns.output_a.as_slice())
        .collect();
    let out_bs: Vec<F> = normalized_stmts.iter().map(|ns| ns.output_b).collect();
    let key_switches = final_stage::gkr::prove_batch_virtual_fused::<F, EF, H, P, R>(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &acc_refs,
        &out_as,
        &out_bs,
        &ks_tables_per_gate,
        rng,
    )
    .map_err(convert)?;
    stats.key_switch += t_ks.elapsed();

    Ok(BatchedVirtualGkrPayload {
        protocol_version: PROTOCOL_VERSION_GKR_VIRTUAL,
        coefficients_per_gate: gate_co_commits,
        input_accumulators_per_gate: gate_ac0_commits,
        final_accumulators_per_gate: final_accs,
        fused_hadamard,
        fused_decomposition,
        accumulators_per_gate,
        monomials_per_gate,
        role0_opening,
        key_switches,
    })
}

pub(super) fn verify_batch_virtual_gkr_inner<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[Statement<'_, F>],
    proof: &BatchedVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use sumcheck::packed_zero;

    if proof.protocol_version != PROTOCOL_VERSION_GKR_VIRTUAL {
        return Err(error("unsupported fused batched v16 PBS protocol version"));
    }
    let num_gates = statements.len();
    if num_gates == 0
        || proof.coefficients_per_gate.len() != num_gates
        || proof.input_accumulators_per_gate.len() != num_gates
        || proof.final_accumulators_per_gate.len() != num_gates
        || proof.accumulators_per_gate.len() != num_gates
        || proof.monomials_per_gate.len() != num_gates
        || proof
            .fused_decomposition
            .borrow_commitments_per_gate
            .len()
            != num_gates
    {
        return Err(error("fused batched v16 PBS gate count mismatch"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let borrow_len = proof.fused_decomposition.borrow_commitments_per_gate[0].len();

    for g in 0..num_gates {
        if proof.coefficients_per_gate[g].len() != 2 * d + 1
            || proof.final_accumulators_per_gate[g].len() != 2 * cfg.n
            || proof.fused_decomposition.borrow_commitments_per_gate[g].len() != borrow_len
        {
            return Err(error("fused batched v16 PBS per-gate commitment or endpoint counts"));
        }
        pp.coefficients
            .validate_values(&proof.final_accumulators_per_gate[g])
            .map_err(convert)?;
    }

    let normalized_stmts: Vec<_> = statements
        .iter()
        .map(|s| statement::<F, H, P>(pp.coefficients, s))
        .collect();
    let mut trans = transcript.unwrap_or_else(Transcript::new_direct);
    trans.append_message(
        b"HasteBoots Fused Batched Virtual-CMux Role-0 v16",
        &(
            PROTOCOL_VERSION_GKR_VIRTUAL,
            num_gates as u64,
            EF::D,
            setup,
            contexts::<F, H, P>(pp)?,
            &normalized_stmts,
            &proof.coefficients_per_gate,
            &proof.input_accumulators_per_gate,
            &proof.fused_decomposition.borrow_commitments_per_gate,
            &proof.final_accumulators_per_gate,
        ),
    );
    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;

    // 1. Verify 3-Challenge Shared-Key Folded Hadamard!
    let tau_powers = build_role0_fold_tau_powers(&mut trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let fh = &proof.fused_hadamard;
    if fh.checks.len() != num_folds
        || fh.key_values.len() != 2 * d
        || fh
            .key_values
            .iter()
            .any(|kv| kv.len() != num_folds || kv.iter().any(|v| v.len() != width))
        || fh.gate_coeff_ntt_values.len() != num_gates
        || fh.gate_coeff_ntt_values.iter().any(|gt| {
            gt.len() != 2 * d + 1
                || gt
                    .iter()
                    .any(|it| it.len() != num_folds || it.iter().any(|v| v.len() != width))
        })
    {
        return Err(error("fused Role-0 hadamard proof shape mismatch"));
    }
    for kv in &fh.key_values {
        for v in kv {
            pp.key.validate_values(v).map_err(convert)?;
        }
    }
    for gt in &fh.gate_coeff_ntt_values {
        for it in gt {
            for v in it {
                pp.coefficients.validate_values(v).map_err(convert)?;
            }
        }
    }

    let had_shape = shape(pp.evaluations.num_vars(), width, 2 * d);
    let mut had_queries = Vec::with_capacity(num_folds);
    for c in 0..num_folds {
        let subclaim = packed_zero::verify(&mut trans, &had_shape, &fh.checks[c]).map_err(convert)?;
        let tp = &tau_powers[c];
        let mut folded_ev_vals = Vec::with_capacity(2 * d + 1);
        for i in 0..2 * d + 1 {
            let mut acc_v = vec![F::zero(); width];
            for g in 0..num_gates {
                let scale = tp[g];
                let gv = &fh.gate_coeff_ntt_values[g][i][c];
                for lane in 0..width {
                    acc_v[lane] += scale * gv[lane];
                }
            }
            folded_ev_vals.push(pp.coefficients.normalize_values(acc_v));
        }
        let mut full_terminals = Vec::with_capacity(4 * d + 1);
        for i in 0..2 * d {
            full_terminals.push(folded_ev_vals[i].clone());
            full_terminals.push(fh.key_values[i][c].clone());
        }
        full_terminals.push(folded_ev_vals[2 * d].clone());
        subclaim
            .check(&had_shape, &full_terminals)
            .map_err(convert)?;
        had_queries.push(subclaim.query);
    }
    trans.append_message(
        b"HasteBoots fused Role-0 shared-key hadamard evals v16",
        &(&fh.key_values, &fh.gate_coeff_ntt_values),
    );

    // 2. Verify Cross-Gate Fused Role-0 Round-Outer Multiplicative-GKR!
    let shared_gkr_query =
        decomp::canonical::gkr::verify_batch_pair_virtual_fused_round_outer_deferred::<F, EF, H, P>(
            &mut trans,
            &decomp_cfg,
            pp.coefficients,
            cfg.n,
            num_gates,
            &proof.fused_decomposition,
        )
        .map_err(convert)?;

    // 3. Verify per-gate Virtual-CMux Accumulator & Monomial!
    let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
    let has_lift = pp.coefficients.lift_logical_rows().is_some();
    let mut per_gate_acc_mono_stages: Vec<DeferredStageClaim<F>> = Vec::new();

    for g in 0..num_gates {
        let s_borrowed = normalized_stmts[g].borrowed();
        let (plan, initial) = public_inputs(cfg, &s_borrowed)?;
        let co = public(pp.coefficients, &proof.coefficients_per_gate[g]);
        let ac0 = CanonicalVerifierOracle {
            parameters: pp.accumulators[0],
            commitment: &proof.input_accumulators_per_gate[g],
        };
        let ((ac0_q, ac0_v), (sp_q, sp_v), acc_base_q) =
            acc::verify_virtual_cmux_deferred::<F, H, P>(
                &mut trans,
                &acc_shape,
                &initial,
                &proof.final_accumulators_per_gate[g],
                [
                    CanonicalVerifierOracle {
                        parameters: ac0.parameters,
                        commitment: ac0.commitment,
                    },
                    CanonicalVerifierOracle {
                        parameters: co[2 * d].parameters,
                        commitment: co[2 * d].commitment,
                    },
                ],
                &proof.accumulators_per_gate[g],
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
        let ((m_ac0_q, m_ac0_v), (m_da_q, m_da_v), (m_db_q, m_db_v)) =
            mono::canonical::verify_virtual_cmux_deferred::<F, H, P>(
                &mut trans,
                &plan,
                pp.monomial,
                &ac0,
                &d0_pub,
                &d1_pub,
                radix,
                &proof.monomials_per_gate[g],
            )
            .map_err(convert)?;

        let ac0_global = remap_role0_virtual_batch_witness(g, d, borrow_len, 2 * d + 1);
        let sp_global = remap_role0_virtual_batch_witness(g, d, borrow_len, 2 * d);
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: vec![ac0_global],
            queries: ac0_q,
            values_per_table: ac0_v,
            ntt_poly_size: None,
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: vec![sp_global],
            queries: sp_q,
            values_per_table: sp_v,
            ntt_poly_size: None,
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: vec![ac0_global],
            queries: m_ac0_q,
            values_per_table: m_ac0_v,
            ntt_poly_size: Some(cfg.n),
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: (0..d)
                .map(|j| remap_role0_virtual_batch_witness(g, d, borrow_len, j))
                .collect(),
            queries: m_da_q,
            values_per_table: m_da_v,
            ntt_poly_size: Some(cfg.n),
        });
        per_gate_acc_mono_stages.push(DeferredStageClaim {
            table_indices: (d..2 * d)
                .map(|j| remap_role0_virtual_batch_witness(g, d, borrow_len, j))
                .collect(),
            queries: m_db_q,
            values_per_table: m_db_v,
            ntt_poly_size: Some(cfg.n),
        });
        if !has_lift {
            use algebra::matrix_weighted::{Matrix, MatrixPair};
            let id = Matrix::identity(width).map_err(convert)?;
            let neg_id =
                Matrix::new(width, id.values().iter().map(|v: &F| -*v).collect()).map_err(convert)?;
            let mut q_diff = acc_base_q;
            *q_diff.last_mut().unwrap() = MatrixPair {
                zero: id,
                one: neg_id,
            };
            per_gate_acc_mono_stages.push(DeferredStageClaim {
                table_indices: (0..2 * d)
                    .map(|j| remap_role0_virtual_batch_witness(g, d, borrow_len, j))
                    .collect(),
                queries: vec![q_diff],
                values_per_table: vec![vec![vec![F::zero(); width]]; 2 * d],
                ntt_poly_size: None,
            });
        }
    }

    // 4. Verify single `role0_opening`!
    let gate_witness_len = 2 * d + 2 + borrow_len;
    let key_base = num_gates * gate_witness_len;
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> =
        Vec::with_capacity(3 + per_gate_acc_mono_stages.len());

    let mut had_co_indices = Vec::with_capacity(num_gates * (2 * d + 1));
    let mut had_co_vals = Vec::with_capacity(num_gates * (2 * d + 1));
    for g in 0..num_gates {
        for i in 0..2 * d + 1 {
            had_co_indices.push(remap_role0_virtual_batch_witness(g, d, borrow_len, i));
            had_co_vals.push(fh.gate_coeff_ntt_values[g][i].clone());
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: had_co_indices,
        queries: had_queries.clone(),
        values_per_table: had_co_vals,
        ntt_poly_size: Some(cfg.n),
    });
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + 2 * d).collect(),
        queries: had_queries,
        values_per_table: fh.key_values.clone(),
        ntt_poly_size: None,
    });

    let mut gkr_indices = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    let mut gkr_vals = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    for g in 0..num_gates {
        for j in 0..2 * d {
            gkr_indices.push(remap_role0_virtual_batch_witness(g, d, borrow_len, j));
            gkr_vals.push(vec![proof.fused_decomposition.per_gate_evals[g][j].clone()]);
        }
        for b in 0..borrow_len {
            gkr_indices.push(remap_role0_virtual_batch_witness(
                g,
                d,
                borrow_len,
                2 * d + 2 + b,
            ));
            gkr_vals.push(vec![
                proof.fused_decomposition.per_gate_evals[g][2 * d + b].clone(),
            ]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: vec![shared_gkr_query],
        values_per_table: gkr_vals,
        ntt_poly_size: None,
    });
    all_stage_claims.extend(per_gate_acc_mono_stages);

    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(key_base + 2 * d);
    for g in 0..num_gates {
        all_roots.extend(proof.coefficients_per_gate[g].iter());
        all_roots.push(&proof.input_accumulators_per_gate[g]);
        all_roots.extend(
            proof.fused_decomposition.borrow_commitments_per_gate[g].iter(),
        );
    }
    all_roots.extend(key.iter().map(|k| k.commitment));

    if let Some(num_rows) = pp.coefficients.lift_logical_rows() {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        let mut all_layouts = Vec::with_capacity(key_base + 2 * d);
        for _ in 0..num_gates {
            all_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            all_layouts.push(full_padded.clone());
            all_layouts.push(full_padded.clone());
            all_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        all_layouts.extend((0..2 * d).map(|_| full_padded.clone()));
        pp.coefficients
            .verify_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_stage_claims,
                &all_layouts,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    } else {
        pp.coefficients
            .verify_deferred_multi_root(
                &mut trans,
                &all_roots,
                &all_stage_claims,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    }

    // 5. Verify Fused `K`-Gate Virtual-Input Role-2 Key-Switch!
    let acc_refs: Vec<&[F]> = proof
        .final_accumulators_per_gate
        .iter()
        .map(Vec::as_slice)
        .collect();
    let out_as: Vec<&[F]> = normalized_stmts
        .iter()
        .map(|ns| ns.output_a.as_slice())
        .collect();
    let out_bs: Vec<F> = normalized_stmts.iter().map(|ns| ns.output_b).collect();
    final_stage::gkr::verify_batch_virtual_fused::<F, EF, H, P>(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &acc_refs,
        &out_as,
        &out_bs,
        &proof.key_switches,
    )
    .map_err(convert)
}


/// Protocol version 17: Auditorus-inspired Prefix-Sum Virtual Accumulator (`gt(ι_s, i')`) +
/// Cross-Gate Fused Monomial ZeroCheck + Zero `ac[0]` Commitment (`19 * K` Role-0 tables =
/// `60 * K` physical rows at `lift_vars = 3`, CONSTANT 7 `BatchFold` stages for ANY `K >= 1`).
pub const PROTOCOL_VERSION_GKR_PREFIX: u32 = 17;

/// Pre-extracted Protocol-17 witness for one gate: ONLY `co[0..2d+1]` (`17` Role-0 tables),
/// `final_acc`, and Role-2 `ks_tables` — ZERO `ac[0..4]` and ZERO `in[0..2]` extraction!
pub(super) struct PreparedPrefixWitness<F: Field> {
    pub co_tables: Vec<PackedTable<F>>,
    pub final_acc: Vec<F>,
    pub ks_coefficients: Vec<PackedTable<F>>,
}

pub(super) fn prepare_prefix_witness<F: NTTField>(
    cfg: &Config,
    width: usize,
    trace: &PBSTrace<F>,
) -> Result<PreparedPrefixWitness<F>, Error> {
    let extract_br = || -> Result<(Vec<PackedTable<F>>, Vec<F>), Error> {
        let shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
        let active = cfg.n * cfg.lwe;
        let half = cfg.n * shape.padded_rounds();
        let vars = (2 * half / width).ilog2() as usize;
        let pair = |a: &[F], b: &[F]| -> Result<PackedTable<F>, Error> {
            if (a.len() != active && a.len() != half) || (b.len() != active && b.len() != half) {
                return Err(error("native active/padded source length"));
            }
            let mut v = vec![F::zero(); 2 * half];
            v[..active].copy_from_slice(&a[..active]);
            v[half..half + active].copy_from_slice(&b[..active]);
            PackedTable::new(vars, width, v).map_err(convert)
        };
        let h = &trace.blind_rotation_trace.hadamard_trace;
        let d = cfg
            .decomposition::<F>()?
            .num_digits::<F>()
            .map_err(convert)?;
        if h.num_hadamard != 2 * d || h.vec_hadamard.len() != 2 * d {
            return Err(error("native blind-rotation digit count"));
        }
        let mut co: Vec<PackedTable<F>> = h
            .vec_hadamard
            .par_iter()
            .map(|hv| pair(&hv.bit.poly, &hv.bit.poly))
            .collect::<Result<Vec<_>, _>>()?;
        co.push(pair(&h.sum_prod.poly.0, &h.sum_prod.poly.1)?);
        let a = &trace.blind_rotation_trace.acc_trace;
        if a.final_acc.poly.0.len() != cfg.n || a.final_acc.poly.1.len() != cfg.n {
            return Err(error("native final accumulator length"));
        }
        let final_acc = a
            .final_acc
            .poly
            .0
            .iter()
            .chain(&a.final_acc.poly.1)
            .copied()
            .collect();
        Ok((co, final_acc))
    };
    let (br_res, ks_res) = rayon::join(extract_br, || {
        ks::from_native(width, &trace.key_switching_trace).map_err(convert)
    });
    let (co_tables, final_acc) = br_res?;
    let ks_tables = ks_res?;
    Ok(PreparedPrefixWitness {
        co_tables,
        final_acc,
        ks_coefficients: ks_tables,
    })
}

/// Complete unified `K >= 1` gate `Protocol-17` payload (handles BOTH Single-PBS `K = 1` AND
/// Fused Multi-PBS `K >= 2` with ZERO `ac[0]` commitments, ZERO `VirtualCmuxProof`, and
/// CONSTANT 7 Role-0 `BatchFold` stages independent of `K`!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrefixVirtualGkrPayload<F: Field, EF: Field, O, M> {
    pub protocol_version: u32,
    pub num_gates: u32,
    /// Per-gate Role-0 coefficient commitments `coefficients_per_gate[g][0..2d+1]` (`17 * K`).
    pub coefficients_per_gate: Vec<Vec<Commitment<O>>>,
    /// Per-gate public handoff `final_accumulator` (`2 * N` scalars per gate).
    pub final_accumulators_per_gate: Vec<Vec<F>>,
    /// Shared-Key Folded Hadamard (`1` fold for `K=1`, `3` for `E4`, `6` for `E6`).
    pub fused_hadamard: final_stage::SharedKeyFoldedRelationProof<F>,
    /// Cross-Gate Fused Role-0 `(21 + ceil(log2 K))`-layer Multiplicative-GKR.
    pub fused_decomposition: decomp::canonical::gkr::FusedBatchVirtualMultProof<F, EF, O>,
    /// Cross-Gate Fused Prefix-Sum Virtual-Accumulator Monomial proof (replaces `ac[0]` + `VirtualCmux`!).
    pub fused_monomial: mono::canonical::FusedPrefixMonomialProof<F>,
    /// Single unified Role-0 opening over CONSTANT 7 `BatchFold` stages (independent of `K`!).
    pub role0_opening: M,
    /// Fused `K`-Gate Virtual-Input Role-2 key-switch proof (`ks_key` opened ONCE).
    pub key_switches: final_stage::BatchedVirtualFusedBackendProof<F, EF, O, M>,
}

#[inline]
fn remap_role0_prefix_batch_witness(
    g: usize,
    d: usize,
    borrow_len: usize,
    local_idx: usize,
) -> usize {
    let gate_witness_len = 2 * d + 1 + borrow_len;
    g * gate_witness_len + local_idx
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prove_prefix_virtual_gkr_prepared<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    statements: &[GeneralPbsStatement<F>],
    prepared_gates: Vec<PreparedPrefixWitness<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<PrefixVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_monomial::canonical::VirtualNttQueryPlan;
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    use sumcheck::packed::challenge_pair;
    use sumcheck::packed_zero;

    let timer = Instant::now();
    let num_gates = statements.len();
    if num_gates == 0 || prepared_gates.len() != num_gates {
        return Err(error("v17 PBS empty or statement/trace count mismatch"));
    }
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
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();
    let c_vars = (cfg.n / width).ilog2() as usize;
    let role0_layout_pair = pp
        .coefficients
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    let normalized_stmts: Vec<GeneralPbsStatement<F>> = statements
        .iter()
        .map(|s| normalize_general_statement::<F, H, P>(pp.coefficients, s))
        .collect();
    let mut plans = Vec::with_capacity(num_gates);
    let mut initials = Vec::with_capacity(num_gates);
    for ns in &normalized_stmts {
        let (plan, initial) = public_inputs_general(cfg, ns)?;
        plans.push(plan);
        initials.push(initial);
    }

    let t_prep = Instant::now();
    let mut all_co_tables: Vec<Vec<PackedTable<F>>> = Vec::with_capacity(num_gates);
    let mut final_accs: Vec<Vec<F>> = Vec::with_capacity(num_gates);
    let mut all_ks_co: Vec<Vec<PackedTable<F>>> = Vec::with_capacity(num_gates);
    for gate in prepared_gates {
        if gate.co_tables.len() != 2 * d + 1 {
            return Err(error("v17 gate Role-0 coefficient table count mismatch"));
        }
        all_co_tables.push(gate.co_tables);
        final_accs.push(pp.coefficients.normalize_values(gate.final_acc));
        all_ks_co.push(gate.ks_coefficients);
    }

    // Precompute borrows for all K gates in parallel.
    let borrow_num_vars = pp.borrows.num_vars();
    let borrows_per_gate: Vec<Vec<PackedTable<F>>> = all_co_tables
        .par_iter()
        .map(|co| {
            decomp::canonical::gkr::precompute_pair_borrow_tables_from_digits::<F>(
                &decomp_cfg,
                borrow_num_vars,
                width,
                [&co[..d], &co[d..2 * d]],
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let borrow_len = borrows_per_gate[0].len();
    let gate_witness_len = 2 * d + 1 + borrow_len;

    // Commit ALL `19 * K` Role-0 witness tables (`co[0..2d+1]` + `borrows`, ZERO `ac[0]`!) in ONE joint tree!
    let mut all_witness_tables: Vec<PackedTable<F>> = Vec::with_capacity(num_gates * gate_witness_len);
    for (co_g, bor_g) in all_co_tables.into_iter().zip(borrows_per_gate.into_iter()) {
        all_witness_tables.extend(co_g);
        all_witness_tables.extend(bor_g);
    }
    let (all_commits_owned, all_states_owned) = if let Some((full_padded, half_dup)) = &role0_layout_pair {
        let mut layouts = Vec::with_capacity(all_witness_tables.len());
        for _ in 0..num_gates {
            layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            layouts.push(full_padded.clone());
            layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        pp.coefficients
            .commit_group_with_layouts_owned(all_witness_tables, &layouts, rng)
            .map_err(convert)?
    } else {
        pp.coefficients
            .commit_group(&all_witness_tables, rng)
            .map_err(convert)?
    };
    stats.preparation += t_prep.elapsed();

    let mut gate_co_commits: Vec<Vec<Commitment<H::Output>>> = Vec::with_capacity(num_gates);
    let mut gate_borrow_commits: Vec<Vec<Commitment<H::Output>>> = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let base = g * gate_witness_len;
        gate_co_commits.push(all_commits_owned[base..base + 2 * d + 1].to_vec());
        gate_borrow_commits.push(
            all_commits_owned[base + 2 * d + 1..base + gate_witness_len].to_vec(),
        );
    }

    let mut trans = transcript.unwrap_or_else(Transcript::new);
    trans.append_message(
        b"HasteBoots v17 prefix-acc fused multi-pbs v1",
        &(
            PROTOCOL_VERSION_GKR_PREFIX,
            num_gates as u32,
            EF::D as u64,
            &expected,
            contexts::<F, H, P>(pp)?,
            &normalized_stmts,
            &gate_co_commits,
            &gate_borrow_commits,
            &final_accs,
        ),
    );

    let key = setup.br_oracles(pp.key).map_err(convert)?;

    // 1. Shared-Key Folded Hadamard (`1` fold for `K=1`, `3` for `E4`, `6` for `E6`)!
    let t_had = Instant::now();
    let tau_powers = build_role0_fold_tau_powers(&mut trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let eval_num_vars = pp.evaluations.num_vars();
    let had_shape = shape(eval_num_vars, width, 2 * d);
    let poly_len = cfg.n;
    let log_n = poly_len.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let table_len = (1usize << eval_num_vars) * width;
    let half_len = table_len / 2;
    let active_len = cfg.lwe * poly_len;
    let ntt_batch = (16 * poly_len).min(active_len).max(poly_len);

    let gate_co_tables: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            (0..2 * d + 1)
                .map(|i| P::table(&all_states_owned[base + i]))
                .collect()
        })
        .collect();

    let mut had_checks = Vec::with_capacity(num_folds);
    let mut had_queries = Vec::with_capacity(num_folds);
    let mut had_key_values: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_folds); 2 * d];

    for c in 0..num_folds {
        let tp = &tau_powers[c];
        let folded_ev: Vec<PackedTable<F>> = (0..2 * d + 1)
            .map(|idx| -> Result<PackedTable<F>, Error> {
                let mut v = vec![F::zero(); table_len];
                if idx < 2 * d {
                    v[..active_len]
                        .par_chunks_mut(4096)
                        .enumerate()
                        .for_each(|(ci, dst)| {
                            let off = ci * 4096;
                            for g in 0..num_gates {
                                let scale = tp[g];
                                let src = &gate_co_tables[g][idx].values()[off..off + dst.len()];
                                F::add_scaled_slice(dst, src, scale);
                            }
                        });
                    v[..active_len]
                        .par_chunks_mut(ntt_batch)
                        .try_for_each(|batch| {
                            let native = F::get_ntt_table(log_n).map_err(convert)?;
                            for poly in batch.chunks_exact_mut(poly_len) {
                                native.transform_slice(poly);
                            }
                            Ok::<(), Error>(())
                        })?;
                    let (lo, hi) = v.split_at_mut(half_len);
                    hi[..active_len].copy_from_slice(&lo[..active_len]);
                } else {
                    let (lo_half, hi_half) = v.split_at_mut(half_len);
                    let (r0, r1) = rayon::join(
                        || {
                            lo_half[..active_len]
                                .par_chunks_mut(4096)
                                .enumerate()
                                .for_each(|(ci, dst)| {
                                    let off = ci * 4096;
                                    for g in 0..num_gates {
                                        let scale = tp[g];
                                        let src =
                                            &gate_co_tables[g][idx].values()[off..off + dst.len()];
                                        for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                            *o += scale * s;
                                        }
                                    }
                                });
                            lo_half[..active_len]
                                .par_chunks_mut(ntt_batch)
                                .try_for_each(|batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                        || {
                            hi_half[..active_len]
                                .par_chunks_mut(4096)
                                .enumerate()
                                .for_each(|(ci, dst)| {
                                    let off = half_len + ci * 4096;
                                    for g in 0..num_gates {
                                        let scale = tp[g];
                                        let src =
                                            &gate_co_tables[g][idx].values()[off..off + dst.len()];
                                        for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                            *o += scale * s;
                                        }
                                    }
                                });
                            hi_half[..active_len]
                                .par_chunks_mut(ntt_batch)
                                .try_for_each(|batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                    );
                    r0?;
                    r1?;
                }
                PackedTable::new(eval_num_vars, width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;

        let eval_factors: Vec<&PackedTable<F>> = (0..2 * d)
            .flat_map(|i| [&folded_ev[i], key[i].table()])
            .chain(std::iter::once(&folded_ev[2 * d]))
            .collect();
        let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
            &mut trans,
            &had_shape,
            &eval_factors,
        )
        .map_err(convert)?;
        for i in 0..2 * d {
            had_key_values[i].push(pp.key.normalize_values(terminals[2 * i + 1].clone()));
        }
        had_checks.push(zero);
        had_queries.push(subclaim.query);
    }

    let had_plans: Vec<VirtualNttQueryPlan<F>> = had_queries
        .iter()
        .map(|q| VirtualNttQueryPlan::new(poly_len, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let flat_co_pairs: Vec<&PackedTable<F>> = gate_co_tables
        .iter()
        .flat_map(|gt| gt.iter().copied())
        .collect();
    let flat_co_evals: Vec<Vec<Vec<F>>> = flat_co_pairs
        .par_iter()
        .map(|&t| {
            had_plans
                .iter()
                .map(|pl| pl.evaluate(t).map_err(convert))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut gate_coeff_ntt_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_gates);
    for gate_chunk in flat_co_evals.chunks_exact(2 * d + 1) {
        gate_coeff_ntt_values.push(
            gate_chunk
                .iter()
                .map(|it| {
                    it.iter()
                        .map(|v| pp.coefficients.normalize_values(v.clone()))
                        .collect()
                })
                .collect(),
        );
    }
    trans.append_message(
        b"HasteBoots v17 fused Role-0 shared-key hadamard evals",
        &(&had_key_values, &gate_coeff_ntt_values),
    );
    let fused_hadamard = final_stage::SharedKeyFoldedRelationProof {
        checks: had_checks,
        key_values: had_key_values.clone(),
        gate_coeff_ntt_values: gate_coeff_ntt_values.clone(),
    };
    stats.hadamard += t_had.elapsed();

    // 2. Cross-Gate Fused Role-0 Multiplicative-GKR!
    let t_dec = Instant::now();
    let all_co_oracles: Vec<Vec<CanonicalProverOracle<'_, F, H, P>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len;
            oracles::<F, H, P>(
                pp.coefficients,
                &gate_co_commits[g],
                &all_states_owned[base..base + 2 * d + 1],
            )
        })
        .collect();
    let digits_a_per_gate: Vec<Vec<&CanonicalProverOracle<'_, F, H, P>>> = all_co_oracles
        .iter()
        .map(|co| co[..d].iter().collect())
        .collect();
    let digits_b_per_gate: Vec<Vec<&CanonicalProverOracle<'_, F, H, P>>> = all_co_oracles
        .iter()
        .map(|co| co[d..2 * d].iter().collect())
        .collect();
    let borrow_tables_per_gate: Vec<Vec<&PackedTable<F>>> = (0..num_gates)
        .map(|g| {
            let base = g * gate_witness_len + 2 * d + 1;
            (0..borrow_len)
                .map(|b| P::table(&all_states_owned[base + b]))
                .collect()
        })
        .collect();
    let (fused_decomposition, shared_gkr_query) =
        decomp::canonical::gkr::prove_batch_pair_virtual_fused_round_outer_deferred::<F, EF, H, P, R>(
            &mut trans,
            &decomp_cfg,
            pp.coefficients,
            cfg.n,
            &digits_a_per_gate,
            &digits_b_per_gate,
            gate_borrow_commits,
            &borrow_tables_per_gate,
            &mut stats.canonical_lookup,
            rng,
        )
        .map_err(convert)?;
    stats.decomposition += t_dec.elapsed();
    drop(digits_a_per_gate);
    drop(digits_b_per_gate);
    drop(all_co_oracles);

    // 3. Cross-Gate Fused Prefix-Sum Virtual-Accumulator Monomial Proof (ZERO `ac[0]`, ZERO `VirtualCmux`!)
    let t_mono = Instant::now();
    let init_refs: Vec<&[F]> = initials.iter().map(Vec::as_slice).collect();
    let (fused_monomial, gt_queries, q_h0, q_h1) =
        mono::canonical::prove_prefix_monomial_batch::<F, H, P>(
            &mut trans,
            &plans,
            &init_refs,
            pp.monomial,
            &gate_co_tables,
            d,
            radix,
        )
        .map_err(convert)?;
    stats.monomial += t_mono.elapsed();
    drop(gate_co_tables);

    // 4. Shared Final-Accumulator Sum Check (`sum_{j < 2^r} co[2d][g, j] == final_acc[g] - init[g]`,
    //    0 extra proof bytes — verifier computes exact target from `final_accs` and `initials`!)
    let q_fin_poly: Vec<MatrixPair<F>> = (0..c_vars)
        .map(|_| {
            challenge_pair(&trans.get_vec_challenge(b"HasteBoots v17 final_acc poly q", width))
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let q_fin_half =
        challenge_pair(&trans.get_vec_challenge(b"HasteBoots v17 final_acc half q", width))
            .map_err(convert)?;
    let q_fin_sum =
        mono::canonical::sum_all_rounds_query(cfg.n, padded_rounds, width, &q_fin_poly, &q_fin_half)
            .map_err(convert)?;
    let mut fin_small_q = q_fin_poly.clone();
    fin_small_q.push(q_fin_half);
    let fin_expected_per_gate: Vec<Vec<Vec<F>>> = (0..num_gates)
        .map(|g| -> Result<Vec<Vec<F>>, Error> {
            let diff: Vec<F> = final_accs[g]
                .iter()
                .zip(&initials[g])
                .map(|(&f, &i)| f - i)
                .collect();
            let v = PackedTable::new(c_vars + 1, width, diff)
                .map_err(convert)?
                .evaluate(&fin_small_q)
                .map_err(convert)?;
            Ok(vec![pp.coefficients.normalize_values(v)])
        })
        .collect::<Result<Vec<_>, _>>()?;

    // 5. Assemble CONSTANT 7 Role-0 `BatchFold` stages (independent of `K`!) and run ONE `role0_opening`!
    let t_open = Instant::now();
    let key_base = num_gates * gate_witness_len;
    let has_lift = role0_layout_pair.is_some();
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::with_capacity(8);

    // Stage 1: Hadamard Virtual-NTT on `co[0..2d+1]`
    let mut had_co_indices = Vec::with_capacity(num_gates * (2 * d + 1));
    let mut had_co_vals = Vec::with_capacity(num_gates * (2 * d + 1));
    for g in 0..num_gates {
        for i in 0..2 * d + 1 {
            had_co_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, i));
            had_co_vals.push(gate_coeff_ntt_values[g][i].clone());
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: had_co_indices,
        queries: had_queries.clone(),
        values_per_table: had_co_vals,
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 2: Shared `br_key[0..2d]`
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + 2 * d).collect(),
        queries: had_queries,
        values_per_table: had_key_values,
        ntt_poly_size: None,
    });
    // Stage 3: Fused Role-0 Multiplicative-GKR (`co[0..2d]` + `borrows`)
    let mut gkr_indices = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    let mut gkr_vals = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    for g in 0..num_gates {
        for j in 0..2 * d {
            gkr_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, j));
            gkr_vals.push(vec![fused_decomposition.per_gate_evals[g][j].clone()]);
        }
        for b in 0..borrow_len {
            gkr_indices.push(remap_role0_prefix_batch_witness(
                g,
                d,
                borrow_len,
                2 * d + 1 + b,
            ));
            gkr_vals.push(vec![
                fused_decomposition.per_gate_evals[g][2 * d + b].clone(),
            ]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: vec![shared_gkr_query],
        values_per_table: gkr_vals,
        ntt_poly_size: None,
    });
    // Stage 4: Prefix-Sum Monomial `co[2d]` at `gt_queries` (Virtual-NTT)
    let co2d_indices: Vec<usize> = (0..num_gates)
        .map(|g| remap_role0_prefix_batch_witness(g, d, borrow_len, 2 * d))
        .collect();
    all_stage_claims.push(DeferredStageClaim {
        table_indices: co2d_indices.clone(),
        queries: gt_queries,
        values_per_table: fused_monomial.co2d_gt_ntt_values.clone(),
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 5: Prefix-Sum Monomial `co[0..d]` at `q_h0` (Virtual-NTT)
    let mut da_indices = Vec::with_capacity(num_gates * d);
    let mut da_vals = Vec::with_capacity(num_gates * d);
    for g in 0..num_gates {
        for j in 0..d {
            da_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, j));
            da_vals.push(vec![fused_monomial.digit_a_ntt_values[g][j].clone()]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: da_indices,
        queries: vec![q_h0],
        values_per_table: da_vals,
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 6: Prefix-Sum Monomial `co[d..2d]` at `q_h1` (Virtual-NTT)
    let mut db_indices = Vec::with_capacity(num_gates * d);
    let mut db_vals = Vec::with_capacity(num_gates * d);
    for g in 0..num_gates {
        for j in 0..d {
            db_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, d + j));
            db_vals.push(vec![fused_monomial.digit_b_ntt_values[g][j].clone()]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: db_indices,
        queries: vec![q_h1],
        values_per_table: db_vals,
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 7: Final-Accumulator Sum Check on `co[2d]` (`sum_j co[2d][j] == final_acc - init`)
    all_stage_claims.push(DeferredStageClaim {
        table_indices: co2d_indices,
        queries: vec![q_fin_sum],
        values_per_table: fin_expected_per_gate,
        ntt_poly_size: None,
    });
    // Non-LiftWHIR half-duplication enforcement on `co[0..2d]` (`1` shared stage, 0 proof bytes).
    if !has_lift {
        let id = Matrix::identity(width).map_err(convert)?;
        let neg_id =
            Matrix::new(width, id.values().iter().map(|v: &F| -*v).collect()).map_err(convert)?;
        let mut q_diff: Vec<MatrixPair<F>> = (0..pp.coefficients.num_vars() - 1)
            .map(|_| {
                challenge_pair(&trans.get_vec_challenge(b"HasteBoots v17 half_dup q", width))
                    .map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;
        q_diff.push(MatrixPair {
            zero: id,
            one: neg_id,
        });
        let all_digit_indices: Vec<usize> = (0..num_gates)
            .flat_map(|g| (0..2 * d).map(move |j| remap_role0_prefix_batch_witness(g, d, borrow_len, j)))
            .collect();
        let zero_vals = vec![vec![vec![F::zero(); width]]; all_digit_indices.len()];
        all_stage_claims.push(DeferredStageClaim {
            table_indices: all_digit_indices,
            queries: vec![q_diff],
            values_per_table: zero_vals,
            ntt_poly_size: None,
        });
    }

    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(key_base + 2 * d);
    let mut all_states: Vec<&P::State> = Vec::with_capacity(key_base + 2 * d);
    for (c, st) in all_commits_owned.iter().zip(&all_states_owned) {
        all_roots.push(c);
        all_states.push(st);
    }
    for k in &key {
        all_roots.push(k.commitment);
        all_states.push(k.state);
    }

    let role0_opening = if let Some((full_padded, half_dup)) = &role0_layout_pair {
        let mut all_layouts = Vec::with_capacity(key_base + 2 * d);
        for _ in 0..num_gates {
            all_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            all_layouts.push(full_padded.clone());
            all_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        all_layouts.extend((0..2 * d).map(|_| full_padded.clone()));
        pp.coefficients
            .open_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_states,
                &all_stage_claims,
                &all_layouts,
            )
            .map_err(convert)?
    } else {
        pp.coefficients
            .open_deferred_multi_root(&mut trans, &all_roots, &all_states, &all_stage_claims)
            .map_err(convert)?
    };
    stats.role0_opening += t_open.elapsed();
    drop(all_states);
    drop(all_roots);
    drop(key);
    drop(all_commits_owned);
    P::drop_states(all_states_owned);

    // 6. Fused `K`-Gate Virtual-Input Role-2 Key-Switch!
    let t_ks = Instant::now();
    let acc_refs: Vec<&[F]> = final_accs.iter().map(Vec::as_slice).collect();
    let out_as: Vec<&[F]> = normalized_stmts
        .iter()
        .map(|ns| ns.output_a.as_slice())
        .collect();
    let out_bs: Vec<F> = normalized_stmts.iter().map(|ns| ns.output_b).collect();
    let key_switches = final_stage::gkr::prove_batch_virtual_fused::<F, EF, H, P, R>(
        &mut trans,
        &pp.final_stage,
        setup.switching_key(),
        &acc_refs,
        &out_as,
        &out_bs,
        &all_ks_co,
        rng,
    )
    .map_err(convert)?;
    stats.key_switch += t_ks.elapsed();
    let _ = timer;

    Ok(PrefixVirtualGkrPayload {
        protocol_version: PROTOCOL_VERSION_GKR_PREFIX,
        num_gates: num_gates as u32,
        coefficients_per_gate: gate_co_commits,
        final_accumulators_per_gate: final_accs,
        fused_hadamard,
        fused_decomposition,
        fused_monomial,
        role0_opening,
        key_switches,
    })
}

pub(super) fn verify_prefix_virtual_gkr_inner<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[GeneralPbsStatement<F>],
    proof: &PrefixVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    use sumcheck::packed::challenge_pair;
    use sumcheck::packed_zero;

    if proof.protocol_version != PROTOCOL_VERSION_GKR_PREFIX {
        return Err(error("unsupported v17 protocol version"));
    }
    let num_gates = statements.len();
    if num_gates == 0 || proof.num_gates as usize != num_gates {
        return Err(error("v17 gate count mismatch"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();
    let c_vars = (cfg.n / width).ilog2() as usize;

    if proof.coefficients_per_gate.len() != num_gates
        || proof.final_accumulators_per_gate.len() != num_gates
        || proof.fused_decomposition.borrow_commitments_per_gate.len() != num_gates
        || proof.coefficients_per_gate.iter().any(|c| c.len() != 2 * d + 1)
        || proof
            .final_accumulators_per_gate
            .iter()
            .any(|fa| fa.len() != 2 * cfg.n)
    {
        return Err(error("v17 proof dimensions mismatch"));
    }
    let borrow_len = proof.fused_decomposition.borrow_commitments_per_gate[0].len();
    if proof
        .fused_decomposition
        .borrow_commitments_per_gate
        .iter()
        .any(|bc| bc.len() != borrow_len)
    {
        return Err(error("v17 borrow count mismatch across gates"));
    }
    for fa in &proof.final_accumulators_per_gate {
        pp.coefficients.validate_values(fa).map_err(convert)?;
    }

    let normalized_stmts: Vec<GeneralPbsStatement<F>> = statements
        .iter()
        .map(|s| normalize_general_statement::<F, H, P>(pp.coefficients, s))
        .collect();
    let mut plans = Vec::with_capacity(num_gates);
    let mut initials = Vec::with_capacity(num_gates);
    for ns in &normalized_stmts {
        let (plan, initial) = public_inputs_general(cfg, ns)?;
        plans.push(plan);
        initials.push(initial);
    }

    let mut trans = transcript.unwrap_or_else(Transcript::new);
    trans.append_message(
        b"HasteBoots v17 prefix-acc fused multi-pbs v1",
        &(
            PROTOCOL_VERSION_GKR_PREFIX,
            num_gates as u32,
            EF::D as u64,
            setup,
            contexts::<F, H, P>(pp)?,
            &normalized_stmts,
            &proof.coefficients_per_gate,
            &proof.fused_decomposition.borrow_commitments_per_gate,
            &proof.final_accumulators_per_gate,
        ),
    );
    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;

    // 1. Verify Shared-Key Folded Hadamard!
    let tau_powers = build_role0_fold_tau_powers(&mut trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let fh = &proof.fused_hadamard;
    if fh.checks.len() != num_folds
        || fh.key_values.len() != 2 * d
        || fh
            .key_values
            .iter()
            .any(|kv| kv.len() != num_folds || kv.iter().any(|v| v.len() != width))
        || fh.gate_coeff_ntt_values.len() != num_gates
        || fh.gate_coeff_ntt_values.iter().any(|gt| {
            gt.len() != 2 * d + 1
                || gt
                    .iter()
                    .any(|it| it.len() != num_folds || it.iter().any(|v| v.len() != width))
        })
    {
        return Err(error("v17 fused hadamard shape mismatch"));
    }
    for kv in &fh.key_values {
        for v in kv {
            pp.key.validate_values(v).map_err(convert)?;
        }
    }
    for gt in &fh.gate_coeff_ntt_values {
        for it in gt {
            for v in it {
                pp.coefficients.validate_values(v).map_err(convert)?;
            }
        }
    }
    let had_shape = shape(pp.evaluations.num_vars(), width, 2 * d);
    let mut had_queries = Vec::with_capacity(num_folds);
    for c in 0..num_folds {
        let subclaim = packed_zero::verify(&mut trans, &had_shape, &fh.checks[c]).map_err(convert)?;
        let tp = &tau_powers[c];
        let mut folded_ev_vals = vec![vec![F::zero(); width]; 2 * d + 1];
        for g in 0..num_gates {
            let scale = tp[g];
            for i in 0..2 * d + 1 {
                for lane in 0..width {
                    folded_ev_vals[i][lane] += scale * fh.gate_coeff_ntt_values[g][i][c][lane];
                }
            }
        }
        let mut full_terminals = Vec::with_capacity(4 * d + 1);
        for i in 0..2 * d {
            full_terminals.push(pp.coefficients.normalize_values(folded_ev_vals[i].clone()));
            full_terminals.push(fh.key_values[i][c].clone());
        }
        full_terminals.push(pp.coefficients.normalize_values(folded_ev_vals[2 * d].clone()));
        subclaim
            .check(&had_shape, &full_terminals)
            .map_err(convert)?;
        had_queries.push(subclaim.query);
    }
    trans.append_message(
        b"HasteBoots v17 fused Role-0 shared-key hadamard evals",
        &(&fh.key_values, &fh.gate_coeff_ntt_values),
    );

    // 2. Verify Cross-Gate Fused Role-0 Round-Outer Multiplicative-GKR!
    let shared_gkr_query =
        decomp::canonical::gkr::verify_batch_pair_virtual_fused_round_outer_deferred::<F, EF, H, P>(
            &mut trans,
            &decomp_cfg,
            pp.coefficients,
            cfg.n,
            num_gates,
            &proof.fused_decomposition,
        )
        .map_err(convert)?;

    // 3. Verify Cross-Gate Fused Prefix-Sum Virtual-Accumulator Monomial Proof!
    let init_refs: Vec<&[F]> = initials.iter().map(Vec::as_slice).collect();
    let (gt_queries, q_h0, q_h1) = mono::canonical::verify_prefix_monomial_batch::<F, H, P>(
        &mut trans,
        &plans,
        &init_refs,
        pp.monomial,
        d,
        radix,
        &proof.fused_monomial,
    )
    .map_err(convert)?;

    // 4. Shared Final-Accumulator Sum Check (verifier computes expected target directly)!
    let q_fin_poly: Vec<MatrixPair<F>> = (0..c_vars)
        .map(|_| {
            challenge_pair(&trans.get_vec_challenge(b"HasteBoots v17 final_acc poly q", width))
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let q_fin_half =
        challenge_pair(&trans.get_vec_challenge(b"HasteBoots v17 final_acc half q", width))
            .map_err(convert)?;
    let q_fin_sum =
        mono::canonical::sum_all_rounds_query(cfg.n, padded_rounds, width, &q_fin_poly, &q_fin_half)
            .map_err(convert)?;
    let mut fin_small_q = q_fin_poly;
    fin_small_q.push(q_fin_half);
    let fin_expected_per_gate: Vec<Vec<Vec<F>>> = (0..num_gates)
        .map(|g| -> Result<Vec<Vec<F>>, Error> {
            let diff: Vec<F> = proof.final_accumulators_per_gate[g]
                .iter()
                .zip(&initials[g])
                .map(|(&f, &i)| f - i)
                .collect();
            let v = PackedTable::new(c_vars + 1, width, diff)
                .map_err(convert)?
                .evaluate(&fin_small_q)
                .map_err(convert)?;
            Ok(vec![pp.coefficients.normalize_values(v)])
        })
        .collect::<Result<Vec<_>, _>>()?;

    // 5. Verify single `role0_opening` across CONSTANT 7 `BatchFold` stages!
    let gate_witness_len = 2 * d + 1 + borrow_len;
    let key_base = num_gates * gate_witness_len;
    let has_lift = pp.coefficients.lift_logical_rows().is_some();
    let mut all_stage_claims: Vec<DeferredStageClaim<F>> = Vec::with_capacity(8);

    let mut had_co_indices = Vec::with_capacity(num_gates * (2 * d + 1));
    let mut had_co_vals = Vec::with_capacity(num_gates * (2 * d + 1));
    for g in 0..num_gates {
        for i in 0..2 * d + 1 {
            had_co_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, i));
            had_co_vals.push(fh.gate_coeff_ntt_values[g][i].clone());
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: had_co_indices,
        queries: had_queries.clone(),
        values_per_table: had_co_vals,
        ntt_poly_size: Some(cfg.n),
    });
    all_stage_claims.push(DeferredStageClaim {
        table_indices: (key_base..key_base + 2 * d).collect(),
        queries: had_queries,
        values_per_table: fh.key_values.clone(),
        ntt_poly_size: None,
    });

    let mut gkr_indices = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    let mut gkr_vals = Vec::with_capacity(num_gates * (2 * d + borrow_len));
    for g in 0..num_gates {
        for j in 0..2 * d {
            gkr_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, j));
            gkr_vals.push(vec![proof.fused_decomposition.per_gate_evals[g][j].clone()]);
        }
        for b in 0..borrow_len {
            gkr_indices.push(remap_role0_prefix_batch_witness(
                g,
                d,
                borrow_len,
                2 * d + 1 + b,
            ));
            gkr_vals.push(vec![
                proof.fused_decomposition.per_gate_evals[g][2 * d + b].clone(),
            ]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: vec![shared_gkr_query],
        values_per_table: gkr_vals,
        ntt_poly_size: None,
    });

    let co2d_indices: Vec<usize> = (0..num_gates)
        .map(|g| remap_role0_prefix_batch_witness(g, d, borrow_len, 2 * d))
        .collect();
    all_stage_claims.push(DeferredStageClaim {
        table_indices: co2d_indices.clone(),
        queries: gt_queries,
        values_per_table: proof.fused_monomial.co2d_gt_ntt_values.clone(),
        ntt_poly_size: Some(cfg.n),
    });

    let mut da_indices = Vec::with_capacity(num_gates * d);
    let mut da_vals = Vec::with_capacity(num_gates * d);
    for g in 0..num_gates {
        for j in 0..d {
            da_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, j));
            da_vals.push(vec![proof.fused_monomial.digit_a_ntt_values[g][j].clone()]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: da_indices,
        queries: vec![q_h0],
        values_per_table: da_vals,
        ntt_poly_size: Some(cfg.n),
    });

    let mut db_indices = Vec::with_capacity(num_gates * d);
    let mut db_vals = Vec::with_capacity(num_gates * d);
    for g in 0..num_gates {
        for j in 0..d {
            db_indices.push(remap_role0_prefix_batch_witness(g, d, borrow_len, d + j));
            db_vals.push(vec![proof.fused_monomial.digit_b_ntt_values[g][j].clone()]);
        }
    }
    all_stage_claims.push(DeferredStageClaim {
        table_indices: db_indices,
        queries: vec![q_h1],
        values_per_table: db_vals,
        ntt_poly_size: Some(cfg.n),
    });

    all_stage_claims.push(DeferredStageClaim {
        table_indices: co2d_indices,
        queries: vec![q_fin_sum],
        values_per_table: fin_expected_per_gate,
        ntt_poly_size: None,
    });

    if !has_lift {
        let id = Matrix::identity(width).map_err(convert)?;
        let neg_id =
            Matrix::new(width, id.values().iter().map(|v: &F| -*v).collect()).map_err(convert)?;
        let mut q_diff: Vec<MatrixPair<F>> = (0..pp.coefficients.num_vars() - 1)
            .map(|_| {
                challenge_pair(&trans.get_vec_challenge(b"HasteBoots v17 half_dup q", width))
                    .map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;
        q_diff.push(MatrixPair {
            zero: id,
            one: neg_id,
        });
        let all_digit_indices: Vec<usize> = (0..num_gates)
            .flat_map(|g| (0..2 * d).map(move |j| remap_role0_prefix_batch_witness(g, d, borrow_len, j)))
            .collect();
        let zero_vals = vec![vec![vec![F::zero(); width]]; all_digit_indices.len()];
        all_stage_claims.push(DeferredStageClaim {
            table_indices: all_digit_indices,
            queries: vec![q_diff],
            values_per_table: zero_vals,
            ntt_poly_size: None,
        });
    }

    let mut all_roots: Vec<&Commitment<H::Output>> = Vec::with_capacity(key_base + 2 * d);
    for g in 0..num_gates {
        all_roots.extend(proof.coefficients_per_gate[g].iter());
        all_roots.extend(
            proof.fused_decomposition.borrow_commitments_per_gate[g].iter(),
        );
    }
    all_roots.extend(key.iter().map(|k| k.commitment));

    if let Some(num_rows) = pp.coefficients.lift_logical_rows() {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        let mut all_layouts = Vec::with_capacity(key_base + 2 * d);
        for _ in 0..num_gates {
            all_layouts.extend((0..2 * d).map(|_| half_dup.clone()));
            all_layouts.push(full_padded.clone());
            all_layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        }
        all_layouts.extend((0..2 * d).map(|_| full_padded.clone()));
        pp.coefficients
            .verify_deferred_multi_root_with_layouts(
                &mut trans,
                &all_roots,
                &all_stage_claims,
                &all_layouts,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    } else {
        pp.coefficients
            .verify_deferred_multi_root(
                &mut trans,
                &all_roots,
                &all_stage_claims,
                &proof.role0_opening,
            )
            .map_err(convert)?;
    }

    // 6. Verify Fused `K`-Gate Virtual-Input Role-2 Key-Switch!
    let acc_refs: Vec<&[F]> = proof
        .final_accumulators_per_gate
        .iter()
        .map(Vec::as_slice)
        .collect();
    let out_as: Vec<&[F]> = normalized_stmts
        .iter()
        .map(|ns| ns.output_a.as_slice())
        .collect();
    let out_bs: Vec<F> = normalized_stmts.iter().map(|ns| ns.output_b).collect();
    final_stage::gkr::verify_batch_virtual_fused::<F, EF, H, P>(
        &mut trans,
        &pp.final_stage,
        &setup.ks,
        &acc_refs,
        &out_as,
        &out_bs,
        &proof.key_switches,
    )
    .map_err(convert)
}

/// Protocol 18: **Hypercube Gate-Stacking** (`[half | round | gate | poly]`):
/// packs ALL `K >= 1` gates into **CONSTANT `19` committed Role-0 witness tables (`60` physical rows)**,
/// skipping `28.9%` zero-padded rounds automatically in `mult_gkr`, supporting arbitrary public LUTs
/// (`GeneralPbsStatement`), and optionally enabling VEIL + HyperPlonk `--zk`!
pub const PROTOCOL_VERSION_GKR_HYPERCUBE: u32 = 18;

/// General public TFHE PBS statement for ANY public LUT (`NAND`, `AND`, `OR`, `NOR`, `XOR`,
/// `XNOR`, `MAJORITY`, or custom multi-bit LUT).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GeneralPbsStatement<F> {
    pub input_a: Vec<F>,
    pub input_b: F,
    pub lut: Vec<F>,
    pub output_a: Vec<F>,
    pub output_b: F,
}

impl<F: NTTField> GeneralPbsStatement<F> {
    /// Convert a standard binary NAND `Statement` into a `GeneralPbsStatement`.
    pub fn from_nand(cfg: &Config, s: &Statement<'_, F>) -> Result<Self, Error> {
        if [s.left_a.len(), s.right_a.len(), s.output_a.len()]
            .iter()
            .any(|&n| n != cfg.lwe)
        {
            return Err(error("public ciphertext dimensions"));
        }
        let input_a = s
            .left_a
            .iter()
            .zip(s.right_a)
            .map(|(&a, &b)| a + b)
            .collect();
        let lut = mono::nand_lut::<F>(cfg.n, cfg.lut_step).map_err(convert)?;
        Ok(Self {
            input_a,
            input_b: s.left_b + s.right_b,
            lut,
            output_a: s.output_a.to_vec(),
            output_b: s.output_b,
        })
    }
}

fn normalize_general_statement<F, H, P>(
    pp: &P,
    s: &GeneralPbsStatement<F>,
) -> GeneralPbsStatement<F>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let scalars = pp.normalize_values(vec![s.input_b, s.output_b]);
    GeneralPbsStatement {
        input_a: pp.normalize_values(s.input_a.clone()),
        input_b: scalars[0],
        lut: pp.normalize_values(s.lut.clone()),
        output_a: pp.normalize_values(s.output_a.clone()),
        output_b: scalars[1],
    }
}

fn public_inputs_general<F: NTTField>(
    cfg: &Config,
    s: &GeneralPbsStatement<F>,
) -> Result<(mono::Plan, Vec<F>), Error> {
    if s.input_a.len() != cfg.lwe || s.output_a.len() != cfg.lwe || s.lut.len() != cfg.n {
        return Err(error("general PBS statement dimensions"));
    }
    let plan = mono::Plan::from_field_mask(cfg.n, &s.input_a).map_err(convert)?;
    let initial = mono::initial_accumulator(&s.lut, s.input_b).map_err(convert)?;
    Ok((plan, initial))
}

/// Protocol-18 Role-0 decomposition proof on the `18` stacked witness tables (Plain or HyperPlonk ZK).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum HypercubeDecompProof<F: Field, EF: Field, O> {
    Plain(crate::packed_extension_lookup::canonical::mult_gkr::Proof<F, EF, ()>),
    ZkMasked(crate::packed_extension_lookup::canonical::mult_gkr::ZkMaskedProof<F, EF, O, ()>),
}

/// Protocol-18 Shared-Key Folded Hadamard proof with CONSTANT witness evaluation count (`17 * num_folds`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HypercubeFoldedHadamardProof<F> {
    pub checks: Vec<sumcheck::packed_zero::ZeroProof<F>>,
    pub key_values: Vec<Vec<Vec<F>>>,
    pub stacked_coeff_ntt_values: Vec<Vec<Vec<F>>>,
}

/// Complete `Protocol-18` Wave-7 Hypercube-Stacked `K`-gate TFHE PBS payload:
/// CONSTANT `19` Role-0 witness commitments (`60` physical rows), CONSTANT `6` witness `BatchFold`
/// stages, ONE tiny preprocessed `br_key` opening, ZERO `final_accumulators_per_gate` (`-16 KiB/g`),
/// and CONSTANT `26` hypercube-stacked Role-2 KS witness tables (`+13` preprocessed `ks_key` tables)!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HypercubeVirtualGkrPayload<F: Field, EF: Field, O, M> {
    pub protocol_version: u32,
    pub num_gates: u32,
    pub stacked_coefficients: Vec<Commitment<O>>,
    pub stacked_borrows: Vec<Commitment<O>>,
    pub final_acc_b0s: Vec<F>,
    pub a_final_sum_eval: Vec<F>,
    pub hadamard: HypercubeFoldedHadamardProof<F>,
    pub decomposition: HypercubeDecompProof<F, EF, O>,
    pub monomial: mono::canonical::HypercubePrefixMonomialProof<F>,
    pub role0_witness_opening: M,
    pub role0_key_opening: M,
    pub key_switches: final_stage::HypercubeKeySwitchProof<F, EF, O, M>,
}

/// Insert `g_bits` rank-1 scalar-identity pairs `[(I, tau^(2^b) * I)]` at `c_vars .. c_vars + g_bits`
/// so evaluating a `[half | round | gate | poly]` stacked table equals `sum_g tau^g * gate_g(q)`.
fn expand_hadamard_query_with_tau<F: algebra::PrimeField>(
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

/// Zero-copy compact-active streaming witness builder for **Protocol-18 Hypercube-Stacked**
/// proofs (`K >= 1`): when `radix <= 256` (TFHE `brBits = 8`), stores ONLY the active `lo_half`
/// of the `2*d` digit tables as `u8` (`1.46 GiB` at `K=128` vs `32 GiB` dense!) plus active
/// `(sum_prod_lo, sum_prod_hi)` (`1.42 GiB` at `K=128`), immediately dropping each `PBSTrace`
/// and unlocking `K = 128` inside `< 35 GiB` RAM!
pub struct StreamingV18Witness<F: Field> {
    cfg: Config,
    width: usize,
    stacked_vars: usize,
    d: usize,
    padded_rounds: usize,
    k_pad: usize,
    num_gates: usize,
    pushed: usize,
    compact_u8: bool,
    digits_u8: Vec<Vec<u8>>,
    sum_prod_lo: Vec<F>,
    sum_prod_hi: Vec<F>,
    co_bufs: Vec<Vec<F>>,
    final_accs: Vec<Vec<F>>,
    all_ks_co: Vec<Vec<PackedTable<F>>>,
}

pub(super) struct CompactV18Witness<F: Field> {
    pub digits_u8: Vec<Vec<u8>>,
    pub borrows_u8: Vec<Vec<u8>>,
    pub sum_prod_lo: Vec<F>,
    pub sum_prod_hi: Vec<F>,
}

impl<F: NTTField> StreamingV18Witness<F> {
    pub fn new(cfg: Config, base_vars: usize, width: usize, num_gates: usize) -> Result<Self, Error> {
        if num_gates == 0 {
            return Err(error("v18 streaming witness requires num_gates >= 1"));
        }
        let decomp_cfg = cfg.decomposition::<F>()?;
        let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
        let compact_u8 = decomp_cfg.radix().map_err(convert)? <= 256;
        let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
        let padded_rounds = acc_shape.padded_rounds();
        let k_pad = num_gates.next_power_of_two();
        let g_bits = k_pad.ilog2() as usize;
        let stacked_vars = base_vars + g_bits;
        let round_stride = k_pad * cfg.n;
        let active_total = cfg.lwe * round_stride;
        let stacked_half = padded_rounds * round_stride;
        let (digits_u8, sum_prod_lo, sum_prod_hi, co_bufs) = if compact_u8 {
            let digits_u8 = (0..2 * d)
                .into_par_iter()
                .map(|_| vec![0u8; active_total])
                .collect();
            let (lo, hi) = rayon::join(
                || vec![F::zero(); active_total],
                || vec![F::zero(); active_total],
            );
            (digits_u8, lo, hi, Vec::new())
        } else {
            let co_bufs = (0..2 * d + 1)
                .into_par_iter()
                .map(|_| vec![F::zero(); 2 * stacked_half])
                .collect();
            (Vec::new(), Vec::new(), Vec::new(), co_bufs)
        };
        Ok(Self {
            cfg,
            width,
            stacked_vars,
            d,
            padded_rounds,
            k_pad,
            num_gates,
            pushed: 0,
            compact_u8,
            digits_u8,
            sum_prod_lo,
            sum_prod_hi,
            co_bufs,
            final_accs: Vec::with_capacity(num_gates),
            all_ks_co: Vec::with_capacity(num_gates),
        })
    }

    pub(super) fn is_compact(&self) -> bool {
        self.compact_u8
    }

    /// Stream one gate's `PBSTrace` directly into the stacked buffers and drop `trace` immediately!
    pub fn push_trace(&mut self, trace: PBSTrace<F>) -> Result<(), Error> {
        if self.pushed >= self.num_gates {
            return Err(error("v18 streaming witness received more traces than num_gates"));
        }
        let g = self.pushed;
        let poly_len = self.cfg.n;
        let active_rounds = self.cfg.lwe;
        let active = poly_len * active_rounds;
        let half = poly_len * self.padded_rounds;
        let round_stride = self.k_pad * poly_len;
        let stacked_half = self.padded_rounds * round_stride;
        let d = self.d;

        let h = &trace.blind_rotation_trace.hadamard_trace;
        if h.num_hadamard != 2 * d || h.vec_hadamard.len() != 2 * d {
            return Err(error("native blind-rotation digit count"));
        }
        for hv in &h.vec_hadamard {
            let len = hv.bit.poly.len();
            if len != active && len != half {
                return Err(error("native active/padded source length"));
            }
        }
        if (h.sum_prod.poly.0.len() != active && h.sum_prod.poly.0.len() != half)
            || (h.sum_prod.poly.1.len() != active && h.sum_prod.poly.1.len() != half)
        {
            return Err(error("native active/padded sum_prod length"));
        }
        let a = &trace.blind_rotation_trace.acc_trace;
        if a.final_acc.poly.0.len() != poly_len || a.final_acc.poly.1.len() != poly_len {
            return Err(error("native final accumulator length"));
        }

        let compact_u8 = self.compact_u8;
        let (br_res, ks_res) = rayon::join(
            || -> Result<Vec<F>, Error> {
                if compact_u8 {
                    use algebra::AsInto;
                    let (dig_res, _) = rayon::join(
                        || {
                            self.digits_u8
                                .par_iter_mut()
                                .enumerate()
                                .try_for_each(|(slot, buf)| {
                                    let src = &h.vec_hadamard[slot].bit.poly;
                                    for r in 0..active_rounds {
                                        let dst_off = r * round_stride + g * poly_len;
                                        let src_off = r * poly_len;
                                        let dst_slice = &mut buf[dst_off..dst_off + poly_len];
                                        let src_slice = &src[src_off..src_off + poly_len];
                                        for (o, &v) in dst_slice.iter_mut().zip(src_slice.iter()) {
                                            let u: u128 = v.canonicalized().value().as_into();
                                            if u > 255 {
                                                return Err(error(
                                                    "compact u8 streaming digit exceeds 255",
                                                ));
                                            }
                                            *o = u as u8;
                                        }
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                        || {
                            let src0 = &h.sum_prod.poly.0;
                            let src1 = &h.sum_prod.poly.1;
                            for r in 0..active_rounds {
                                let dst_off = r * round_stride + g * poly_len;
                                let src_off = r * poly_len;
                                self.sum_prod_lo[dst_off..dst_off + poly_len]
                                    .copy_from_slice(&src0[src_off..src_off + poly_len]);
                                self.sum_prod_hi[dst_off..dst_off + poly_len]
                                    .copy_from_slice(&src1[src_off..src_off + poly_len]);
                            }
                        },
                    );
                    dig_res?;
                } else {
                    self.co_bufs
                        .par_iter_mut()
                        .enumerate()
                        .for_each(|(slot, buf)| {
                            if slot < 2 * d {
                                let src = &h.vec_hadamard[slot].bit.poly;
                                for r in 0..active_rounds {
                                    let dst_off = r * round_stride + g * poly_len;
                                    let src_off = r * poly_len;
                                    buf[dst_off..dst_off + poly_len]
                                        .copy_from_slice(&src[src_off..src_off + poly_len]);
                                }
                            } else {
                                let src0 = &h.sum_prod.poly.0;
                                let src1 = &h.sum_prod.poly.1;
                                let (lo, hi) = buf.split_at_mut(stacked_half);
                                for r in 0..active_rounds {
                                    let dst_off = r * round_stride + g * poly_len;
                                    let src_off = r * poly_len;
                                    lo[dst_off..dst_off + poly_len]
                                        .copy_from_slice(&src0[src_off..src_off + poly_len]);
                                    hi[dst_off..dst_off + poly_len]
                                        .copy_from_slice(&src1[src_off..src_off + poly_len]);
                                }
                            }
                        });
                }
                Ok(a.final_acc
                    .poly
                    .0
                    .iter()
                    .chain(&a.final_acc.poly.1)
                    .copied()
                    .collect::<Vec<F>>())
            },
            || ks::from_native(self.width, &trace.key_switching_trace).map_err(convert),
        );
        self.final_accs.push(br_res?);
        self.all_ks_co.push(ks_res?);
        self.pushed += 1;
        drop(trace);
        Ok(())
    }

    pub(super) fn finalize_compact(
        self,
    ) -> Result<(CompactV18Witness<F>, Vec<Vec<F>>, Vec<Vec<PackedTable<F>>>), Error> {
        if self.pushed != self.num_gates || !self.compact_u8 {
            return Err(error("v18 compact witness missing traces or not u8-compact"));
        }
        let decomp_cfg = self.cfg.decomposition::<F>()?;
        let borrows_u8 = decomp::canonical::gkr::precompute_pair_borrow_u8_from_digits_u8::<F>(
            &decomp_cfg,
            &self.digits_u8,
        )
        .map_err(convert)?
        .ok_or_else(|| error("compact v18 requires Goldilocks 1-bit radix-256 borrows"))?;
        Ok((
            CompactV18Witness {
                digits_u8: self.digits_u8,
                borrows_u8,
                sum_prod_lo: self.sum_prod_lo,
                sum_prod_hi: self.sum_prod_hi,
            },
            self.final_accs,
            self.all_ks_co,
        ))
    }

    pub(super) fn finalize(
        mut self,
    ) -> Result<(Vec<PackedTable<F>>, Vec<Vec<F>>, Vec<Vec<PackedTable<F>>>), Error> {
        if self.pushed != self.num_gates {
            return Err(error("v18 streaming witness missing traces before finalize"));
        }
        let d = self.d;
        let round_stride = self.k_pad * self.cfg.n;
        let stacked_half = self.padded_rounds * round_stride;
        let active_total = self.cfg.lwe * round_stride;

        let mut stacked_tables: Vec<PackedTable<F>> = if self.compact_u8 {
            let mut u8_lut = [F::zero(); 256];
            let mut cur = F::zero();
            for slot in &mut u8_lut {
                *slot = cur;
                cur += F::one();
            }
            let digits_u8 = self.digits_u8;
            let sum_lo = self.sum_prod_lo;
            let sum_hi = self.sum_prod_hi;
            let sv = self.stacked_vars;
            let w = self.width;
            (0..2 * d + 1)
                .into_par_iter()
                .map(|slot| -> Result<PackedTable<F>, Error> {
                    let mut vals = vec![F::zero(); 2 * stacked_half];
                    let (lo, hi) = vals.split_at_mut(stacked_half);
                    if slot < 2 * d {
                        let src = &digits_u8[slot];
                        for i in 0..active_total {
                            let fv = u8_lut[src[i] as usize];
                            lo[i] = fv;
                            hi[i] = fv;
                        }
                    } else {
                        lo[..active_total].copy_from_slice(&sum_lo);
                        hi[..active_total].copy_from_slice(&sum_hi);
                    }
                    PackedTable::new(sv, w, vals).map_err(convert)
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            self.co_bufs[..2 * d].par_iter_mut().for_each(|buf| {
                let (lo, hi) = buf.split_at_mut(stacked_half);
                hi[..active_total].copy_from_slice(&lo[..active_total]);
            });
            self.co_bufs
                .into_iter()
                .map(|vals| PackedTable::new(self.stacked_vars, self.width, vals).map_err(convert))
                .collect::<Result<Vec<_>, _>>()?
        };

        let decomp_cfg = self.cfg.decomposition::<F>()?;
        let stacked_borrows = decomp::canonical::gkr::precompute_pair_borrow_tables_from_digits::<F>(
            &decomp_cfg,
            self.stacked_vars,
            self.width,
            [&stacked_tables[..d], &stacked_tables[d..2 * d]],
        )
        .map_err(convert)?;
        stacked_tables.extend(stacked_borrows);

        Ok((stacked_tables, self.final_accs, self.all_ks_co))
    }
}

fn lift_ks_key_queries<F: NTTField>(
    prod_queries: &[Vec<algebra::matrix_weighted::MatrixPair<F>>],
    d_ks: usize,
    br_vars: usize,
    width: usize,
) -> Result<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>, Error> {
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    let d_ks_pad = d_ks.next_power_of_two();
    let ks_idx_bits = d_ks_pad.ilog2() as usize;
    let id = Matrix::identity(width).map_err(convert)?;
    let zero = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let e0 = MatrixPair {
        zero: id.clone(),
        one: zero.clone(),
    };
    let e1 = MatrixPair { zero, one: id };
    let mut out = Vec::with_capacity(d_ks * prod_queries.len());
    for j in 0..d_ks {
        for q in prod_queries {
            if q.len() + ks_idx_bits > br_vars {
                return Err(error("embedded ks_key query exceeds br_key num_vars"));
            }
            let mut full = Vec::with_capacity(br_vars);
            full.extend_from_slice(q);
            for b in 0..ks_idx_bits {
                if (j >> b) & 1 == 0 {
                    full.push(e0.clone());
                } else {
                    full.push(e1.clone());
                }
            }
            while full.len() < br_vars {
                full.push(e0.clone());
            }
            out.push(full);
        }
    }
    Ok(out)
}

fn single_first_row_layout(num_rows: usize) -> LiftRowLayout {
    let mut row_map = vec![None; num_rows];
    row_map[0] = Some(0);
    LiftRowLayout {
        phys_rows: 1,
        row_map,
    }
}

pub(super) struct PrivateInitAux<F> {
    pub mono_query: Vec<algebra::matrix_weighted::MatrixPair<F>>,
    pub q_fin_gate: Vec<algebra::matrix_weighted::MatrixPair<F>>,
    pub ks_ext_query: Vec<algebra::matrix_weighted::MatrixPair<F>>,
    pub init_ntt_at_q: Vec<F>,
    pub init_b0_at_q: Vec<F>,
    pub delta_at_q: Vec<F>,
    pub ks_target_at_q: Vec<F>,
}

/// Prove `K >= 1` general-LUT TFHE PBS gates in ONE **Protocol-18 Hypercube-Stacked** proof
/// (`CONSTANT` 19 Role-0 witness tables / 60 physical rows, automatic `28.9%` `mult_gkr` zero-tail
/// skip, and optional VEIL + HyperPlonk `--zk`) from a zero-copy `StreamingV18Witness`!
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_hypercube_v18_streamed<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    statements: &[GeneralPbsStatement<F>],
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let (payload, _, _) = prove_hypercube_v18_streamed_core::<F, EF, H, P, R>(
        pp,
        setup,
        Some(statements),
        None,
        false,
        streamed,
        rng,
        stats,
        transcript,
    )?;
    Ok(payload)
}

/// Private-init variant of `prove_hypercube_v18_streamed`: absorbs only public `(input_a, output_a, output_b)`
/// (never the server's secret `initials`) and returns `(payload, PrivateInitAux, transcript)` so
/// `private_plaintext.rs` can bind `(init_ntt_at_q, init_b0_at_q)` via ZK-WHIR!
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_hypercube_v18_streamed_private_init<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    public_input_as: &[&[F]],
    public_outputs: &[(&[F], F)],
    secret_initials: &[&[F]],
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    (
        HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
        PrivateInitAux<F>,
        Transcript<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    prove_hypercube_v18_streamed_core::<F, EF, H, P, R>(
        pp,
        setup,
        None,
        Some((public_input_as, public_outputs, secret_initials)),
        false,
        streamed,
        rng,
        stats,
        transcript,
    )
}

/// Wave-11 Zero-Wire variant of `prove_hypercube_v18_streamed`: omits ALL internal gate
/// ciphertexts (`statements`, `plans`, `out_as`, `out_bs`) from the `v18` transcript and returns
/// `(payload, PrivateInitAux, transcript)` so `zero_wire.rs` binds every internal wire via ONE
/// Goldilocks mod-switch + LogUp + LiftWHIR proof!
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_hypercube_v18_streamed_zero_wire<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    statements: &[GeneralPbsStatement<F>],
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    (
        HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
        PrivateInitAux<F>,
        Transcript<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    prove_hypercube_v18_streamed_core::<F, EF, H, P, R>(
        pp,
        setup,
        Some(statements),
        None,
        true,
        streamed,
        rng,
        stats,
        transcript,
    )
}

#[allow(clippy::too_many_arguments)]
fn prove_hypercube_v18_streamed_core<F, EF, H, P, R>(
    pp: &Parameters<'_, P>,
    setup: &canonical_setup::ProverSetup<F, H, P>,
    statements_opt: Option<&[GeneralPbsStatement<F>]>,
    private_inputs_opt: Option<(&[&[F]], &[(&[F], F)], &[&[F]])>,
    zero_wire_mode: bool,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
    transcript: Option<Transcript<F>>,
) -> Result<
    (
        HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
        PrivateInitAux<F>,
        Transcript<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    use sumcheck::packed::challenge_pair;
    use sumcheck::packed_zero;

    let timer = Instant::now();
    let num_gates = match (statements_opt, private_inputs_opt) {
        (Some(s), None) => s.len(),
        (None, Some((ia, po, si))) if ia.len() == po.len() && ia.len() == si.len() => ia.len(),
        _ => return Err(error("v18 PBS invalid statement/private_init configuration")),
    };
    if num_gates == 0 || streamed.num_gates != num_gates {
        return Err(error("v18 PBS empty or statement/trace count mismatch"));
    }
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
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();
    let c_vars = (cfg.n / width).ilog2() as usize;
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let zk_mode = pp.coefficients.is_zk_blinding();

    let stacked_pp = pp
        .coefficients
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("backend does not support Protocol-18 hypercube stacking"))?
        .map_err(convert)?;
    let stacked_helper = pp
        .helper
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("helper backend does not support Protocol-18 hypercube stacking"))?
        .map_err(convert)?;
    let stacked_layout_pair = stacked_pp
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));
    let key_layout_pair = pp
        .key
        .lift_logical_rows()
        .map(|num_rows| LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows));

    let (plans, initials, out_as_owned, out_bs_owned, normalized_stmts_opt, norm_priv_pub_opt) =
        if let Some(statements) = statements_opt {
            let normalized_stmts: Vec<GeneralPbsStatement<F>> = statements
                .iter()
                .map(|s| normalize_general_statement::<F, H, P>(pp.coefficients, s))
                .collect();
            let mut plans = Vec::with_capacity(num_gates);
            let mut initials = Vec::with_capacity(num_gates);
            let mut out_as = Vec::with_capacity(num_gates);
            let mut out_bs = Vec::with_capacity(num_gates);
            for ns in &normalized_stmts {
                let (plan, initial) = public_inputs_general(cfg, ns)?;
                plans.push(plan);
                initials.push(initial);
                out_as.push(ns.output_a.clone());
                out_bs.push(ns.output_b);
            }
            (plans, initials, out_as, out_bs, Some(normalized_stmts), None)
        } else {
            let (pub_ia, pub_out, sec_inits) = private_inputs_opt.unwrap();
            let mut plans = Vec::with_capacity(num_gates);
            let mut initials = Vec::with_capacity(num_gates);
            let mut norm_ia = Vec::with_capacity(num_gates);
            let mut out_as = Vec::with_capacity(num_gates);
            let mut out_bs = Vec::with_capacity(num_gates);
            for g in 0..num_gates {
                let ia = pp.coefficients.normalize_values(pub_ia[g].to_vec());
                let oa = pp.coefficients.normalize_values(pub_out[g].0.to_vec());
                let ob = pp.coefficients.normalize_values(vec![pub_out[g].1])[0];
                let init = pp.coefficients.normalize_values(sec_inits[g].to_vec());
                if ia.len() != cfg.lwe || oa.len() != cfg.lwe || init.len() != 2 * cfg.n {
                    return Err(error("v18 private_init gate dimensions mismatch"));
                }
                plans.push(mono::Plan::from_field_mask(cfg.n, &ia).map_err(convert)?);
                initials.push(init);
                norm_ia.push(ia);
                out_as.push(oa);
                out_bs.push(ob);
            }
            (plans, initials, out_as, out_bs, None, Some(norm_ia))
        };

    let t_prep = Instant::now();
    let use_compact = streamed.is_compact()
        && stacked_layout_pair.is_some()
        && stacked_pp.lift_row_len().is_some()
        && stacked_pp.has_batchfold()
        && decomp::canonical::gkr::is_goldilocks_radix8::<F>(&decomp_cfg);

    let (
        mut compact_witness,
        raw_final_accs,
        all_ks_co,
        gate_witness_len,
        borrow_len,
        stacked_layouts,
        stacked_commits,
        mut stacked_states,
    ) = if use_compact {
        let (compact, raw_final_accs, all_ks_co) = streamed.finalize_compact()?;
        let borrow_len = compact.borrows_u8.len();
        let gate_witness_len = 2 * d + 1 + borrow_len;
        let (full_padded, half_dup) = stacked_layout_pair.as_ref().unwrap();
        let mut layouts = Vec::with_capacity(gate_witness_len);
        layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        layouts.push(full_padded.clone());
        layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        let active_half = half_dup.phys_rows;
        let mut compact_refs: Vec<pcs::matrix_weighted::backend::LiftCompactRowRef<'_, F>> =
            Vec::with_capacity(gate_witness_len);
        for d_u8 in &compact.digits_u8 {
            compact_refs.push(pcs::matrix_weighted::backend::LiftCompactRowRef::U8 {
                data: d_u8.as_slice(),
                phys_rows: active_half,
            });
        }
        compact_refs.push(pcs::matrix_weighted::backend::LiftCompactRowRef::SplitField {
            lo: compact.sum_prod_lo.as_slice(),
            hi: compact.sum_prod_hi.as_slice(),
            half_phys_rows: active_half,
        });
        for b_u8 in &compact.borrows_u8 {
            compact_refs.push(pcs::matrix_weighted::backend::LiftCompactRowRef::U8 {
                data: b_u8.as_slice(),
                phys_rows: active_half,
            });
        }
        let (commits, states) = stacked_pp
            .commit_lift_compact_suspended(&compact_refs, rng)
            .ok_or_else(|| error("compact v18 LiftWHIR zero-expansion commit unavailable"))?
            .map_err(convert)?;
        (
            Some(compact),
            raw_final_accs,
            all_ks_co,
            gate_witness_len,
            borrow_len,
            Some(layouts),
            commits,
            states,
        )
    } else {
        let (stacked_tables, raw_final_accs, all_ks_co) = streamed.finalize()?;
        let gate_witness_len = stacked_tables.len();
        let borrow_len = gate_witness_len
            .checked_sub(2 * d + 1)
            .ok_or_else(|| error("v18 stacked witness table count mismatch"))?;
        let stacked_layouts: Option<Vec<LiftRowLayout>> =
            stacked_layout_pair.as_ref().map(|(full_padded, half_dup)| {
                let mut layouts = Vec::with_capacity(gate_witness_len);
                layouts.extend((0..2 * d).map(|_| half_dup.clone()));
                layouts.push(full_padded.clone());
                layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
                layouts
            });
        let (commits, mut states) = if let Some(layouts) = &stacked_layouts {
            stacked_pp
                .commit_group_with_layouts_owned(stacked_tables, layouts, rng)
                .map_err(convert)?
        } else {
            stacked_pp
                .commit_group(&stacked_tables, rng)
                .map_err(convert)?
        };
        stacked_pp.suspend_lift_evals(&mut states);
        (
            None,
            raw_final_accs,
            all_ks_co,
            gate_witness_len,
            borrow_len,
            stacked_layouts,
            commits,
            states,
        )
    };
    let final_accs: Vec<Vec<F>> = raw_final_accs
        .into_iter()
        .map(|acc| pp.coefficients.normalize_values(acc))
        .collect();

    // Phase 1 of Hypercube-Stacked Role-2 KS: commit CONSTANT `26` stacked KS tables BEFORE
    // squeezing the zero-acc wire handoff challenge `(q_fin_poly, q_fin_gate, q_fin_half)`.
    let ks_committed = final_stage::gkr::commit_hypercube_ks_stacked::<F, H, P, R>(
        &pp.final_stage,
        expected.ks.config(),
        &all_ks_co,
        rng,
    )
    .map_err(convert)?;
    drop(all_ks_co);
    let final_acc_b0s: Vec<F> = final_accs.iter().map(|acc| acc[cfg.n]).collect();
    stats.preparation += t_prep.elapsed();

    let stacked_coefficients = stacked_commits[..2 * d + 1].to_vec();
    let stacked_borrows = stacked_commits[2 * d + 1..].to_vec();
    let ks_d = ks_committed.d;

    let mut trans = transcript.unwrap_or_else(Transcript::new);
    if zero_wire_mode {
        trans.append_message(
            b"HasteBoots v18 hypercube-stacked zero-wire v1",
            &(
                PROTOCOL_VERSION_GKR_HYPERCUBE,
                num_gates as u32,
                EF::D as u64,
                zk_mode,
                &expected,
                contexts::<F, H, P>(pp)?,
                stacked_pp.context().map_err(convert)?,
                stacked_coefficients.as_slice(),
                stacked_borrows.as_slice(),
                &ks_committed.commits[..ks_d + 1],
                &ks_committed.commits[ks_d + 1..],
                final_acc_b0s.as_slice(),
            ),
        );
    } else if let Some(normalized_stmts) = &normalized_stmts_opt {
        trans.append_message(
            b"HasteBoots v18 hypercube-stacked multi-pbs v2",
            &(
                PROTOCOL_VERSION_GKR_HYPERCUBE,
                num_gates as u32,
                EF::D as u64,
                zk_mode,
                &expected,
                contexts::<F, H, P>(pp)?,
                stacked_pp.context().map_err(convert)?,
                normalized_stmts,
                stacked_coefficients.as_slice(),
                stacked_borrows.as_slice(),
                &ks_committed.commits[..ks_d + 1],
                &ks_committed.commits[ks_d + 1..],
                final_acc_b0s.as_slice(),
            ),
        );
    } else {
        let norm_ia = norm_priv_pub_opt.as_ref().unwrap();
        trans.append_message(
            b"HasteBoots v18 hypercube-stacked private-init v1",
            &(
                PROTOCOL_VERSION_GKR_HYPERCUBE,
                num_gates as u32,
                EF::D as u64,
                zk_mode,
                &expected,
                contexts::<F, H, P>(pp)?,
                stacked_pp.context().map_err(convert)?,
                norm_ia,
                &out_as_owned,
                &out_bs_owned,
                stacked_coefficients.as_slice(),
                stacked_borrows.as_slice(),
                &ks_committed.commits[..ks_d + 1],
                &ks_committed.commits[ks_d + 1..],
                final_acc_b0s.as_slice(),
            ),
        );
    }

    let key = setup.br_oracles(pp.key).map_err(convert)?;

    // 1. Shared-Key Folded Hadamard (`1` fold for `K=1`, `3` for `E4`, `6` for `E6`):
    //    Evaluates directly against the `17` stacked `co_stacked[0..2d+1]` tables (`CONSTANT` in `K`)!
    let t_had = Instant::now();
    let tau_powers = build_role0_fold_tau_powers(&mut trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let eval_num_vars = pp.evaluations.num_vars();
    let had_shape = shape(eval_num_vars, width, 2 * d);
    let poly_len = cfg.n;
    let log_n = poly_len.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let table_len = (1usize << eval_num_vars) * width;
    let half_len = table_len / 2;
    let active_len = cfg.lwe * poly_len;
    let round_stride = k_pad * poly_len;
    let stacked_half = padded_rounds * round_stride;
    let ntt_batch = (16 * poly_len).min(active_len).max(poly_len);

    let co_stacked_refs: Vec<&PackedTable<F>> = if compact_witness.is_none() {
        (0..2 * d + 1)
            .map(|i| P::table(&stacked_states[i]))
            .collect()
    } else {
        Vec::new()
    };
    let mut u8_lut = [F::zero(); 256];
    {
        let mut cur = F::zero();
        for slot in &mut u8_lut {
            *slot = cur;
            cur += F::one();
        }
    }

    let mut had_checks = Vec::with_capacity(num_folds);
    let mut had_queries = Vec::with_capacity(num_folds);
    let mut had_queries_stacked = Vec::with_capacity(num_folds);
    let mut had_key_values: Vec<Vec<Vec<F>>> = vec![Vec::with_capacity(num_folds); 2 * d];

    for c in 0..num_folds {
        let tp = &tau_powers[c];
        let tau = if num_gates > 1 { tp[1] } else { F::one() };
        let folded_ev: Vec<PackedTable<F>> = (0..2 * d + 1)
            .map(|idx| -> Result<PackedTable<F>, Error> {
                let mut v = vec![F::zero(); table_len];
                if idx < 2 * d {
                    if let Some(cw) = &compact_witness {
                        let src_u8 = &cw.digits_u8[idx];
                        v[..active_len]
                            .par_chunks_exact_mut(poly_len)
                            .enumerate()
                            .for_each(|(r, dst)| {
                                let r_off = r * round_stride;
                                for g in 0..num_gates {
                                    let sc = tp[g];
                                    let s = &src_u8[r_off + g * poly_len..r_off + (g + 1) * poly_len];
                                    for (o, &b) in dst.iter_mut().zip(s.iter()) {
                                        if b != 0 {
                                            *o += sc * u8_lut[b as usize];
                                        }
                                    }
                                }
                            });
                    } else {
                        let src = co_stacked_refs[idx].values();
                        v[..active_len]
                            .par_chunks_exact_mut(poly_len)
                            .enumerate()
                            .for_each(|(r, dst)| {
                                let r_off = r * round_stride;
                                for g in 0..num_gates {
                                    let sc = tp[g];
                                    let s = &src[r_off + g * poly_len..r_off + (g + 1) * poly_len];
                                    F::add_scaled_slice(dst, s, sc);
                                }
                            });
                    }
                    v[..active_len]
                        .par_chunks_mut(ntt_batch)
                        .try_for_each(|batch| {
                            let native = F::get_ntt_table(log_n).map_err(convert)?;
                            for poly in batch.chunks_exact_mut(poly_len) {
                                native.transform_slice(poly);
                            }
                            Ok::<(), Error>(())
                        })?;
                    let (lo, hi) = v.split_at_mut(half_len);
                    hi[..active_len].copy_from_slice(&lo[..active_len]);
                } else {
                    let (src_lo, src_hi): (&[F], &[F]) = if let Some(cw) = &compact_witness {
                        (&cw.sum_prod_lo, &cw.sum_prod_hi)
                    } else {
                        let src = co_stacked_refs[idx].values();
                        (&src[..stacked_half], &src[stacked_half..])
                    };
                    let (lo_half, hi_half) = v.split_at_mut(half_len);
                    let (r0, r1) = rayon::join(
                        || {
                            lo_half[..active_len]
                                .par_chunks_exact_mut(poly_len)
                                .enumerate()
                                .for_each(|(r, dst)| {
                                    let r_off = r * round_stride;
                                    for g in 0..num_gates {
                                        let sc = tp[g];
                                        let s = &src_lo[r_off + g * poly_len..r_off + (g + 1) * poly_len];
                                        for (o, &x) in dst.iter_mut().zip(s.iter()) {
                                            *o += sc * x;
                                        }
                                    }
                                });
                            lo_half[..active_len]
                                .par_chunks_mut(ntt_batch)
                                .try_for_each(|batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                        || {
                            hi_half[..active_len]
                                .par_chunks_exact_mut(poly_len)
                                .enumerate()
                                .for_each(|(r, dst)| {
                                    let r_off = r * round_stride;
                                    for g in 0..num_gates {
                                        let sc = tp[g];
                                        let s = &src_hi[r_off + g * poly_len..r_off + (g + 1) * poly_len];
                                        for (o, &x) in dst.iter_mut().zip(s.iter()) {
                                            *o += sc * x;
                                        }
                                    }
                                });
                            hi_half[..active_len]
                                .par_chunks_mut(ntt_batch)
                                .try_for_each(|batch| {
                                    let native = F::get_ntt_table(log_n).map_err(convert)?;
                                    for poly in batch.chunks_exact_mut(poly_len) {
                                        native.transform_slice(poly);
                                    }
                                    Ok::<(), Error>(())
                                })
                        },
                    );
                    r0?;
                    r1?;
                }
                PackedTable::new(eval_num_vars, width, v).map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;

        let eval_factors: Vec<&PackedTable<F>> = (0..2 * d)
            .flat_map(|i| [&folded_ev[i], key[i].table()])
            .chain(std::iter::once(&folded_ev[2 * d]))
            .collect();
        let (zero, subclaim, terminals) = packed_zero::prove_with_borrowed_terminal_values(
            &mut trans,
            &had_shape,
            &eval_factors,
        )
        .map_err(convert)?;
        for i in 0..2 * d {
            had_key_values[i].push(pp.key.normalize_values(terminals[2 * i + 1].clone()));
        }
        let q_stacked =
            expand_hadamard_query_with_tau(&subclaim.query, c_vars, g_bits, width, tau)?;
        had_checks.push(zero);
        had_queries.push(subclaim.query);
        had_queries_stacked.push(q_stacked);
    }

    use crate::packed_monomial::canonical::VirtualNttQueryPlan;
    let had_stacked_plans: Vec<VirtualNttQueryPlan<F>> = had_queries_stacked
        .iter()
        .map(|q| VirtualNttQueryPlan::new(poly_len, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let stacked_vars_num = stacked_pp.num_vars();
    let stacked_coeff_ntt_values: Vec<Vec<Vec<F>>> = if let Some(cw) = &compact_witness {
        (0..2 * d + 1)
            .into_par_iter()
            .map(|slot| {
                had_stacked_plans
                    .iter()
                    .map(|pl| {
                        if slot < 2 * d {
                            pl.evaluate_u8_half_dup(&cw.digits_u8[slot], stacked_vars_num)
                                .map_err(convert)
                        } else {
                            pl.evaluate_active_halves(
                                &cw.sum_prod_lo,
                                &cw.sum_prod_hi,
                                stacked_vars_num,
                            )
                            .map_err(convert)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        co_stacked_refs
            .par_iter()
            .map(|&t| {
                had_stacked_plans
                    .iter()
                    .map(|pl| pl.evaluate(t).map_err(convert))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?
    }
    .into_iter()
    .map(|per_fold| {
        per_fold
            .into_iter()
            .map(|v| stacked_pp.normalize_values(v))
            .collect()
    })
    .collect();
    trans.append_message(
        b"HasteBoots v18 hypercube hadamard evals",
        &(&had_key_values, &stacked_coeff_ntt_values),
    );
    let hadamard = HypercubeFoldedHadamardProof {
        checks: had_checks,
        key_values: had_key_values.clone(),
        stacked_coeff_ntt_values: stacked_coeff_ntt_values.clone(),
    };
    stats.hadamard += t_had.elapsed();

    // 2. ONE Hypercube-Stacked Role-0 Multiplicative-GKR directly on the 18 stacked oracles!
    //    (ZERO restacking, AUTOMATIC 28.9% zero-round tail skip, Plain or HyperPlonk ZK!)
    let t_dec = Instant::now();
    let gkr_oracles_owned: Vec<CanonicalProverOracle<'_, F, H, P>> = (0..2 * d)
        .chain(2 * d + 1..gate_witness_len)
        .map(|slot| CanonicalProverOracle {
            parameters: &stacked_pp,
            commitment: &stacked_commits[slot],
            state: &stacked_states[slot],
        })
        .collect();
    let gkr_oracle_refs: Vec<&CanonicalProverOracle<'_, F, H, P>> =
        gkr_oracles_owned.iter().collect();
    let (decomposition, gkr_claims) = if let Some(cw) = &compact_witness {
        let u8_refs: Vec<&[u8]> = cw
            .digits_u8
            .iter()
            .chain(cw.borrows_u8.iter())
            .map(Vec::as_slice)
            .collect();
        if zk_mode {
            let (p, c) =
                decomp::canonical::gkr::prove_hypercube_stacked_virtual_zk_masked_compact_u8_deferred::<
                    F,
                    EF,
                    H,
                    P,
                    R,
                >(
                    &mut trans,
                    &decomp_cfg,
                    &stacked_helper,
                    &gkr_oracle_refs,
                    &u8_refs,
                    k_pad,
                    &mut stats.canonical_lookup,
                    rng,
                )
                .map_err(convert)?;
            (HypercubeDecompProof::ZkMasked(p), c)
        } else {
            let (p, c) =
                decomp::canonical::gkr::prove_hypercube_stacked_virtual_compact_u8_deferred::<
                    F,
                    EF,
                    H,
                    P,
                    R,
                >(
                    &mut trans,
                    &decomp_cfg,
                    &stacked_helper,
                    &gkr_oracle_refs,
                    &u8_refs,
                    k_pad,
                    &mut stats.canonical_lookup,
                    rng,
                )
                .map_err(convert)?;
            (HypercubeDecompProof::Plain(p), c)
        }
    } else if zk_mode {
        let (p, c) = decomp::canonical::gkr::prove_hypercube_stacked_virtual_zk_masked_deferred::<
            F,
            EF,
            H,
            P,
            R,
        >(
            &mut trans,
            &decomp_cfg,
            &stacked_helper,
            &gkr_oracle_refs,
            k_pad,
            &mut stats.canonical_lookup,
            rng,
        )
        .map_err(convert)?;
        (HypercubeDecompProof::ZkMasked(p), c)
    } else {
        let (p, c) = decomp::canonical::gkr::prove_hypercube_stacked_virtual_deferred::<
            F,
            EF,
            H,
            P,
            R,
        >(
            &mut trans,
            &decomp_cfg,
            &stacked_helper,
            &gkr_oracle_refs,
            k_pad,
            &mut stats.canonical_lookup,
            rng,
        )
        .map_err(convert)?;
        (HypercubeDecompProof::Plain(p), c)
    };
    stats.decomposition += t_dec.elapsed();
    drop(gkr_oracle_refs);
    drop(gkr_oracles_owned);

    // 3. ONE Hypercube-Stacked Prefix-Sum Monomial Proof (`CONSTANT` 26 eval vectors in `K`!)
    let t_mono = Instant::now();
    let init_refs: Vec<&[F]> = initials.iter().map(Vec::as_slice).collect();
    let (monomial, gt_queries, q_h0, q_h1, mono_query, init_ntt_at_q, delta_at_q) =
        if let Some(cw) = &compact_witness {
            mono::canonical::prove_hypercube_prefix_monomial_compact_with_query::<F, H, P>(
                &mut trans,
                &plans,
                &init_refs,
                &stacked_pp,
                &cw.digits_u8,
                &cw.sum_prod_lo,
                &cw.sum_prod_hi,
                d,
                radix,
                zero_wire_mode,
            )
            .map_err(convert)?
        } else {
            mono::canonical::prove_hypercube_prefix_monomial_with_query::<F, H, P>(
                &mut trans,
                &plans,
                &init_refs,
                &stacked_pp,
                &co_stacked_refs,
                d,
                radix,
                zero_wire_mode,
            )
            .map_err(convert)?
        };
    stats.monomial += t_mono.elapsed();
    drop(co_stacked_refs);
    if let Some(cw) = compact_witness.take() {
        let (_full_padded, half_dup) = stacked_layout_pair.as_ref().unwrap();
        let row_len = stacked_pp.lift_row_len().unwrap();
        let half_eval_len = half_dup.phys_rows * row_len;
        let CompactV18Witness {
            digits_u8,
            borrows_u8,
            sum_prod_lo,
            sum_prod_hi,
        } = cw;
        let active_total = sum_prod_lo.len();
        let mut sum_prod_evals = vec![F::zero(); 2 * half_eval_len];
        {
            let (lo_dst, hi_dst) = sum_prod_evals.split_at_mut(half_eval_len);
            rayon::join(
                || {
                    lo_dst[..active_total]
                        .par_iter_mut()
                        .zip(sum_prod_lo.par_iter())
                        .for_each(|(dst, &v)| *dst = v.canonicalized());
                },
                || {
                    hi_dst[..active_total]
                        .par_iter_mut()
                        .zip(sum_prod_hi.par_iter())
                        .for_each(|(dst, &v)| *dst = v.canonicalized());
                },
            );
        }
        drop(sum_prod_lo);
        drop(sum_prod_hi);
        let mut restores = Vec::with_capacity(digits_u8.len() + 1 + borrows_u8.len());
        for d_u8 in digits_u8 {
            restores.push(pcs::matrix_weighted::backend::LiftCompactRestore::U8(d_u8));
        }
        restores.push(pcs::matrix_weighted::backend::LiftCompactRestore::Field(
            sum_prod_evals,
        ));
        for b_u8 in borrows_u8 {
            restores.push(pcs::matrix_weighted::backend::LiftCompactRestore::U8(b_u8));
        }
        stacked_pp.restore_lift_evals_compact(&mut stacked_states, restores);
    } else {
        stacked_pp.release_tables_for_batchfold_open(&mut stacked_states, stacked_layouts.as_deref());
    }

    // 4. Wave-7 Zero-Acc Wire Elimination on the SINGLE stacked `co_stacked[2d]`:
    //    Replaces `final_accumulators_per_gate` (`16.0 KiB/gate`) with `final_acc_b0s` (`8 B/gate`)
    //    + `a_final_sum_eval` (`width * 8 B` total), bound via two Stage-6 queries!
    let q_fin_poly: Vec<MatrixPair<F>> = (0..c_vars)
        .map(|_| {
            challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 final_acc poly q", width))
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let q_fin_gate: Vec<MatrixPair<F>> = (0..g_bits)
        .map(|_| {
            challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 final_acc gate q", width))
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let q_fin_half =
        challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 final_acc half q", width))
            .map_err(convert)?;

    let id = Matrix::identity(width).map_err(convert)?;
    let zero_mat = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let mut p0_vals = vec![F::zero(); width * width];
    p0_vals[0] = F::one();
    let p0_mat = Matrix::new(width, p0_vals).map_err(convert)?;
    let e0_half = MatrixPair {
        zero: id.clone(),
        one: zero_mat.clone(),
    };
    let e1_half = MatrixPair {
        zero: zero_mat.clone(),
        one: id.clone(),
    };
    let mut e0_poly_lane0 = Vec::with_capacity(c_vars);
    e0_poly_lane0.push(MatrixPair {
        zero: p0_mat,
        one: zero_mat.clone(),
    });
    for _ in 1..c_vars {
        e0_poly_lane0.push(MatrixPair {
            zero: id.clone(),
            one: zero_mat.clone(),
        });
    }
    let q_fin_a = mono::canonical::hypercube_sum_all_rounds_query(
        cfg.n,
        padded_rounds,
        g_bits,
        width,
        &q_fin_poly,
        &q_fin_gate,
        &e0_half,
    )
    .map_err(convert)?;
    let q_fin_b0 = mono::canonical::hypercube_sum_all_rounds_query(
        cfg.n,
        padded_rounds,
        g_bits,
        width,
        &e0_poly_lane0,
        &q_fin_gate,
        &e1_half,
    )
    .map_err(convert)?;

    let mut q_poly_gate = Vec::with_capacity(c_vars + g_bits);
    q_poly_gate.extend_from_slice(&q_fin_poly);
    q_poly_gate.extend_from_slice(&q_fin_gate);

    let a_final_sum_eval = {
        let mut diff_lo = vec![F::zero(); k_pad * cfg.n];
        for g in 0..num_gates {
            for k in 0..cfg.n {
                diff_lo[g * cfg.n + k] = final_accs[g][k] - initials[g][k];
            }
        }
        let v = PackedTable::new(c_vars + g_bits, width, diff_lo)
            .map_err(convert)?
            .evaluate(&q_poly_gate)
            .map_err(convert)?;
        stacked_pp.normalize_values(v)
    };
    trans.append_message(b"HasteBoots v18 a_final_sum_eval", &a_final_sum_eval);

    let init_a = {
        let mut init_lo = vec![F::zero(); k_pad * cfg.n];
        for g in 0..num_gates {
            init_lo[g * cfg.n..(g + 1) * cfg.n].copy_from_slice(&initials[g][..cfg.n]);
        }
        PackedTable::new(c_vars + g_bits, width, init_lo)
            .map_err(convert)?
            .evaluate(&q_poly_gate)
            .map_err(convert)?
    };
    let a_final_at_q: Vec<F> = init_a
        .iter()
        .zip(&a_final_sum_eval)
        .map(|(&i, &s)| i + s)
        .collect();

    let init_b0_at_q = {
        let mut init_b0s = vec![F::zero(); k_pad * width];
        for g in 0..num_gates {
            init_b0s[g * width] = initials[g][cfg.n];
        }
        let v = PackedTable::new(g_bits, width, init_b0s)
            .map_err(convert)?
            .evaluate(&q_fin_gate)
            .map_err(convert)?;
        stacked_pp.normalize_values(v)
    };
    let b0_expected = {
        let mut b0_diff = vec![F::zero(); k_pad * width];
        for g in 0..num_gates {
            b0_diff[g * width] = final_acc_b0s[g] - initials[g][cfg.n];
        }
        let v = PackedTable::new(g_bits, width, b0_diff)
            .map_err(convert)?
            .evaluate(&q_fin_gate)
            .map_err(convert)?;
        stacked_pp.normalize_values(v)
    };

    // 5. Open CONSTANT `19` stacked witness tables (`60` physical rows!) in ONE Role-0 opening,
    //    plus ONE tiny opening of the `16` preprocessed `br_key` tables (`num_vars = 19`)!
    let t_open = Instant::now();
    let has_lift = stacked_layout_pair.is_some();
    let mut witness_stages: Vec<DeferredStageClaim<F>> = Vec::with_capacity(7);

    // Stage 1: Hadamard Virtual-NTT on `co_stacked[0..2d+1]`
    witness_stages.push(DeferredStageClaim {
        table_indices: (0..2 * d + 1).collect(),
        queries: had_queries_stacked,
        values_per_table: stacked_coeff_ntt_values,
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 2: Stacked Multiplicative-GKR on `co_stacked[0..2d]` + `borrows_stacked`
    let gkr_slot_map: Vec<usize> = (0..2 * d).chain(2 * d + 1..gate_witness_len).collect();
    let gkr_indices: Vec<usize> = gkr_claims
        .0
        .iter()
        .map(|&idx| gkr_slot_map[idx])
        .collect();
    witness_stages.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: gkr_claims.1,
        values_per_table: gkr_claims.2,
        ntt_poly_size: None,
    });
    // Stage 3: Prefix-Sum Monomial `co_stacked[2d]` at `gt_queries` (Virtual-NTT)
    witness_stages.push(DeferredStageClaim {
        table_indices: vec![2 * d],
        queries: gt_queries,
        values_per_table: vec![monomial.co2d_gt_ntt_values.clone()],
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 4: Prefix-Sum Monomial `co_stacked[0..d]` at `q_h0` (Virtual-NTT)
    witness_stages.push(DeferredStageClaim {
        table_indices: (0..d).collect(),
        queries: vec![q_h0],
        values_per_table: monomial
            .digit_a_ntt_values
            .iter()
            .map(|v| vec![v.clone()])
            .collect(),
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 5: Prefix-Sum Monomial `co_stacked[d..2d]` at `q_h1` (Virtual-NTT)
    witness_stages.push(DeferredStageClaim {
        table_indices: (d..2 * d).collect(),
        queries: vec![q_h1],
        values_per_table: monomial
            .digit_b_ntt_values
            .iter()
            .map(|v| vec![v.clone()])
            .collect(),
        ntt_poly_size: Some(cfg.n),
    });
    // Stage 6: Wave-7 Zero-Acc wire handoff (`a_final` + `b_final[0]`) on `co_stacked[2d]`
    witness_stages.push(DeferredStageClaim {
        table_indices: vec![2 * d],
        queries: vec![q_fin_a, q_fin_b0],
        values_per_table: vec![vec![a_final_sum_eval.clone(), b0_expected]],
        ntt_poly_size: None,
    });
    if !has_lift {
        let id = Matrix::identity(width).map_err(convert)?;
        let neg_id =
            Matrix::new(width, id.values().iter().map(|v: &F| -*v).collect()).map_err(convert)?;
        let mut q_diff: Vec<MatrixPair<F>> = (0..stacked_pp.num_vars() - 1)
            .map(|_| {
                challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 half_dup q", width))
                    .map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;
        q_diff.push(MatrixPair {
            zero: id,
            one: neg_id,
        });
        witness_stages.push(DeferredStageClaim {
            table_indices: (0..2 * d).collect(),
            queries: vec![q_diff],
            values_per_table: vec![vec![vec![F::zero(); width]]; 2 * d],
            ntt_poly_size: None,
        });
    }

    let witness_roots: Vec<&Commitment<H::Output>> = stacked_commits.iter().collect();
    let witness_state_refs: Vec<&P::State> = stacked_states.iter().collect();
    let role0_witness_opening = if let Some((full_padded, half_dup)) = &stacked_layout_pair {
        let mut layouts = Vec::with_capacity(gate_witness_len);
        layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        layouts.push(full_padded.clone());
        layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        stacked_pp
            .open_deferred_multi_root_with_layouts(
                &mut trans,
                &witness_roots,
                &witness_state_refs,
                &witness_stages,
                &layouts,
            )
            .map_err(convert)?
    } else {
        stacked_pp
            .open_deferred_multi_root(
                &mut trans,
                &witness_roots,
                &witness_state_refs,
                &witness_stages,
            )
            .map_err(convert)?
    };
    P::drop_states(stacked_states);

    // Open preprocessed shared `br_key` (and embedded `ks_key` if Wave-10 cross-role static-key
    // batching is active: 3 total WHIR openings instead of 4!).
    let out_as: Vec<&[F]> = out_as_owned.iter().map(Vec::as_slice).collect();
    let out_bs: Vec<F> = out_bs_owned;
    let (role0_key_opening, key_switches, ks_ext_query, ks_target_at_q) =
        if let Some(ks_emb) = setup.ks_embedded_oracle(pp.key) {
            stats.role0_opening += t_open.elapsed();
            // 6a. Wave-7 Hypercube-Stacked Zero-Acc Role-2 Key-Switch (deferring `ks_key` opening!)
            let t_ks = Instant::now();
            let (key_switches, deferred_prod_queries, ks_ext_query, ks_target_at_q) =
                if zero_wire_mode {
                    final_stage::gkr::prove_hypercube_ks_zero_acc_committed_zero_wire::<
                        F,
                        EF,
                        H,
                        P,
                        R,
                    >(
                        &mut trans,
                        &pp.final_stage,
                        setup.switching_key(),
                        ks_committed,
                        &out_as,
                        &out_bs,
                        &final_acc_b0s,
                        &q_fin_poly,
                        &q_fin_gate,
                        &q_fin_half,
                        &a_final_at_q,
                        true,
                        rng,
                    )
                    .map_err(convert)?
                } else {
                    let (ks, dpq) =
                        final_stage::gkr::prove_hypercube_ks_zero_acc_committed::<F, EF, H, P, R>(
                            &mut trans,
                            &pp.final_stage,
                            setup.switching_key(),
                            ks_committed,
                            &out_as,
                            &out_bs,
                            &final_acc_b0s,
                            &q_fin_poly,
                            &q_fin_gate,
                            &q_fin_half,
                            &a_final_at_q,
                            true,
                            rng,
                        )
                        .map_err(convert)?;
                    (ks, dpq, Vec::new(), Vec::new())
                };
            stats.key_switch += t_ks.elapsed();

            // 6b. Open `br_key` (`0..2d`) + embedded `ks_key` (`2d`) TOGETHER in ONE WHIR opening!
            let t_key_open = Instant::now();
            let prod_queries = deferred_prod_queries
                .ok_or_else(|| error("missing deferred ks_key queries in batched-key mode"))?;
            let d_ks = key_switches.product_key_values.len();
            let lifted_ks_queries =
                lift_ks_key_queries(&prod_queries, d_ks, pp.key.num_vars(), width)?;
            let flat_ks_values: Vec<Vec<F>> = key_switches
                .product_key_values
                .iter()
                .flat_map(|per_table| per_table.iter().cloned())
                .collect();
            let mut key_roots: Vec<&Commitment<H::Output>> =
                key.iter().map(|k| k.commitment).collect();
            let mut key_states: Vec<&P::State> = key.iter().map(|k| k.state).collect();
            key_roots.push(ks_emb.commitment);
            key_states.push(ks_emb.state);
            let key_stages = vec![
                DeferredStageClaim {
                    table_indices: (0..2 * d).collect(),
                    queries: had_queries,
                    values_per_table: had_key_values,
                    ntt_poly_size: None,
                },
                DeferredStageClaim {
                    table_indices: vec![2 * d],
                    queries: lifted_ks_queries,
                    values_per_table: vec![flat_ks_values],
                    ntt_poly_size: None,
                },
            ];
            let role0_key_opening = if let Some((full_padded, _)) = &key_layout_pair {
                let num_rows = pp.key.lift_logical_rows().unwrap();
                let mut key_layouts = vec![full_padded.clone(); 2 * d];
                key_layouts.push(single_first_row_layout(num_rows));
                pp.key
                    .open_deferred_multi_root_with_layouts(
                        &mut trans,
                        &key_roots,
                        &key_states,
                        &key_stages,
                        &key_layouts,
                    )
                    .map_err(convert)?
            } else {
                pp.key
                    .open_deferred_multi_root(&mut trans, &key_roots, &key_states, &key_stages)
                    .map_err(convert)?
            };
            stats.role0_opening += t_key_open.elapsed();
            (role0_key_opening, key_switches, ks_ext_query, ks_target_at_q)
        } else {
            let key_roots: Vec<&Commitment<H::Output>> = key.iter().map(|k| k.commitment).collect();
            let key_states: Vec<&P::State> = key.iter().map(|k| k.state).collect();
            let key_stages = vec![DeferredStageClaim {
                table_indices: (0..2 * d).collect(),
                queries: had_queries,
                values_per_table: had_key_values,
                ntt_poly_size: None,
            }];
            let role0_key_opening = if let Some((full_padded, _)) = &key_layout_pair {
                let key_layouts = vec![full_padded.clone(); 2 * d];
                pp.key
                    .open_deferred_multi_root_with_layouts(
                        &mut trans,
                        &key_roots,
                        &key_states,
                        &key_stages,
                        &key_layouts,
                    )
                    .map_err(convert)?
            } else {
                pp.key
                    .open_deferred_multi_root(&mut trans, &key_roots, &key_states, &key_stages)
                    .map_err(convert)?
            };
            stats.role0_opening += t_open.elapsed();

            let t_ks = Instant::now();
            let (key_switches, ks_ext_query, ks_target_at_q) = if zero_wire_mode {
                let (ks, _, eq, tv) =
                    final_stage::gkr::prove_hypercube_ks_zero_acc_committed_zero_wire::<
                        F,
                        EF,
                        H,
                        P,
                        R,
                    >(
                        &mut trans,
                        &pp.final_stage,
                        setup.switching_key(),
                        ks_committed,
                        &out_as,
                        &out_bs,
                        &final_acc_b0s,
                        &q_fin_poly,
                        &q_fin_gate,
                        &q_fin_half,
                        &a_final_at_q,
                        false,
                        rng,
                    )
                    .map_err(convert)?;
                (ks, eq, tv)
            } else {
                let (ks, _) =
                    final_stage::gkr::prove_hypercube_ks_zero_acc_committed::<F, EF, H, P, R>(
                        &mut trans,
                        &pp.final_stage,
                        setup.switching_key(),
                        ks_committed,
                        &out_as,
                        &out_bs,
                        &final_acc_b0s,
                        &q_fin_poly,
                        &q_fin_gate,
                        &q_fin_half,
                        &a_final_at_q,
                        false,
                        rng,
                    )
                    .map_err(convert)?;
                (ks, Vec::new(), Vec::new())
            };
            stats.key_switch += t_ks.elapsed();
            (role0_key_opening, key_switches, ks_ext_query, ks_target_at_q)
        };
    let _ = timer;

    Ok((
        HypercubeVirtualGkrPayload {
            protocol_version: PROTOCOL_VERSION_GKR_HYPERCUBE,
            num_gates: num_gates as u32,
            stacked_coefficients,
            stacked_borrows,
            final_acc_b0s,
            a_final_sum_eval,
            hadamard,
            decomposition,
            monomial,
            role0_witness_opening,
            role0_key_opening,
            key_switches,
        },
        PrivateInitAux {
            mono_query,
            q_fin_gate,
            ks_ext_query,
            init_ntt_at_q,
            init_b0_at_q,
            delta_at_q,
            ks_target_at_q,
        },
        trans,
    ))
}

/// Verify a `K >= 1` gate **Protocol-18 Hypercube-Stacked** general-LUT TFHE PBS proof!
pub(super) fn verify_hypercube_v18_inner<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[GeneralPbsStatement<F>],
    proof: &HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    let _ = verify_hypercube_v18_inner_core::<F, EF, H, P>(
        pp,
        setup,
        Some(statements),
        None,
        None,
        proof,
        transcript,
    )?;
    Ok(())
}

/// Private-init verifier variant for Wave-11 Server-Private Plaintext-Input ZKP.
#[allow(clippy::too_many_arguments)]
pub(super) fn verify_hypercube_v18_private_init<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    public_input_as: &[&[F]],
    public_outputs: &[(&[F], F)],
    init_ntt_at_q: &[F],
    init_b0_at_q: &[F],
    proof: &HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<
    (
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Transcript<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    let (mono_q, q_fin_gate, _, trans) = verify_hypercube_v18_inner_core::<F, EF, H, P>(
        pp,
        setup,
        None,
        Some((public_input_as, public_outputs, init_ntt_at_q, init_b0_at_q)),
        None,
        proof,
        transcript,
    )?;
    Ok((mono_q, q_fin_gate, trans))
}

/// Zero-wire verifier variant for Wave-11 `ZeroWireWiredV18Proof` (0 internal gate outputs!).
#[allow(clippy::too_many_arguments)]
pub(super) fn verify_hypercube_v18_zero_wire<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    num_gates: usize,
    init_ntt_at_q: &[F],
    init_b0_at_q: &[F],
    delta_at_q: &[F],
    ks_target_at_q: &[F],
    proof: &HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<
    (
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Transcript<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    verify_hypercube_v18_inner_core::<F, EF, H, P>(
        pp,
        setup,
        None,
        None,
        Some((
            num_gates,
            init_ntt_at_q,
            init_b0_at_q,
            delta_at_q,
            ks_target_at_q,
        )),
        proof,
        transcript,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_hypercube_v18_inner_core<F, EF, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
    statements_opt: Option<&[GeneralPbsStatement<F>]>,
    private_verify_opt: Option<(&[&[F]], &[(&[F], F)], &[F], &[F])>,
    zero_wire_opt: Option<(usize, &[F], &[F], &[F], &[F])>,
    proof: &HypercubeVirtualGkrPayload<F, EF, H::Output, P::MultiRootProof>,
    transcript: Option<Transcript<F>>,
) -> Result<
    (
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Transcript<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    use algebra::matrix_weighted::{Matrix, MatrixPair};
    use sumcheck::packed::challenge_pair;
    use sumcheck::packed_zero;

    let num_gates = match (statements_opt, private_verify_opt, zero_wire_opt) {
        (Some(s), None, None) => s.len(),
        (None, Some((ia, po, _, _)), None) if ia.len() == po.len() => ia.len(),
        (None, None, Some((ng, _, _, _, _))) => ng,
        _ => {
            return Err(error(
                "v18 PBS verify invalid statement/private_init/zero_wire configuration",
            ));
        }
    };
    if proof.protocol_version != PROTOCOL_VERSION_GKR_HYPERCUBE
        || num_gates == 0
        || proof.num_gates as usize != num_gates
    {
        return Err(error("v18 PBS version or gate count mismatch"));
    }
    validate::<F, EF, H, P>(pp, setup)?;
    check_uniform_role0_context::<F, H, P>(pp)?;
    let cfg = &setup.config;
    let width = pp.coefficients.width();
    let decomp_cfg = cfg.decomposition::<F>()?;
    let d = decomp_cfg.num_digits::<F>().map_err(convert)?;
    let radix = usize_to_field_pbs::<F>(decomp_cfg.radix().map_err(convert)?);
    let goldilocks_1bit = decomp::canonical::gkr::is_goldilocks_radix8::<F>(&decomp_cfg);
    let borrow_len = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    let gate_witness_len = 2 * d + 1 + borrow_len;
    let acc_shape = acc::Shape::new(cfg.n, cfg.lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();
    let c_vars = (cfg.n / width).ilog2() as usize;
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let zk_mode = pp.coefficients.is_zk_blinding();

    if proof.stacked_coefficients.len() != 2 * d + 1
        || proof.stacked_borrows.len() != borrow_len
        || proof.final_acc_b0s.len() != num_gates
        || proof.a_final_sum_eval.len() != width
    {
        return Err(error("v18 proof commitment or accumulator count mismatch"));
    }

    let stacked_pp = pp
        .coefficients
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("backend does not support Protocol-18 hypercube stacking"))?
        .map_err(convert)?;
    let stacked_helper = pp
        .helper
        .clone_with_extra_logical_vars(g_bits)
        .ok_or_else(|| error("helper backend does not support Protocol-18 hypercube stacking"))?
        .map_err(convert)?;

    let (plans_opt, initials_opt, out_as_owned, out_bs_owned, normalized_stmts_opt, norm_priv_pub_opt) =
        if let Some(statements) = statements_opt {
            let normalized_stmts: Vec<GeneralPbsStatement<F>> = statements
                .iter()
                .map(|s| normalize_general_statement::<F, H, P>(pp.coefficients, s))
                .collect();
            let mut plans = Vec::with_capacity(num_gates);
            let mut initials = Vec::with_capacity(num_gates);
            let mut out_as = Vec::with_capacity(num_gates);
            let mut out_bs = Vec::with_capacity(num_gates);
            for ns in &normalized_stmts {
                let (plan, initial) = public_inputs_general(cfg, ns)?;
                plans.push(plan);
                initials.push(initial);
                out_as.push(ns.output_a.clone());
                out_bs.push(ns.output_b);
            }
            (
                Some(plans),
                Some(initials),
                out_as,
                out_bs,
                Some(normalized_stmts),
                None,
            )
        } else if let Some((pub_ia, pub_out, _, _)) = private_verify_opt {
            let mut plans = Vec::with_capacity(num_gates);
            let mut norm_ia = Vec::with_capacity(num_gates);
            let mut out_as = Vec::with_capacity(num_gates);
            let mut out_bs = Vec::with_capacity(num_gates);
            for g in 0..num_gates {
                let ia = pp.coefficients.normalize_values(pub_ia[g].to_vec());
                let oa = pp.coefficients.normalize_values(pub_out[g].0.to_vec());
                let ob = pp.coefficients.normalize_values(vec![pub_out[g].1])[0];
                if ia.len() != cfg.lwe || oa.len() != cfg.lwe {
                    return Err(error("v18 private_init verify dimensions mismatch"));
                }
                plans.push(mono::Plan::from_field_mask(cfg.n, &ia).map_err(convert)?);
                norm_ia.push(ia);
                out_as.push(oa);
                out_bs.push(ob);
            }
            (Some(plans), None, out_as, out_bs, None, Some(norm_ia))
        } else {
            (None, None, Vec::new(), Vec::new(), None, None)
        };
    pp.coefficients
        .validate_values(&proof.final_acc_b0s)
        .map_err(convert)?;
    stacked_pp
        .validate_values(&proof.a_final_sum_eval)
        .map_err(convert)?;

    let mut trans = transcript.unwrap_or_else(Transcript::new);
    if zero_wire_opt.is_some() {
        trans.append_message(
            b"HasteBoots v18 hypercube-stacked zero-wire v1",
            &(
                PROTOCOL_VERSION_GKR_HYPERCUBE,
                num_gates as u32,
                EF::D as u64,
                zk_mode,
                setup,
                contexts::<F, H, P>(pp)?,
                stacked_pp.context().map_err(convert)?,
                proof.stacked_coefficients.as_slice(),
                proof.stacked_borrows.as_slice(),
                proof.key_switches.ks_stacked_coefficients.as_slice(),
                proof.key_switches.ks_stacked_borrows.as_slice(),
                proof.final_acc_b0s.as_slice(),
            ),
        );
    } else if let Some(normalized_stmts) = &normalized_stmts_opt {
        trans.append_message(
            b"HasteBoots v18 hypercube-stacked multi-pbs v2",
            &(
                PROTOCOL_VERSION_GKR_HYPERCUBE,
                num_gates as u32,
                EF::D as u64,
                zk_mode,
                setup,
                contexts::<F, H, P>(pp)?,
                stacked_pp.context().map_err(convert)?,
                normalized_stmts,
                proof.stacked_coefficients.as_slice(),
                proof.stacked_borrows.as_slice(),
                proof.key_switches.ks_stacked_coefficients.as_slice(),
                proof.key_switches.ks_stacked_borrows.as_slice(),
                proof.final_acc_b0s.as_slice(),
            ),
        );
    } else {
        let norm_ia = norm_priv_pub_opt.as_ref().unwrap();
        trans.append_message(
            b"HasteBoots v18 hypercube-stacked private-init v1",
            &(
                PROTOCOL_VERSION_GKR_HYPERCUBE,
                num_gates as u32,
                EF::D as u64,
                zk_mode,
                setup,
                contexts::<F, H, P>(pp)?,
                stacked_pp.context().map_err(convert)?,
                norm_ia,
                &out_as_owned,
                &out_bs_owned,
                proof.stacked_coefficients.as_slice(),
                proof.stacked_borrows.as_slice(),
                proof.key_switches.ks_stacked_coefficients.as_slice(),
                proof.key_switches.ks_stacked_borrows.as_slice(),
                proof.final_acc_b0s.as_slice(),
            ),
        );
    }

    // 1. Verify Shared-Key Folded Hadamard
    let tau_powers = build_role0_fold_tau_powers(&mut trans, num_gates, EF::D);
    let num_folds = tau_powers.len();
    let eval_num_vars = pp.evaluations.num_vars();
    let had_shape = shape(eval_num_vars, width, 2 * d);
    if proof.hadamard.checks.len() != num_folds
        || proof.hadamard.key_values.len() != 2 * d
        || proof.hadamard.key_values.iter().any(|kv| kv.len() != num_folds)
        || proof.hadamard.stacked_coeff_ntt_values.len() != 2 * d + 1
        || proof
            .hadamard
            .stacked_coeff_ntt_values
            .iter()
            .any(|cv| cv.len() != num_folds)
    {
        return Err(error("v18 hadamard proof shape mismatch"));
    }
    for kv in &proof.hadamard.key_values {
        for v in kv {
            pp.key.validate_values(v).map_err(convert)?;
        }
    }
    for cv in &proof.hadamard.stacked_coeff_ntt_values {
        for v in cv {
            stacked_pp.validate_values(v).map_err(convert)?;
        }
    }

    let mut had_queries = Vec::with_capacity(num_folds);
    let mut had_queries_stacked = Vec::with_capacity(num_folds);
    for c in 0..num_folds {
        let tau = if num_gates > 1 { tau_powers[c][1] } else { F::one() };
        let subclaim = packed_zero::verify(&mut trans, &had_shape, &proof.hadamard.checks[c])
            .map_err(convert)?;
        let mut terminals = Vec::with_capacity(4 * d + 1);
        for i in 0..2 * d {
            terminals.push(proof.hadamard.stacked_coeff_ntt_values[i][c].clone());
            terminals.push(proof.hadamard.key_values[i][c].clone());
        }
        terminals.push(proof.hadamard.stacked_coeff_ntt_values[2 * d][c].clone());
        subclaim.check(&had_shape, &terminals).map_err(convert)?;
        let q_stacked =
            expand_hadamard_query_with_tau(&subclaim.query, c_vars, g_bits, width, tau)?;
        had_queries.push(subclaim.query);
        had_queries_stacked.push(q_stacked);
    }
    trans.append_message(
        b"HasteBoots v18 hypercube hadamard evals",
        &(
            &proof.hadamard.key_values,
            &proof.hadamard.stacked_coeff_ntt_values,
        ),
    );

    // 2. Verify ONE Hypercube-Stacked Role-0 Multiplicative-GKR!
    let mut stacked_commits: Vec<&Commitment<H::Output>> = Vec::with_capacity(gate_witness_len);
    stacked_commits.extend(proof.stacked_coefficients.iter());
    stacked_commits.extend(proof.stacked_borrows.iter());
    let gkr_slot_map: Vec<usize> = (0..2 * d).chain(2 * d + 1..gate_witness_len).collect();
    let gkr_verifiers: Vec<CanonicalVerifierOracle<'_, H::Output, P>> = gkr_slot_map
        .iter()
        .map(|&slot| CanonicalVerifierOracle {
            parameters: &stacked_pp,
            commitment: stacked_commits[slot],
        })
        .collect();
    let gkr_claims = match (&proof.decomposition, zk_mode) {
        (HypercubeDecompProof::Plain(p), false) => {
            decomp::canonical::gkr::verify_hypercube_stacked_virtual_deferred::<F, EF, H, P>(
                &mut trans,
                &decomp_cfg,
                &stacked_helper,
                &gkr_verifiers,
                k_pad,
                p,
            )
            .map_err(convert)?
        }
        (HypercubeDecompProof::ZkMasked(p), true) => {
            decomp::canonical::gkr::verify_hypercube_stacked_virtual_zk_masked_deferred::<
                F,
                EF,
                H,
                P,
            >(
                &mut trans,
                &decomp_cfg,
                &stacked_helper,
                &gkr_verifiers,
                k_pad,
                p,
            )
            .map_err(convert)?
        }
        _ => return Err(error("v18 decomposition ZK mode mismatch")),
    };

    // 3. Verify Hypercube-Stacked Prefix-Sum Monomial Proof
    let init_refs_opt: Option<Vec<&[F]>> = initials_opt
        .as_ref()
        .map(|v| v.iter().map(Vec::as_slice).collect());
    let init_ntt_ov = private_verify_opt
        .map(|(_, _, ntt_v, _)| ntt_v)
        .or_else(|| zero_wire_opt.map(|(_, ntt_v, _, _, _)| ntt_v));
    let delta_ov = zero_wire_opt.map(|(_, _, _, d_v, _)| d_v);
    let zw_shape = zero_wire_opt.map(|(ng, _, _, _, _)| (ng, cfg.n, padded_rounds, cfg.lwe));
    let (gt_queries, q_h0, q_h1, mono_query) =
        mono::canonical::verify_hypercube_prefix_monomial_with_overrides::<F, H, P>(
            &mut trans,
            plans_opt.as_deref(),
            zw_shape,
            init_refs_opt.as_deref(),
            init_ntt_ov,
            delta_ov,
            &stacked_pp,
            d,
            radix,
            &proof.monomial,
        )
        .map_err(convert)?;

    // 4. Wave-7 Zero-Acc Wire Elimination targets on `co_stacked[2d]`
    let q_fin_poly: Vec<MatrixPair<F>> = (0..c_vars)
        .map(|_| {
            challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 final_acc poly q", width))
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let q_fin_gate: Vec<MatrixPair<F>> = (0..g_bits)
        .map(|_| {
            challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 final_acc gate q", width))
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let q_fin_half =
        challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 final_acc half q", width))
            .map_err(convert)?;

    let id = Matrix::identity(width).map_err(convert)?;
    let zero_mat = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let mut p0_vals = vec![F::zero(); width * width];
    p0_vals[0] = F::one();
    let p0_mat = Matrix::new(width, p0_vals).map_err(convert)?;
    let e0_half = MatrixPair {
        zero: id.clone(),
        one: zero_mat.clone(),
    };
    let e1_half = MatrixPair {
        zero: zero_mat.clone(),
        one: id.clone(),
    };
    let mut e0_poly_lane0 = Vec::with_capacity(c_vars);
    e0_poly_lane0.push(MatrixPair {
        zero: p0_mat,
        one: zero_mat.clone(),
    });
    for _ in 1..c_vars {
        e0_poly_lane0.push(MatrixPair {
            zero: id.clone(),
            one: zero_mat.clone(),
        });
    }
    let q_fin_a = mono::canonical::hypercube_sum_all_rounds_query(
        cfg.n,
        padded_rounds,
        g_bits,
        width,
        &q_fin_poly,
        &q_fin_gate,
        &e0_half,
    )
    .map_err(convert)?;
    let q_fin_b0 = mono::canonical::hypercube_sum_all_rounds_query(
        cfg.n,
        padded_rounds,
        g_bits,
        width,
        &e0_poly_lane0,
        &q_fin_gate,
        &e1_half,
    )
    .map_err(convert)?;

    let mut q_poly_gate = Vec::with_capacity(c_vars + g_bits);
    q_poly_gate.extend_from_slice(&q_fin_poly);
    q_poly_gate.extend_from_slice(&q_fin_gate);

    trans.append_message(b"HasteBoots v18 a_final_sum_eval", &proof.a_final_sum_eval);

    let init_a = if let Some(initials) = &initials_opt {
        let mut init_lo = vec![F::zero(); k_pad * cfg.n];
        for g in 0..num_gates {
            init_lo[g * cfg.n..(g + 1) * cfg.n].copy_from_slice(&initials[g][..cfg.n]);
        }
        PackedTable::new(c_vars + g_bits, width, init_lo)
            .map_err(convert)?
            .evaluate(&q_poly_gate)
            .map_err(convert)?
    } else {
        vec![F::zero(); width]
    };
    let a_final_at_q: Vec<F> = init_a
        .iter()
        .zip(&proof.a_final_sum_eval)
        .map(|(&i, &s)| i + s)
        .collect();

    let b0_expected = if let Some(initials) = &initials_opt {
        let mut b0_diff = vec![F::zero(); k_pad * width];
        for g in 0..num_gates {
            b0_diff[g * width] = proof.final_acc_b0s[g] - initials[g][cfg.n];
        }
        let v = PackedTable::new(g_bits, width, b0_diff)
            .map_err(convert)?
            .evaluate(&q_fin_gate)
            .map_err(convert)?;
        stacked_pp.normalize_values(v)
    } else {
        let init_b0_ov = private_verify_opt
            .map(|(_, _, _, b0_v)| b0_v)
            .or_else(|| zero_wire_opt.map(|(_, _, b0_v, _, _)| b0_v))
            .ok_or_else(|| error("v18 missing init_b0 override"))?;
        if init_b0_ov.len() != width {
            return Err(error("v18 private_init/zero_wire b0 override width mismatch"));
        }
        stacked_pp.validate_values(init_b0_ov).map_err(convert)?;
        let mut fin_b0s = vec![F::zero(); k_pad * width];
        for g in 0..num_gates {
            fin_b0s[g * width] = proof.final_acc_b0s[g];
        }
        let fin_eval = PackedTable::new(g_bits, width, fin_b0s)
            .map_err(convert)?
            .evaluate(&q_fin_gate)
            .map_err(convert)?;
        let diff: Vec<F> = fin_eval
            .iter()
            .zip(init_b0_ov.iter())
            .map(|(&f, &i)| f - i)
            .collect();
        stacked_pp.normalize_values(diff)
    };

    // 5. Verify Role-0 Witness Opening (`19` tables, `60` physical rows!) + Preprocessed `br_key` Opening
    let has_lift = stacked_pp.lift_logical_rows().is_some();
    let mut witness_stages: Vec<DeferredStageClaim<F>> = Vec::with_capacity(7);
    witness_stages.push(DeferredStageClaim {
        table_indices: (0..2 * d + 1).collect(),
        queries: had_queries_stacked,
        values_per_table: proof.hadamard.stacked_coeff_ntt_values.clone(),
        ntt_poly_size: Some(cfg.n),
    });
    let gkr_indices: Vec<usize> = gkr_claims
        .0
        .iter()
        .map(|&idx| gkr_slot_map[idx])
        .collect();
    witness_stages.push(DeferredStageClaim {
        table_indices: gkr_indices,
        queries: gkr_claims.1,
        values_per_table: gkr_claims.2,
        ntt_poly_size: None,
    });
    witness_stages.push(DeferredStageClaim {
        table_indices: vec![2 * d],
        queries: gt_queries,
        values_per_table: vec![proof.monomial.co2d_gt_ntt_values.clone()],
        ntt_poly_size: Some(cfg.n),
    });
    witness_stages.push(DeferredStageClaim {
        table_indices: (0..d).collect(),
        queries: vec![q_h0],
        values_per_table: proof
            .monomial
            .digit_a_ntt_values
            .iter()
            .map(|v| vec![v.clone()])
            .collect(),
        ntt_poly_size: Some(cfg.n),
    });
    witness_stages.push(DeferredStageClaim {
        table_indices: (d..2 * d).collect(),
        queries: vec![q_h1],
        values_per_table: proof
            .monomial
            .digit_b_ntt_values
            .iter()
            .map(|v| vec![v.clone()])
            .collect(),
        ntt_poly_size: Some(cfg.n),
    });
    witness_stages.push(DeferredStageClaim {
        table_indices: vec![2 * d],
        queries: vec![q_fin_a, q_fin_b0],
        values_per_table: vec![vec![proof.a_final_sum_eval.clone(), b0_expected]],
        ntt_poly_size: None,
    });
    if !has_lift {
        let id = Matrix::identity(width).map_err(convert)?;
        let neg_id =
            Matrix::new(width, id.values().iter().map(|v: &F| -*v).collect()).map_err(convert)?;
        let mut q_diff: Vec<MatrixPair<F>> = (0..stacked_pp.num_vars() - 1)
            .map(|_| {
                challenge_pair(&trans.get_vec_challenge(b"HasteBoots v18 half_dup q", width))
                    .map_err(convert)
            })
            .collect::<Result<Vec<_>, _>>()?;
        q_diff.push(MatrixPair {
            zero: id,
            one: neg_id,
        });
        witness_stages.push(DeferredStageClaim {
            table_indices: (0..2 * d).collect(),
            queries: vec![q_diff],
            values_per_table: vec![vec![vec![F::zero(); width]]; 2 * d],
            ntt_poly_size: None,
        });
    }

    if let Some(num_rows) = stacked_pp.lift_logical_rows() {
        let (full_padded, half_dup) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
        let mut layouts = Vec::with_capacity(gate_witness_len);
        layouts.extend((0..2 * d).map(|_| half_dup.clone()));
        layouts.push(full_padded.clone());
        layouts.extend((0..borrow_len).map(|_| half_dup.clone()));
        stacked_pp
            .verify_deferred_multi_root_with_layouts(
                &mut trans,
                &stacked_commits,
                &witness_stages,
                &layouts,
                &proof.role0_witness_opening,
            )
            .map_err(convert)?;
    } else {
        stacked_pp
            .verify_deferred_multi_root(
                &mut trans,
                &stacked_commits,
                &witness_stages,
                &proof.role0_witness_opening,
            )
            .map_err(convert)?;
    }

    let key = bk::canonical::public_oracles::<F, H, P>(pp.key, &setup.br).map_err(convert)?;
    let out_as: Vec<&[F]> = out_as_owned.iter().map(Vec::as_slice).collect();
    let out_bs: Vec<F> = out_bs_owned;
    if let Some(ks_emb_root) = setup.ks_embedded_in_br() {
        // 6a. Verify Wave-7 Hypercube-Stacked Zero-Acc Role-2 Key-Switch (deferring `ks_key` opening!)
        let (deferred_prod_queries, ks_ext_query) = if let Some((_, _, _, _, ks_ov)) = zero_wire_opt
        {
            final_stage::gkr::verify_hypercube_ks_zero_acc_zero_wire::<F, EF, H, P>(
                &mut trans,
                &pp.final_stage,
                &setup.ks,
                ks_ov,
                &proof.final_acc_b0s,
                &q_fin_poly,
                &q_fin_gate,
                &q_fin_half,
                &a_final_at_q,
                &proof.key_switches,
                true,
            )
            .map_err(convert)?
        } else {
            let dpq = final_stage::gkr::verify_hypercube_ks_zero_acc::<F, EF, H, P>(
                &mut trans,
                &pp.final_stage,
                &setup.ks,
                &out_as,
                &out_bs,
                &proof.final_acc_b0s,
                &q_fin_poly,
                &q_fin_gate,
                &q_fin_half,
                &a_final_at_q,
                &proof.key_switches,
                true,
            )
            .map_err(convert)?;
            (dpq, Vec::new())
        };
        let prod_queries = deferred_prod_queries
            .ok_or_else(|| error("missing deferred ks_key queries in batched-key verify"))?;
        let d_ks = proof.key_switches.product_key_values.len();
        let lifted_ks_queries =
            lift_ks_key_queries(&prod_queries, d_ks, pp.key.num_vars(), width)?;
        let flat_ks_values: Vec<Vec<F>> = proof
            .key_switches
            .product_key_values
            .iter()
            .flat_map(|per_table| per_table.iter().cloned())
            .collect();
        let mut key_roots: Vec<&Commitment<H::Output>> = key.iter().map(|k| k.commitment).collect();
        key_roots.push(ks_emb_root);
        let key_stages = vec![
            DeferredStageClaim {
                table_indices: (0..2 * d).collect(),
                queries: had_queries,
                values_per_table: proof.hadamard.key_values.clone(),
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: vec![2 * d],
                queries: lifted_ks_queries,
                values_per_table: vec![flat_ks_values],
                ntt_poly_size: None,
            },
        ];
        if let Some(num_rows) = pp.key.lift_logical_rows() {
            let (full_padded, _) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
            let mut key_layouts = vec![full_padded; 2 * d];
            key_layouts.push(single_first_row_layout(num_rows));
            pp.key
                .verify_deferred_multi_root_with_layouts(
                    &mut trans,
                    &key_roots,
                    &key_stages,
                    &key_layouts,
                    &proof.role0_key_opening,
                )
                .map_err(convert)?;
        } else {
            pp.key
                .verify_deferred_multi_root(
                    &mut trans,
                    &key_roots,
                    &key_stages,
                    &proof.role0_key_opening,
                )
                .map_err(convert)?;
        }
        Ok((mono_query, q_fin_gate, ks_ext_query, trans))
    } else {
        let key_roots: Vec<&Commitment<H::Output>> = key.iter().map(|k| k.commitment).collect();
        let key_stages = vec![DeferredStageClaim {
            table_indices: (0..2 * d).collect(),
            queries: had_queries,
            values_per_table: proof.hadamard.key_values.clone(),
            ntt_poly_size: None,
        }];
        if let Some(num_rows) = pp.key.lift_logical_rows() {
            let (full_padded, _) = LiftRowLayout::pbs_padded_pair(cfg.lwe, num_rows);
            let key_layouts = vec![full_padded; 2 * d];
            pp.key
                .verify_deferred_multi_root_with_layouts(
                    &mut trans,
                    &key_roots,
                    &key_stages,
                    &key_layouts,
                    &proof.role0_key_opening,
                )
                .map_err(convert)?;
        } else {
            pp.key
                .verify_deferred_multi_root(
                    &mut trans,
                    &key_roots,
                    &key_stages,
                    &proof.role0_key_opening,
                )
                .map_err(convert)?;
        }

        // 6. Verify Wave-7 Hypercube-Stacked Zero-Acc Role-2 Key-Switch!
        let ks_ext_query = if let Some((_, _, _, _, ks_ov)) = zero_wire_opt {
            let (_, eq) = final_stage::gkr::verify_hypercube_ks_zero_acc_zero_wire::<F, EF, H, P>(
                &mut trans,
                &pp.final_stage,
                &setup.ks,
                ks_ov,
                &proof.final_acc_b0s,
                &q_fin_poly,
                &q_fin_gate,
                &q_fin_half,
                &a_final_at_q,
                &proof.key_switches,
                false,
            )
            .map_err(convert)?;
            eq
        } else {
            final_stage::gkr::verify_hypercube_ks_zero_acc::<F, EF, H, P>(
                &mut trans,
                &pp.final_stage,
                &setup.ks,
                &out_as,
                &out_bs,
                &proof.final_acc_b0s,
                &q_fin_poly,
                &q_fin_gate,
                &q_fin_half,
                &a_final_at_q,
                &proof.key_switches,
                false,
            )
            .map_err(convert)?;
            Vec::new()
        };
        Ok((mono_query, q_fin_gate, ks_ext_query, trans))
    }
}

#[cfg(test)]
mod audit;

/// Complete version-11 PBS with shared canonical comparisons.
pub mod shared;
/// Profile-bound SHA-512 / framed-SHAKE256 complete PBS version 12.
pub mod classical;
/// Wave-11 Server-Private Plaintext-Input ZKP for Protocol-18/19 (`--zk --batchfold --beep`).
pub mod private_plaintext;
/// Wave-11 True Zero-Wire `--wired` DAG proof (`0` internal gate outputs!).
pub mod zero_wire;
/// Wave-12 Composed Zero-Wire DAG with Server-Private Primary Inputs & Private Gate Kinds (LUTs).
pub mod private_circuit;
/// Wave-13 Zero-Wire DAG with Arbitrary Server-Private LUT Polynomial Entries (`NTT(X^{-rot}) * NTT(LUT)`).
pub mod private_lut;
/// Wave-13 Self-Describing Versioned Proof Envelope & Chunked Streaming Trace Helper.
pub mod envelope;
