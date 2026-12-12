//! Versioned complete binary NAND PBS composition over canonical PCS backends.
//! This is an experimental proof path, not a whole-proof hiding/security claim.
use super::*;
use crate::packed_oracle::{CanonicalProverOracle, CanonicalVerifierOracle};
use algebra::{AbstractExtensionField, Field};
use ks::canonical::protocol as final_stage;
use pcs::matrix_weighted::backend::CanonicalPcs;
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

#[cfg(test)]
mod audit;

/// Complete version-11 PBS with shared canonical comparisons.
pub mod shared;
/// Profile-bound SHA-512 / framed-SHAKE256 complete PBS version 12.
pub mod classical;
