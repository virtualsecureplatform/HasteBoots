//! Public rotation products authenticated by a statically selected PCS backend.
//! Derived evaluation roots are constrained by NTT checks against original
//! coefficient roots. Public algebra remains non-hiding.
use super::*;
use crate::packed_oracle::{CanonicalProverOracle, CanonicalVerifierOracle};
use pcs::matrix_weighted::backend::CanonicalPcs;
use rand::{CryptoRng, Rng};

/// Two linked NTT roots, their transforms, and the public rotation identity.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F, O, B, S> {
    pub evaluations: Vec<Commitment<O>>,
    pub ntt: Vec<packed_ntt::CanonicalProof<F, B>>,
    pub product: ZeroProof<F>,
    pub values: Vec<Vec<F>>,
    pub openings: Vec<S>,
}
fn bind<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if coefficients.len() != 2 {
        return Err(error("expected input/product coefficient roots"));
    }
    let width = evaluation_parameters.width();
    let variables = plan.variables(width)?;
    if evaluation_parameters.num_vars() != variables
        || coefficients
            .iter()
            .any(|s| s.parameters.width() != width || s.parameters.num_vars() != variables)
    {
        return Err(error("canonical rotation table shape"));
    }
    let root = ntt_table::<F>(plan.polynomial_size)?.root();
    let contexts = coefficients
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    trans.append_message(
        b"packed canonical backend expected monomial product v1",
        &(
            plan,
            root,
            evaluation_parameters.context().map_err(convert)?,
            contexts,
        ),
    );
    Ok(())
}
fn transform<F: NTTField>(plan: &Plan, table: &PackedTable<F>) -> Result<PackedTable<F>, Error> {
    table.validate().map_err(convert)?;
    ntt_table::<F>(plan.polynomial_size)?;
    let mut values = table.values().to_vec();
    values
        .par_chunks_exact_mut(plan.polynomial_size)
        .try_for_each(|poly| {
            if poly.iter().all(|v| v.is_zero()) {
                return Ok(());
            }
            F::get_ntt_table(plan.polynomial_size.ilog2())
                .map_err(convert)?
                .transform_slice(poly);
            Ok::<(), Error>(())
        })?;
    PackedTable::new(table.num_vars(), table.width(), values).map_err(convert)
}
/// Commit both derived evaluation tables with private randomness, then link them
/// to actual retained coefficient sources. Trusted parameters set reuse budgets.
pub fn prove<F, H, P, R>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
    rng: &mut R,
) -> Result<Proof<F, H::Output, P::BatchProof, P::SingleProof>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, states): (Vec<_>, Vec<_>) = tables
        .iter()
        .map(|t| evaluation_parameters.commit(t, rng).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip();
    drop(tables);
    trans.append_message(b"public canonical monomial NTT roots", &evaluations);
    let oracles: Vec<_> = evaluations
        .iter()
        .zip(&states)
        .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
            parameters: evaluation_parameters,
            commitment,
            state,
        })
        .collect();
    let ntt_shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
            .map_err(convert)?;
    let ntt = (0..2)
        .map(|i| {
            packed_ntt::prove_canonical::<F, H, P>(trans, &ntt_shape, coefficients[i], &oracles[i])
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let public_table = plan.table::<F>(width)?;
    let factors = [oracles[0].table(), &public_table, oracles[1].table()];
    let (product, subclaim, terminals) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
            .map_err(convert)?;
    let values = vec![
        evaluation_parameters.normalize_values(terminals[0].clone()),
        evaluation_parameters.normalize_values(terminals[2].clone()),
    ];
    subclaim
        .check(
            &shape,
            &[
                values[0].clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                values[1].clone(),
            ],
        )
        .map_err(convert)?;
    let openings = oracles
        .iter()
        .zip(&values)
        .map(|(s, v)| {
            evaluation_parameters
                .open(trans, s.commitment, s.state, &subclaim.query, v)
                .map_err(convert)
        })
        .collect::<Result<_, _>>()?;
    Ok(Proof {
        evaluations,
        ntt,
        product,
        values,
        openings,
    })
}
/// Verify both original-source NTT links and the caller's exact public rotations.
/// Evaluation parameters are trusted caller inputs, never proof metadata.
pub fn verify<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &Proof<F, H::Output, P::BatchProof, P::SingleProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    if proof.evaluations.len() != 2
        || proof.ntt.len() != 2
        || proof.values.len() != 2
        || proof.openings.len() != 2
        || proof
            .values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("monomial proof counts"));
    }
    for value in &proof.values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    trans.append_message(b"public canonical monomial NTT roots", &proof.evaluations);
    let oracles: Vec<_> = proof
        .evaluations
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: evaluation_parameters,
            commitment,
        })
        .collect();
    let ntt_shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
            .map_err(convert)?;
    for i in 0..2 {
        packed_ntt::verify_canonical::<F, H, P>(
            trans,
            &ntt_shape,
            &coefficients[i],
            &oracles[i],
            &proof.ntt[i],
        )
        .map_err(convert)?;
    }
    let shape = product_shape(
        evaluation_parameters.num_vars(),
        evaluation_parameters.width(),
    );
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    subclaim
        .check(
            &shape,
            &[
                proof.values[0].clone(),
                evaluation_parameters.normalize_values(
                    plan.evaluate(evaluation_parameters.width(), &subclaim.query)?,
                ),
                proof.values[1].clone(),
            ],
        )
        .map_err(convert)?;
    for i in 0..2 {
        evaluation_parameters
            .verify(
                trans,
                oracles[i].commitment,
                &subclaim.query,
                &proof.values[i],
                &proof.openings[i],
            )
            .map_err(convert)?;
    }
    Ok(())
}

/// Multi-root batched monomial proof: 1 joint evaluation tree, 1 batched NTT proof,
/// and 1 multi-root product opening (cutting 4 Role-0 WHIR proofs and 1 Merkle tree).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedProof<F, O, M> {
    pub evaluations: Vec<Commitment<O>>,
    pub ntt: packed_ntt::BatchedCanonicalProof<F, M>,
    pub product: ZeroProof<F>,
    pub values: Vec<Vec<F>>,
    pub opening: M,
}

/// Prove monomial rotations using joint-tree commit + batched NTT + multi-root opening.
pub fn prove_batched<F, H, P, R>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
    rng: &mut R,
) -> Result<BatchedProof<F, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, states) = evaluation_parameters
        .commit_group(&tables, rng)
        .map_err(convert)?;
    drop(tables);
    trans.append_message(b"public canonical monomial NTT roots", &evaluations);
    let oracles: Vec<_> = evaluations
        .iter()
        .zip(&states)
        .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
            parameters: evaluation_parameters,
            commitment,
            state,
        })
        .collect();
    let co_oracles: Vec<_> = coefficients
        .iter()
        .map(|c| CanonicalProverOracle::<F, H, P> {
            parameters: c.parameters,
            commitment: c.commitment,
            state: c.state,
        })
        .collect();
    let ntt_shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
            .map_err(convert)?;
    let ntt =
        packed_ntt::prove_batched_canonical::<F, H, P>(trans, &ntt_shape, &co_oracles, &oracles)
            .map_err(convert)?;
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let public_table = plan.table::<F>(width)?;
    let factors = [oracles[0].table(), &public_table, oracles[1].table()];
    let (product, subclaim, terminals) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
            .map_err(convert)?;
    let values = vec![
        evaluation_parameters.normalize_values(terminals[0].clone()),
        evaluation_parameters.normalize_values(terminals[2].clone()),
    ];
    subclaim
        .check(
            &shape,
            &[
                values[0].clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                values[1].clone(),
            ],
        )
        .map_err(convert)?;
    let roots = [oracles[0].commitment, oracles[1].commitment];
    let st_refs = [oracles[0].state, oracles[1].state];
    let values_per_root = vec![vec![values[0].clone()], vec![values[1].clone()]];
    let opening = evaluation_parameters
        .open_multi_root(trans, &roots, &st_refs, &[subclaim.query], &values_per_root)
        .map_err(convert)?;
    Ok(BatchedProof {
        evaluations,
        ntt,
        product,
        values,
        opening,
    })
}

/// Verify a multi-root batched monomial rotation proof.
pub fn verify_batched<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &BatchedProof<F, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    if proof.evaluations.len() != 2
        || proof.values.len() != 2
        || proof
            .values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("batched monomial proof counts"));
    }
    for value in &proof.values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    trans.append_message(b"public canonical monomial NTT roots", &proof.evaluations);
    let oracles: Vec<_> = proof
        .evaluations
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: evaluation_parameters,
            commitment,
        })
        .collect();
    let ntt_shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
            .map_err(convert)?;
    packed_ntt::verify_batched_canonical::<F, H, P>(
        trans,
        &ntt_shape,
        coefficients,
        &oracles,
        &proof.ntt,
    )
    .map_err(convert)?;
    let shape = product_shape(
        evaluation_parameters.num_vars(),
        evaluation_parameters.width(),
    );
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    subclaim
        .check(
            &shape,
            &[
                proof.values[0].clone(),
                evaluation_parameters.normalize_values(
                    plan.evaluate(evaluation_parameters.width(), &subclaim.query)?,
                ),
                proof.values[1].clone(),
            ],
        )
        .map_err(convert)?;
    let roots = [oracles[0].commitment, oracles[1].commitment];
    let values_per_root = vec![vec![proof.values[0].clone()], vec![proof.values[1].clone()]];
    evaluation_parameters
        .verify_multi_root(
            trans,
            &roots,
            &[subclaim.query],
            &values_per_root,
            &proof.opening,
        )
        .map_err(convert)
}

/// Deferred opening claims emitted by monomial NTT and monomial product stages:
/// `(ntt_claims_for_[co0, co1, ev0, ev1], prod_claims_for_[ev0, ev1])`.
pub type DeferredClaims<F> = (
    packed_ntt::DeferredClaims<F>,
    (Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>, Vec<Vec<Vec<F>>>),
);

/// Prove monomial rotations WITHOUT executing Role-0 PCS openings yet, returning the
/// committed `evaluations` states so the caller can open them in one deferred Role-0 proof.
pub fn prove_deferred<F, H, P, R>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
    eval_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    rng: &mut R,
) -> Result<(BatchedProof<F, H::Output, ()>, Vec<P::State>, DeferredClaims<F>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, states) = if let Some(layout) = eval_layout {
        let layouts = vec![layout.clone(); tables.len()];
        evaluation_parameters
            .commit_group_with_layouts(&tables, &layouts, rng)
            .map_err(convert)?
    } else {
        evaluation_parameters
            .commit_group(&tables, rng)
            .map_err(convert)?
    };
    drop(tables);
    trans.append_message(b"public canonical monomial NTT roots", &evaluations);
    let (ntt, ntt_claims, product, values, prod_query) = {
        let oracles: Vec<_> = evaluations
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: evaluation_parameters,
                commitment,
                state,
            })
            .collect();
        let co_oracles: Vec<_> = coefficients
            .iter()
            .map(|c| CanonicalProverOracle::<F, H, P> {
                parameters: c.parameters,
                commitment: c.commitment,
                state: c.state,
            })
            .collect();
        let ntt_shape =
            packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
                .map_err(convert)?;
        let (ntt, ntt_claims) =
            packed_ntt::prove_deferred_canonical::<F, H, P>(trans, &ntt_shape, &co_oracles, &oracles)
                .map_err(convert)?;
        let width = evaluation_parameters.width();
        let shape = product_shape(evaluation_parameters.num_vars(), width);
        let public_table = plan.table::<F>(width)?;
        let factors = [oracles[0].table(), &public_table, oracles[1].table()];
        let (product, subclaim, terminals) =
            packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
                .map_err(convert)?;
        let values = vec![
            evaluation_parameters.normalize_values(terminals[0].clone()),
            evaluation_parameters.normalize_values(terminals[2].clone()),
        ];
        subclaim
            .check(
                &shape,
                &[
                    values[0].clone(),
                    evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                    values[1].clone(),
                ],
            )
            .map_err(convert)?;
        (ntt, ntt_claims, product, values, subclaim.query)
    };
    let prod_values_per_root = vec![vec![values[0].clone()], vec![values[1].clone()]];
    Ok((
        BatchedProof {
            evaluations,
            ntt,
            product,
            values,
            opening: (),
        },
        states,
        (ntt_claims, (vec![prod_query], prod_values_per_root)),
    ))
}

/// Verify the algebraic NTT & product ZeroCheck parts of a deferred monomial proof,
/// returning deferred opening claims for `[co0, co1, ev0, ev1]` and `[ev0, ev1]`.
pub fn verify_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &BatchedProof<F, H::Output, ()>,
) -> Result<DeferredClaims<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    if proof.evaluations.len() != 2
        || proof.values.len() != 2
        || proof
            .values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("batched monomial proof counts"));
    }
    for value in &proof.values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    trans.append_message(b"public canonical monomial NTT roots", &proof.evaluations);
    let oracles: Vec<_> = proof
        .evaluations
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: evaluation_parameters,
            commitment,
        })
        .collect();
    let ntt_shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
            .map_err(convert)?;
    let ntt_claims = packed_ntt::verify_deferred_canonical::<F, H, P>(
        trans,
        &ntt_shape,
        coefficients,
        &oracles,
        &proof.ntt,
    )
    .map_err(convert)?;
    let shape = product_shape(
        evaluation_parameters.num_vars(),
        evaluation_parameters.width(),
    );
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    subclaim
        .check(
            &shape,
            &[
                proof.values[0].clone(),
                evaluation_parameters.normalize_values(
                    plan.evaluate(evaluation_parameters.width(), &subclaim.query)?,
                ),
                proof.values[1].clone(),
            ],
        )
        .map_err(convert)?;
    let prod_values_per_root = vec![vec![proof.values[0].clone()], vec![proof.values[1].clone()]];
    Ok((ntt_claims, (vec![subclaim.query], prod_values_per_root)))
}

/// Deferred ZK-masked monomial proof (`Protocol-14`): hides every round polynomial of
/// `product` via a committed `PackedZeroMask` authenticated by ZK-WHIR.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkDeferredProof<F: algebra::Field, EF: algebra::Field, O> {
    pub evaluations: Vec<Commitment<O>>,
    pub ntt: packed_ntt::BatchedCanonicalProof<F, ()>,
    pub product: ZeroProof<F>,
    pub product_mask: crate::packed_relation::PackedZeroMaskOpening<F, EF, O>,
    pub values: Vec<Vec<F>>,
}

/// Prove monomial rotations in Protocol-14 ZK mode (ZK-masked `product` ZeroCheck) with
/// deferred Role-0 PCS opening.
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
    eval_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    rng: &mut R,
) -> Result<(ZkDeferredProof<F, EF, H::Output>, Vec<P::State>, DeferredClaims<F>), Error>
where
    F: NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (evaluations, states) = if let Some(layout) = eval_layout {
        let layouts = vec![layout.clone(); tables.len()];
        evaluation_parameters
            .commit_group_with_layouts(&tables, &layouts, rng)
            .map_err(convert)?
    } else {
        evaluation_parameters
            .commit_group(&tables, rng)
            .map_err(convert)?
    };
    drop(tables);
    trans.append_message(b"public canonical monomial NTT roots", &evaluations);
    let (ntt, ntt_claims, product, product_mask, values, prod_query) = {
        let oracles: Vec<_> = evaluations
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: evaluation_parameters,
                commitment,
                state,
            })
            .collect();
        let co_oracles: Vec<_> = coefficients
            .iter()
            .map(|c| CanonicalProverOracle::<F, H, P> {
                parameters: c.parameters,
                commitment: c.commitment,
                state: c.state,
            })
            .collect();
        let ntt_shape =
            packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
                .map_err(convert)?;
        let (ntt, ntt_claims) =
            packed_ntt::prove_deferred_canonical::<F, H, P>(trans, &ntt_shape, &co_oracles, &oracles)
                .map_err(convert)?;
        let width = evaluation_parameters.width();
        let shape = product_shape(evaluation_parameters.num_vars(), width);
        let public_table = plan.table::<F>(width)?;
        let factors = [oracles[0].table(), &public_table, oracles[1].table()];
        let (product, subclaim, terminals, product_mask) =
            crate::packed_relation::prove_masked_zero_with_whir::<F, EF, H, R>(
                trans,
                &shape,
                &factors,
                blowup,
                initial_queries,
                pow_bits,
                rng,
            )
            .map_err(convert)?;
        let values = vec![
            evaluation_parameters.normalize_values(terminals[0].clone()),
            evaluation_parameters.normalize_values(terminals[2].clone()),
        ];
        (ntt, ntt_claims, product, product_mask, values, subclaim.query)
    };
    let prod_values_per_root = vec![vec![values[0].clone()], vec![values[1].clone()]];
    Ok((
        ZkDeferredProof {
            evaluations,
            ntt,
            product,
            product_mask,
            values,
        },
        states,
        (ntt_claims, (vec![prod_query], prod_values_per_root)),
    ))
}

/// Verify deferred Protocol-14 ZK-masked monomial rotation proof.
#[allow(clippy::too_many_arguments)]
pub fn verify_deferred_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    proof: &ZkDeferredProof<F, EF, H::Output>,
) -> Result<DeferredClaims<F>, Error>
where
    F: NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    if proof.evaluations.len() != 2
        || proof.values.len() != 2
        || proof
            .values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("zk deferred monomial proof counts"));
    }
    for value in &proof.values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    trans.append_message(b"public canonical monomial NTT roots", &proof.evaluations);
    let oracles: Vec<_> = proof
        .evaluations
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: evaluation_parameters,
            commitment,
        })
        .collect();
    let ntt_shape =
        packed_ntt::Shape::new_canonical::<F, H, P>(evaluation_parameters, plan.polynomial_size)
            .map_err(convert)?;
    let ntt_claims = packed_ntt::verify_deferred_canonical::<F, H, P>(
        trans,
        &ntt_shape,
        coefficients,
        &oracles,
        &proof.ntt,
    )
    .map_err(convert)?;
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let subclaim = crate::packed_relation::verify_masked_zero_with_whir::<F, EF, H, _>(
        trans,
        &shape,
        &proof.product,
        &proof.product_mask,
        |query| {
            Ok(vec![
                proof.values[0].clone(),
                evaluation_parameters.normalize_values(
                    plan.evaluate(width, query)
                        .map_err(|e| crate::packed_relation::Error(e.to_string()))?,
                ),
                proof.values[1].clone(),
            ])
        },
        blowup,
        initial_queries,
        pow_bits,
    )
    .map_err(convert)?;
    let prod_values_per_root = vec![vec![proof.values[0].clone()], vec![proof.values[1].clone()]];
    Ok((ntt_claims, (vec![subclaim.query], prod_values_per_root)))
}

/// Virtual-NTT deferred monomial proof (`Protocol-13`): ZERO committed `mono_ev` tables and
/// ZERO `packed_ntt` proof — the deferred Role-0 opening folds `NTT_N^T` directly into the
/// weight vector over the committed coefficient roots `ac[0..2]`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualDeferredProof<F> {
    pub product: ZeroProof<F>,
    pub values: Vec<Vec<F>>,
}

/// Virtual-NTT deferred ZK-masked monomial proof (`Protocol-14`): ZERO committed `mono_ev`
/// tables and ZERO `packed_ntt` proof, with `PackedZeroMask` hiding every round of `product`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualZkDeferredProof<F: algebra::Field, EF: algebra::Field, O> {
    pub product: ZeroProof<F>,
    pub product_mask: crate::packed_relation::PackedZeroMaskOpening<F, EF, O>,
    pub values: Vec<Vec<F>>,
}

/// Prove monomial rotations via Virtual-NTT (`Protocol-13`), returning deferred claims
/// `(queries, values_per_root)` for `[ac[0], ac[1]]` under `ntt_poly_size = Some(plan.polynomial_size)`.
pub fn prove_virtual_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<(VirtualDeferredProof<F>, crate::packed_relation::DeferredClaims<F>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    trans.append_message(b"virtual-ntt monomial product v1", &());
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let public_table = plan.table::<F>(width)?;
    let factors = [&tables[0], &public_table, &tables[1]];
    let (product, subclaim, terminals) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
            .map_err(convert)?;
    let values = vec![
        evaluation_parameters.normalize_values(terminals[0].clone()),
        evaluation_parameters.normalize_values(terminals[2].clone()),
    ];
    subclaim
        .check(
            &shape,
            &[
                values[0].clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                values[1].clone(),
            ],
        )
        .map_err(convert)?;
    trans.append_message(b"virtual-ntt monomial terminal values v1", &values);
    let values_per_root = vec![vec![values[0].clone()], vec![values[1].clone()]];
    Ok((
        VirtualDeferredProof { product, values },
        (vec![subclaim.query], values_per_root),
    ))
}

/// Verify Virtual-NTT deferred monomial rotations (`Protocol-13`), returning deferred claims
/// for `[ac[0], ac[1]]` under `ntt_poly_size = Some(plan.polynomial_size)`.
pub fn verify_virtual_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &VirtualDeferredProof<F>,
) -> Result<crate::packed_relation::DeferredClaims<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    trans.append_message(b"virtual-ntt monomial product v1", &());
    if proof.values.len() != 2
        || proof
            .values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("virtual monomial proof counts"));
    }
    for value in &proof.values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    subclaim
        .check(
            &shape,
            &[
                proof.values[0].clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                proof.values[1].clone(),
            ],
        )
        .map_err(convert)?;
    trans.append_message(b"virtual-ntt monomial terminal values v1", &proof.values);
    let values_per_root = vec![vec![proof.values[0].clone()], vec![proof.values[1].clone()]];
    Ok((vec![subclaim.query], values_per_root))
}

/// Prove Virtual-NTT ZK-masked monomial rotations (`Protocol-14`), returning deferred claims
/// for `[ac[0], ac[1]]` under `ntt_poly_size = Some(plan.polynomial_size)`.
#[allow(clippy::too_many_arguments)]
pub fn prove_virtual_deferred_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    rng: &mut R,
) -> Result<
    (
        VirtualZkDeferredProof<F, EF, H::Output>,
        crate::packed_relation::DeferredClaims<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    trans.append_message(b"virtual-ntt zk monomial product v1", &());
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let public_table = plan.table::<F>(width)?;
    let factors = [&tables[0], &public_table, &tables[1]];
    let (product, subclaim, terminals, product_mask) =
        crate::packed_relation::prove_masked_zero_with_whir::<F, EF, H, R>(
            trans,
            &shape,
            &factors,
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )
        .map_err(convert)?;
    let values = vec![
        evaluation_parameters.normalize_values(terminals[0].clone()),
        evaluation_parameters.normalize_values(terminals[2].clone()),
    ];
    trans.append_message(b"virtual-ntt zk monomial terminal values v1", &values);
    let values_per_root = vec![vec![values[0].clone()], vec![values[1].clone()]];
    Ok((
        VirtualZkDeferredProof {
            product,
            product_mask,
            values,
        },
        (vec![subclaim.query], values_per_root),
    ))
}

/// Verify Virtual-NTT ZK-masked monomial rotations (`Protocol-14`), returning deferred claims
/// for `[ac[0], ac[1]]` under `ntt_poly_size = Some(plan.polynomial_size)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_virtual_deferred_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
    proof: &VirtualZkDeferredProof<F, EF, H::Output>,
) -> Result<crate::packed_relation::DeferredClaims<F>, Error>
where
    F: NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    trans.append_message(b"virtual-ntt zk monomial product v1", &());
    if proof.values.len() != 2
        || proof
            .values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("virtual zk monomial proof counts"));
    }
    for value in &proof.values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let subclaim = crate::packed_relation::verify_masked_zero_with_whir::<F, EF, H, _>(
        trans,
        &shape,
        &proof.product,
        &proof.product_mask,
        |query| {
            Ok(vec![
                proof.values[0].clone(),
                evaluation_parameters.normalize_values(
                    plan.evaluate(width, query)
                        .map_err(|e| crate::packed_relation::Error(e.to_string()))?,
                ),
                proof.values[1].clone(),
            ])
        },
        blowup,
        initial_queries,
        pow_bits,
    )
    .map_err(convert)?;
    trans.append_message(b"virtual-ntt zk monomial terminal values v1", &proof.values);
    let values_per_root = vec![vec![proof.values[0].clone()], vec![proof.values[1].clone()]];
    Ok((vec![subclaim.query], values_per_root))
}

/// Full-transcript HVZK (`z_IP = 0`) Virtual-NTT deferred monomial rotation proof (`Protocol-14` Step 6):
/// hides both terminal vectors with OTPs from `aux_mask` and verifies the purely linear terminal
/// equation inside the single batched `AuxZk` proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualHvzkDeferredProof<F> {
    pub product: ZeroProof<F>,
    pub masked_values: Vec<Vec<F>>,
}

/// Prove Virtual-NTT full-transcript HVZK monomial rotations (`Protocol-14` Step 6).
pub fn prove_virtual_deferred_hvzk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
) -> Result<
    (
        VirtualHvzkDeferredProof<F>,
        crate::packed_relation::ProverBlindedDeferredClaims<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::{AuxExpr, add_packed_zero_mask_lane};
    use sumcheck::packed_zero::zk_mask;

    let public: Vec<_> = coefficients.iter().map(|s| s.verifier()).collect();
    bind::<F, H, P>(trans, plan, evaluation_parameters, &public)?;
    trans.append_message(b"virtual-ntt hvzk monomial product v1", &());
    let tables = coefficients
        .iter()
        .map(|s| {
            let table = s.table();
            if table.num_vars() != evaluation_parameters.num_vars()
                || table.width() != evaluation_parameters.width()
            {
                return Err(error("coefficient table shape"));
            }
            transform(plan, table)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let public_table = plan.table::<F>(width)?;
    let factors = [&tables[0], &public_table, &tables[1]];

    let (mask_off, mask) = aux.alloc_packed_zero_mask(&shape).map_err(convert)?;
    trans.append_message(b"virtual-ntt hvzk monomial mask offset v1", &(mask_off as u64));
    let (product, subclaim, terminals, _mask_final, chal) =
        zk_mask::prove_with_mask(trans, &shape, &factors, &mask).map_err(convert)?;

    let v0 = evaluation_parameters.normalize_values(terminals[0].clone());
    let v1 = evaluation_parameters.normalize_values(terminals[2].clone());
    let pub_val = evaluation_parameters
        .normalize_values(plan.evaluate(width, &subclaim.query)?);

    let s0 = aux.blind_base_vec(&v0).map_err(convert)?;
    let s1 = aux.blind_base_vec(&v1).map_err(convert)?;
    let masked_values = vec![s0.masked.clone(), s1.masked.clone()];
    trans.append_message(b"virtual-ntt hvzk monomial masked values v1", &masked_values);

    // Purely LINEAR terminal equation per lane: `eq[l] * (pub[l] * v0[l] - v1[l]) + mask_final[l] - expected[l] == 0`.
    for lane in 0..width {
        let eq_l = EF::from_base(subclaim.equality[lane]);
        let mut expr = AuxExpr::constant(-EF::from_base(subclaim.expected[lane]));
        expr.add_unmasked_base(eq_l * EF::from_base(pub_val[lane]), s0.masked[lane], s0.offset + lane);
        expr.add_unmasked_base(-eq_l, s1.masked[lane], s1.offset + lane);
        add_packed_zero_mask_lane::<F, EF>(&mut expr, EF::one(), mask_off, &shape, &chal, lane)
            .map_err(convert)?;
        aux.add_zero_eq(expr);
    }

    let real_per_root = vec![vec![v0], vec![v1]];
    let masked_per_root = vec![vec![s0.masked], vec![s1.masked]];
    let offsets_per_root = vec![vec![s0.offset], vec![s1.offset]];
    Ok((
        VirtualHvzkDeferredProof {
            product,
            masked_values,
        },
        (vec![subclaim.query], real_per_root, masked_per_root, offsets_per_root),
    ))
}

/// Verify Virtual-NTT full-transcript HVZK monomial rotations (`Protocol-14` Step 6).
pub fn verify_virtual_deferred_hvzk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &VirtualHvzkDeferredProof<F>,
) -> Result<crate::packed_relation::VerifierBlindedDeferredClaims<F>, Error>
where
    F: NTTField + Serialize,
    EF: algebra::AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::zk_aux::{AuxExpr, add_packed_zero_mask_lane};
    use sumcheck::packed_zero::zk_mask;

    bind::<F, H, P>(trans, plan, evaluation_parameters, coefficients)?;
    trans.append_message(b"virtual-ntt hvzk monomial product v1", &());
    if proof.masked_values.len() != 2
        || proof
            .masked_values
            .iter()
            .any(|v| v.len() != evaluation_parameters.width())
    {
        return Err(error("virtual hvzk monomial proof counts"));
    }
    for value in &proof.masked_values {
        evaluation_parameters
            .validate_values(value)
            .map_err(convert)?;
    }
    let width = evaluation_parameters.width();
    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let mask_off = aux.alloc_packed_zero_mask(&shape).map_err(convert)?;
    trans.append_message(b"virtual-ntt hvzk monomial mask offset v1", &(mask_off as u64));
    let (subclaim, chal) =
        zk_mask::verify_with_mask(trans, &shape, &proof.product).map_err(convert)?;

    let pub_val = evaluation_parameters
        .normalize_values(plan.evaluate(width, &subclaim.query)?);
    let s0 = aux
        .register_blinded_base_vec(proof.masked_values[0].clone())
        .map_err(convert)?;
    let s1 = aux
        .register_blinded_base_vec(proof.masked_values[1].clone())
        .map_err(convert)?;
    trans.append_message(
        b"virtual-ntt hvzk monomial masked values v1",
        &proof.masked_values,
    );

    for lane in 0..width {
        let eq_l = EF::from_base(subclaim.equality[lane]);
        let mut expr = AuxExpr::constant(-EF::from_base(subclaim.expected[lane]));
        expr.add_unmasked_base(eq_l * EF::from_base(pub_val[lane]), s0.masked[lane], s0.offset + lane);
        expr.add_unmasked_base(-eq_l, s1.masked[lane], s1.offset + lane);
        add_packed_zero_mask_lane::<F, EF>(&mut expr, EF::one(), mask_off, &shape, &chal, lane)
            .map_err(convert)?;
        aux.add_zero_eq(expr);
    }

    let masked_per_root = vec![vec![s0.masked], vec![s1.masked]];
    let offsets_per_root = vec![vec![s0.offset], vec![s1.offset]];
    Ok((vec![subclaim.query], masked_per_root, offsets_per_root))
}

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) mod audit;
