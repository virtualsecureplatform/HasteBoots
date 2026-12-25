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
    let exp_vars = evaluation_parameters.num_vars();
    let width = evaluation_parameters.width();
    let shape = product_shape(exp_vars, width);
    let raw_tables: Vec<&PackedTable<F>> = coefficients.iter().map(|s| s.table()).collect();
    for &table in &raw_tables {
        if table.num_vars() != exp_vars || table.width() != width {
            return Err(error("coefficient table shape"));
        }
    }
    let (tables_res, public_table_res) = rayon::join(
        || {
            raw_tables
                .par_iter()
                .map(|&table| transform(plan, table))
                .collect::<Result<Vec<_>, _>>()
        },
        || plan.table::<F>(width),
    );
    let tables = tables_res?;
    let public_table = public_table_res?;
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

/// Virtual-CMux + Virtual-NTT deferred monomial proof (`Protocol-16`):
/// Eliminates the committed `MONOMIAL_PRODUCT` (`ac[1]`) table completely by expressing
/// `ac[1] := ac[0] + [sum_{j=0}^{d-1} B^j half_0(co[j]), sum_{j=0}^{d-1} B^j half_0(co[d+j])]`
/// directly in the NTT domain and projecting `subclaim.query` onto `(ac[0], co[0..d], co[d..2d])`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualCmuxDeferredProof<F> {
    pub product: ZeroProof<F>,
    /// `NTT(ac[0])(q)` (`width` scalars).
    pub input_acc_ntt_value: Vec<F>,
    /// `NTT(co[j])(q_h0)` for `j in 0..d` (`d` vectors of `width` scalars).
    pub digit_a_ntt_values: Vec<Vec<F>>,
    /// `NTT(co[d+j])(q_h1)` for `j in 0..d` (`d` vectors of `width` scalars).
    pub digit_b_ntt_values: Vec<Vec<F>>,
}

/// Deferred Virtual-NTT claims `(ac0_claims, digits_a_claims, digits_b_claims)` emitted by `VirtualCmuxDeferredProof`,
/// all evaluated under `ntt_poly_size = Some(plan.polynomial_size())`.
pub type VirtualCmuxMonoClaims<F> = (
    crate::packed_relation::DeferredClaims<F>,
    crate::packed_relation::DeferredClaims<F>,
    crate::packed_relation::DeferredClaims<F>,
);

#[allow(clippy::too_many_arguments)]
fn bind_virtual_cmux<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    ac0: &CanonicalVerifierOracle<'_, H::Output, P>,
    digits_a: &[CanonicalVerifierOracle<'_, H::Output, P>],
    digits_b: &[CanonicalVerifierOracle<'_, H::Output, P>],
    radix: F,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if digits_a.is_empty() || digits_a.len() != digits_b.len() {
        return Err(error("expected matching non-empty digit slices for virtual-cmux monomial"));
    }
    let width = evaluation_parameters.width();
    let variables = plan.variables(width)?;
    if evaluation_parameters.num_vars() != variables
        || ac0.parameters.width() != width
        || ac0.parameters.num_vars() != variables
        || digits_a
            .iter()
            .chain(digits_b.iter())
            .any(|s| s.parameters.width() != width || s.parameters.num_vars() != variables)
    {
        return Err(error("virtual-cmux canonical rotation table shape"));
    }
    let root = ntt_table::<F>(plan.polynomial_size)?.root();
    let ac0_ctx = (ac0.parameters.context().map_err(convert)?, ac0.commitment);
    let da_ctx = digits_a
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    let db_ctx = digits_b
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    trans.append_message(
        b"HasteBoots virtual-cmux monomial product v16",
        &(
            plan,
            root,
            radix,
            evaluation_parameters.context().map_err(convert)?,
            ac0_ctx,
            da_ctx,
            db_ctx,
        ),
    );
    Ok(())
}

fn project_half_queries<F: NTTField>(
    width: usize,
    query: &[MatrixPair<F>],
) -> Result<(Vec<MatrixPair<F>>, Vec<MatrixPair<F>>), Error> {
    use algebra::matrix_weighted::Matrix;
    let last = query
        .last()
        .ok_or_else(|| error("missing top half variable in monomial query"))?;
    let zero_mat = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let mut q_h0 = query.to_vec();
    *q_h0.last_mut().unwrap() = MatrixPair {
        zero: last.zero.clone(),
        one: zero_mat.clone(),
    };
    let mut q_h1 = query.to_vec();
    *q_h1.last_mut().unwrap() = MatrixPair {
        zero: last.one.clone(),
        one: zero_mat,
    };
    Ok((q_h0, q_h1))
}

fn reconstruct_virtual_monomial_terminal<F: NTTField>(
    width: usize,
    radix: F,
    v0: &[F],
    digits_a: &[Vec<F>],
    digits_b: &[Vec<F>],
) -> Vec<F> {
    let mut v1 = v0.to_vec();
    let mut power = F::one();
    for (da, db) in digits_a.iter().zip(digits_b.iter()) {
        for lane in 0..width {
            v1[lane] += power * (da[lane] + db[lane]);
        }
        power *= radix;
    }
    v1
}

/// Prove Virtual-CMux + Virtual-NTT monomial rotations (`Protocol-16`), reusing the already-transformed
/// digit NTT tables `digits_a_ev` and `digits_b_ev` from Hadamard so ONLY `ac[0]` is NTT-transformed!
#[allow(clippy::too_many_arguments)]
pub fn prove_virtual_cmux_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    ac0: &CanonicalProverOracle<'_, F, H, P>,
    digits_a_co: &[&CanonicalProverOracle<'_, F, H, P>],
    digits_b_co: &[&CanonicalProverOracle<'_, F, H, P>],
    digits_a_ev: &[PackedTable<F>],
    digits_b_ev: &[PackedTable<F>],
    radix: F,
) -> Result<(VirtualCmuxDeferredProof<F>, VirtualCmuxMonoClaims<F>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let ac0_pub = ac0.verifier();
    let da_pub: Vec<_> = digits_a_co.iter().map(|s| s.verifier()).collect();
    let db_pub: Vec<_> = digits_b_co.iter().map(|s| s.verifier()).collect();
    bind_virtual_cmux::<F, H, P>(
        trans,
        plan,
        evaluation_parameters,
        &ac0_pub,
        &da_pub,
        &db_pub,
        radix,
    )?;
    let d = digits_a_co.len();
    if digits_a_ev.len() != d || digits_b_ev.len() != d {
        return Err(error("virtual-cmux precomputed digit NTT count mismatch"));
    }
    let exp_vars = evaluation_parameters.num_vars();
    let width = evaluation_parameters.width();
    let shape = product_shape(exp_vars, width);
    let ac0_table = ac0.table();
    if ac0_table.num_vars() != exp_vars || ac0_table.width() != width {
        return Err(error("virtual-cmux ac0 table shape"));
    }

    let (ntt_ac0_res, public_table_res) =
        rayon::join(|| transform(plan, ac0_table), || plan.table::<F>(width));
    let ntt_ac0 = ntt_ac0_res?;
    let public_table = public_table_res?;

    // Build `ntt_ac1 = ntt_ac0 + [sum B^j half_0(NTT(co[j])), sum B^j half_0(NTT(co[d+j]))]` in parallel!
    let total_len = ntt_ac0.values().len();
    let half = total_len / 2;
    let mut powers = Vec::with_capacity(d);
    let mut p = F::one();
    for _ in 0..d {
        powers.push(p);
        p *= radix;
    }
    let mut ntt_ac1_vals = ntt_ac0.values().to_vec();
    {
        let (lo_dst, hi_dst) = ntt_ac1_vals.split_at_mut(half);
        let da_slices: Vec<&[F]> = digits_a_ev.iter().map(|t| &t.values()[..half]).collect();
        let db_slices: Vec<&[F]> = digits_b_ev.iter().map(|t| &t.values()[..half]).collect();
        rayon::join(
            || {
                lo_dst
                    .par_chunks_mut(4096)
                    .enumerate()
                    .for_each(|(ci, dst)| {
                        let base_idx = ci * 4096;
                        for (j, &pw) in powers.iter().enumerate() {
                            let src = &da_slices[j][base_idx..base_idx + dst.len()];
                            for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                *o += pw * s;
                            }
                        }
                    });
            },
            || {
                hi_dst
                    .par_chunks_mut(4096)
                    .enumerate()
                    .for_each(|(ci, dst)| {
                        let base_idx = ci * 4096;
                        for (j, &pw) in powers.iter().enumerate() {
                            let src = &db_slices[j][base_idx..base_idx + dst.len()];
                            for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                *o += pw * s;
                            }
                        }
                    });
            },
        );
    }
    let ntt_ac1 = PackedTable::new(exp_vars, width, ntt_ac1_vals).map_err(convert)?;

    let factors = [&ntt_ac0, &public_table, &ntt_ac1];
    let (product, subclaim, terminals) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
            .map_err(convert)?;
    drop(ntt_ac1);
    drop(ntt_ac0);
    drop(public_table);

    let input_acc_ntt_value = evaluation_parameters.normalize_values(terminals[0].clone());
    let (q_h0, q_h1) = project_half_queries(width, &subclaim.query)?;
    let (da_res, db_res) = rayon::join(
        || {
            digits_a_ev
                .par_iter()
                .map(|t| t.evaluate(&q_h0).map_err(convert))
                .collect::<Result<Vec<_>, _>>()
        },
        || {
            digits_b_ev
                .par_iter()
                .map(|t| t.evaluate(&q_h1).map_err(convert))
                .collect::<Result<Vec<_>, _>>()
        },
    );
    let digit_a_ntt_values: Vec<Vec<F>> = da_res?
        .into_iter()
        .map(|v| evaluation_parameters.normalize_values(v))
        .collect();
    let digit_b_ntt_values: Vec<Vec<F>> = db_res?
        .into_iter()
        .map(|v| evaluation_parameters.normalize_values(v))
        .collect();

    let v1 = evaluation_parameters.normalize_values(reconstruct_virtual_monomial_terminal(
        width,
        radix,
        &input_acc_ntt_value,
        &digit_a_ntt_values,
        &digit_b_ntt_values,
    ));
    subclaim
        .check(
            &shape,
            &[
                input_acc_ntt_value.clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                v1,
            ],
        )
        .map_err(convert)?;
    trans.append_message(
        b"virtual-cmux monomial terminal values v16",
        &(
            &input_acc_ntt_value,
            &digit_a_ntt_values,
            &digit_b_ntt_values,
        ),
    );

    let ac0_claims = (vec![subclaim.query], vec![vec![input_acc_ntt_value.clone()]]);
    let da_claims = (
        vec![q_h0],
        digit_a_ntt_values
            .iter()
            .cloned()
            .map(|v| vec![v])
            .collect(),
    );
    let db_claims = (
        vec![q_h1],
        digit_b_ntt_values
            .iter()
            .cloned()
            .map(|v| vec![v])
            .collect(),
    );
    Ok((
        VirtualCmuxDeferredProof {
            product,
            input_acc_ntt_value,
            digit_a_ntt_values,
            digit_b_ntt_values,
        },
        (ac0_claims, da_claims, db_claims),
    ))
}

/// Verify Virtual-CMux + Virtual-NTT monomial rotations (`Protocol-16`), returning deferred Virtual-NTT
/// claims for `ac[0]`, `co[0..d]`, and `co[d..2d]`.
#[allow(clippy::too_many_arguments)]
pub fn verify_virtual_cmux_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    ac0: &CanonicalVerifierOracle<'_, H::Output, P>,
    digits_a: &[CanonicalVerifierOracle<'_, H::Output, P>],
    digits_b: &[CanonicalVerifierOracle<'_, H::Output, P>],
    radix: F,
    proof: &VirtualCmuxDeferredProof<F>,
) -> Result<VirtualCmuxMonoClaims<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind_virtual_cmux::<F, H, P>(
        trans,
        plan,
        evaluation_parameters,
        ac0,
        digits_a,
        digits_b,
        radix,
    )?;
    let d = digits_a.len();
    let width = evaluation_parameters.width();
    if proof.input_acc_ntt_value.len() != width
        || proof.digit_a_ntt_values.len() != d
        || proof.digit_b_ntt_values.len() != d
        || proof
            .digit_a_ntt_values
            .iter()
            .chain(proof.digit_b_ntt_values.iter())
            .any(|v| v.len() != width)
    {
        return Err(error("virtual-cmux monomial proof counts or widths"));
    }
    evaluation_parameters
        .validate_values(&proof.input_acc_ntt_value)
        .map_err(convert)?;
    for v in proof
        .digit_a_ntt_values
        .iter()
        .chain(proof.digit_b_ntt_values.iter())
    {
        evaluation_parameters.validate_values(v).map_err(convert)?;
    }

    let shape = product_shape(evaluation_parameters.num_vars(), width);
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    let v1 = evaluation_parameters.normalize_values(reconstruct_virtual_monomial_terminal(
        width,
        radix,
        &proof.input_acc_ntt_value,
        &proof.digit_a_ntt_values,
        &proof.digit_b_ntt_values,
    ));
    subclaim
        .check(
            &shape,
            &[
                proof.input_acc_ntt_value.clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                v1,
            ],
        )
        .map_err(convert)?;
    trans.append_message(
        b"virtual-cmux monomial terminal values v16",
        &(
            &proof.input_acc_ntt_value,
            &proof.digit_a_ntt_values,
            &proof.digit_b_ntt_values,
        ),
    );

    let (q_h0, q_h1) = project_half_queries(width, &subclaim.query)?;
    let ac0_claims = (
        vec![subclaim.query],
        vec![vec![proof.input_acc_ntt_value.clone()]],
    );
    let da_claims = (
        vec![q_h0],
        proof
            .digit_a_ntt_values
            .iter()
            .cloned()
            .map(|v| vec![v])
            .collect(),
    );
    let db_claims = (
        vec![q_h1],
        proof
            .digit_b_ntt_values
            .iter()
            .cloned()
            .map(|v| vec![v])
            .collect(),
    );
    Ok((ac0_claims, da_claims, db_claims))
}

/// Precomputed query-side Virtual-NTT functional (`(I ⊗ NTT_N^T)` applied once to the low
/// `log2(N / width)` query variables in ~4 µs), allowing `(I ⊗ NTT_N)(table)` to be evaluated at
/// `query` directly from coefficient-domain `table`s in `< 0.15 ms` WITHOUT running full-table NTTs!
pub struct VirtualNttQueryPlan<F> {
    poly_size: usize,
    width: usize,
    low_vars: usize,
    /// `w_lo_ntt_t[col]` (`col in 0..width`) has length `poly_size`: `<w_lo_ntt_t[col], poly>`
    /// equals `PackedTable::evaluate_slice(low_vars, width, &NTT_N(poly), &query[..low_vars])[col]`.
    w_lo_ntt_t: Vec<Vec<F>>,
    high_pairs: Vec<MatrixPair<F>>,
}

impl<F: NTTField> VirtualNttQueryPlan<F> {
    /// Precompute `(I ⊗ NTT_N^T)` on the low `log2(poly_size / width)` pairs of `query`.
    pub fn new(poly_size: usize, width: usize, query: &[MatrixPair<F>]) -> Result<Self, Error> {
        if !poly_size.is_power_of_two()
            || !width.is_power_of_two()
            || width == 0
            || poly_size < width
        {
            return Err(error("invalid VirtualNttQueryPlan polynomial or width geometry"));
        }
        let low_vars = (poly_size / width).ilog2() as usize;
        if query.len() < low_vars {
            return Err(error("VirtualNttQueryPlan query has fewer variables than poly_size"));
        }
        for pair in query {
            pair.validate(width).map_err(convert)?;
        }
        let log_n = poly_size.ilog2();
        F::init_ntt_table(log_n).map_err(convert)?;
        let native = F::get_ntt_table(log_n).map_err(convert)?;
        let mut n_scalar = F::one();
        for _ in 0..log_n {
            n_scalar = n_scalar + n_scalar;
        }
        let neg_n_scalar = -n_scalar;

        let mut w_lo_ntt_t = Vec::with_capacity(width);
        for lane in 0..width {
            let mut cur = vec![F::zero(); poly_size];
            let mut nxt = vec![F::zero(); poly_size];
            cur[lane] = F::one();
            let mut used = width;
            for i in (0..low_vars).rev() {
                let m0 = query[i].zero.values();
                let m1 = query[i].one.values();
                let mut start = 0usize;
                while start < used {
                    let row = &cur[start..start + width];
                    for j in 0..width {
                        let mut a0 = F::zero();
                        let mut a1 = F::zero();
                        for r in 0..width {
                            let x = row[r];
                            let idx = r * width + j;
                            a0 += x * m0[idx];
                            a1 += x * m1[idx];
                        }
                        let dst_idx = 2 * start + j;
                        nxt[dst_idx] = a0;
                        nxt[dst_idx + width] = a1;
                    }
                    start += width;
                }
                std::mem::swap(&mut cur, &mut nxt);
                used *= 2;
            }
            native.inverse_transform_slice(&mut cur);
            cur[0] *= n_scalar;
            let mut left = 1usize;
            let mut right = poly_size - 1;
            while left <= right {
                let a = cur[left] * neg_n_scalar;
                let b = cur[right] * neg_n_scalar;
                cur[left] = b;
                cur[right] = a;
                left += 1;
                right -= 1;
            }
            w_lo_ntt_t.push(cur);
        }

        Ok(Self {
            poly_size,
            width,
            low_vars,
            w_lo_ntt_t,
            high_pairs: query[low_vars..].to_vec(),
        })
    }

    /// Evaluate `(I ⊗ NTT_N)(coeff_table)` at `self`'s query directly from `coeff_table`,
    /// exploiting trailing zero-padding and `half_dup` structure automatically!
    pub fn evaluate(&self, coeff_table: &PackedTable<F>) -> Result<Vec<F>, Error> {
        let num_vars = coeff_table.num_vars();
        if coeff_table.width() != self.width || num_vars != self.low_vars + self.high_pairs.len() {
            return Err(error("VirtualNttQueryPlan table shape mismatch"));
        }
        let vals = coeff_table.values();
        let num_polys = vals.len() / self.poly_size;
        if num_polys == 1 {
            return Ok((0..self.width)
                .map(|c| F::wide_dot_slice(&self.w_lo_ntt_t[c], vals))
                .collect());
        }

        let hi_vars = self.high_pairs.len();
        let half = vals.len() / 2;
        let is_half_dup =
            hi_vars >= 1 && vals.len() >= 4096 && vals[..half] == vals[half..];
        let mut reduced = vec![F::zero(); num_polys * self.width];
        if is_half_dup {
            let half_polys = num_polys / 2;
            let active_elems = vals[..half]
                .iter()
                .rposition(|v| !v.is_zero())
                .map_or(0, |p| p + 1);
            let active_polys = active_elems.div_ceil(self.poly_size).min(half_polys);
            for p in 0..active_polys {
                let poly = &vals[p * self.poly_size..(p + 1) * self.poly_size];
                for c in 0..self.width {
                    let dot = F::wide_dot_slice(&self.w_lo_ntt_t[c], poly);
                    reduced[p * self.width + c] = dot;
                    reduced[(half_polys + p) * self.width + c] = dot;
                }
            }
        } else {
            let active_elems = if vals.len() >= 4096 {
                vals.iter().rposition(|v| !v.is_zero()).map_or(0, |p| p + 1)
            } else {
                vals.len()
            };
            let active_polys = active_elems.div_ceil(self.poly_size).min(num_polys);
            for p in 0..active_polys {
                let poly = &vals[p * self.poly_size..(p + 1) * self.poly_size];
                for c in 0..self.width {
                    reduced[p * self.width + c] = F::wide_dot_slice(&self.w_lo_ntt_t[c], poly);
                }
            }
        }
        PackedTable::evaluate_slice(hi_vars, self.width, &reduced, &self.high_pairs)
            .map_err(convert)
    }

    /// Evaluate `(I ⊗ NTT_N)` on a compact active `lo_half` `u8` half-duplicated table
    /// without materializing a dense `PackedTable<F>`.
    pub fn evaluate_u8_half_dup(
        &self,
        active_u8: &[u8],
        num_vars: usize,
    ) -> Result<Vec<F>, Error> {
        if num_vars != self.low_vars + self.high_pairs.len() {
            return Err(error("VirtualNttQueryPlan compact u8 shape mismatch"));
        }
        let total_len = (1usize << num_vars) * self.width;
        let num_polys = total_len / self.poly_size;
        let half_polys = num_polys / 2;
        let hi_vars = self.high_pairs.len();
        let active_polys = (active_u8.len() / self.poly_size).min(half_polys);
        let mut u8_lut = [F::zero(); 256];
        let mut cur = F::zero();
        for slot in &mut u8_lut {
            *slot = cur;
            cur += F::one();
        }
        let mut reduced = vec![F::zero(); num_polys * self.width];
        let mut poly_buf = vec![F::zero(); self.poly_size];
        for p in 0..active_polys {
            let src = &active_u8[p * self.poly_size..(p + 1) * self.poly_size];
            for (dst, &b) in poly_buf.iter_mut().zip(src.iter()) {
                *dst = u8_lut[b as usize];
            }
            for c in 0..self.width {
                let dot = F::wide_dot_slice(&self.w_lo_ntt_t[c], &poly_buf);
                reduced[p * self.width + c] = dot;
                reduced[(half_polys + p) * self.width + c] = dot;
            }
        }
        PackedTable::evaluate_slice(hi_vars, self.width, &reduced, &self.high_pairs)
            .map_err(convert)
    }

    /// Evaluate `(I ⊗ NTT_N)` on a compact active `(lo_active, hi_active)` table
    /// without materializing the zero-padded tail rounds.
    pub fn evaluate_active_halves(
        &self,
        lo_active: &[F],
        hi_active: &[F],
        num_vars: usize,
    ) -> Result<Vec<F>, Error> {
        if num_vars != self.low_vars + self.high_pairs.len() {
            return Err(error("VirtualNttQueryPlan compact halves shape mismatch"));
        }
        let total_len = (1usize << num_vars) * self.width;
        let num_polys = total_len / self.poly_size;
        let half_polys = num_polys / 2;
        let hi_vars = self.high_pairs.len();
        let active_lo_polys = (lo_active.len() / self.poly_size).min(half_polys);
        let active_hi_polys = (hi_active.len() / self.poly_size).min(half_polys);
        let mut reduced = vec![F::zero(); num_polys * self.width];
        for p in 0..active_lo_polys {
            let poly = &lo_active[p * self.poly_size..(p + 1) * self.poly_size];
            for c in 0..self.width {
                reduced[p * self.width + c] = F::wide_dot_slice(&self.w_lo_ntt_t[c], poly);
            }
        }
        for p in 0..active_hi_polys {
            let poly = &hi_active[p * self.poly_size..(p + 1) * self.poly_size];
            for c in 0..self.width {
                reduced[(half_polys + p) * self.width + c] =
                    F::wide_dot_slice(&self.w_lo_ntt_t[c], poly);
            }
        }
        PackedTable::evaluate_slice(hi_vars, self.width, &reduced, &self.high_pairs)
            .map_err(convert)
    }
}

/// Coefficient-domain variant of `prove_virtual_cmux_deferred` (used in `K`-gate fused Multi-PBS
/// where per-gate digit NTTs are NEVER materialized because Hadamard folds across gates):
/// builds `ac1 = ac0 + E` directly in coefficient domain (`< 0.3 ms`), runs ONLY 2 table NTTs
/// (`ac0` and `ac1`), and evaluates `digit_a_ntt_values` / `digit_b_ntt_values` via `VirtualNttQueryPlan`!
#[allow(clippy::too_many_arguments)]
pub fn prove_virtual_cmux_from_coeff_deferred<F, H, P>(
    trans: &mut Transcript<F>,
    plan: &Plan,
    evaluation_parameters: &P,
    ac0: &CanonicalProverOracle<'_, F, H, P>,
    digits_a_co: &[&CanonicalProverOracle<'_, F, H, P>],
    digits_b_co: &[&CanonicalProverOracle<'_, F, H, P>],
    radix: F,
) -> Result<(VirtualCmuxDeferredProof<F>, VirtualCmuxMonoClaims<F>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let ac0_pub = ac0.verifier();
    let da_pub: Vec<_> = digits_a_co.iter().map(|s| s.verifier()).collect();
    let db_pub: Vec<_> = digits_b_co.iter().map(|s| s.verifier()).collect();
    bind_virtual_cmux::<F, H, P>(
        trans,
        plan,
        evaluation_parameters,
        &ac0_pub,
        &da_pub,
        &db_pub,
        radix,
    )?;
    let d = digits_a_co.len();
    let exp_vars = evaluation_parameters.num_vars();
    let width = evaluation_parameters.width();
    let shape = product_shape(exp_vars, width);
    let ac0_table = ac0.table();
    if ac0_table.num_vars() != exp_vars || ac0_table.width() != width {
        return Err(error("virtual-cmux ac0 table shape"));
    }

    // Build `ac1 = ac0 + [sum B^j half_0(co[j]), sum B^j half_0(co[d+j])]` in coefficient domain!
    let total_len = ac0_table.values().len();
    let half = total_len / 2;
    let active_half = plan.rotations().len() * plan.polynomial_size();
    let mut powers = Vec::with_capacity(d);
    let mut p = F::one();
    for _ in 0..d {
        powers.push(p);
        p *= radix;
    }
    let mut ac1_vals = ac0_table.values().to_vec();
    {
        let combine_len = active_half.min(half);
        let (lo_dst, hi_dst) = ac1_vals.split_at_mut(half);
        let da_slices: Vec<&[F]> = digits_a_co
            .iter()
            .map(|s| &s.table().values()[..combine_len])
            .collect();
        let db_slices: Vec<&[F]> = digits_b_co
            .iter()
            .map(|s| &s.table().values()[..combine_len])
            .collect();
        rayon::join(
            || {
                lo_dst[..combine_len]
                    .par_chunks_mut(4096)
                    .enumerate()
                    .for_each(|(ci, dst)| {
                        let base_idx = ci * 4096;
                        for (j, &pw) in powers.iter().enumerate() {
                            let src = &da_slices[j][base_idx..base_idx + dst.len()];
                            for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                *o += pw * s;
                            }
                        }
                    });
            },
            || {
                hi_dst[..combine_len]
                    .par_chunks_mut(4096)
                    .enumerate()
                    .for_each(|(ci, dst)| {
                        let base_idx = ci * 4096;
                        for (j, &pw) in powers.iter().enumerate() {
                            let src = &db_slices[j][base_idx..base_idx + dst.len()];
                            for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                *o += pw * s;
                            }
                        }
                    });
            },
        );
    }
    let ac1_table = PackedTable::new(exp_vars, width, ac1_vals).map_err(convert)?;

    let ((ntt_ac0_res, ntt_ac1_res), public_table_res) = rayon::join(
        || rayon::join(|| transform(plan, ac0_table), || transform(plan, &ac1_table)),
        || plan.table::<F>(width),
    );
    drop(ac1_table);
    let ntt_ac0 = ntt_ac0_res?;
    let ntt_ac1 = ntt_ac1_res?;
    let public_table = public_table_res?;

    let factors = [&ntt_ac0, &public_table, &ntt_ac1];
    let (product, subclaim, terminals) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
            .map_err(convert)?;
    drop((ntt_ac0, ntt_ac1, public_table));

    let input_acc_ntt_value = evaluation_parameters.normalize_values(terminals[0].clone());
    let (q_h0, q_h1) = project_half_queries(width, &subclaim.query)?;
    let poly_size = plan.polynomial_size();
    let plan_h0 = VirtualNttQueryPlan::new(poly_size, width, &q_h0)?;
    let plan_h1 = VirtualNttQueryPlan::new(poly_size, width, &q_h1)?;
    let da_tables: Vec<&PackedTable<F>> = digits_a_co.iter().map(|s| s.table()).collect();
    let db_tables: Vec<&PackedTable<F>> = digits_b_co.iter().map(|s| s.table()).collect();
    let (da_res, db_res) = rayon::join(
        || {
            da_tables
                .par_iter()
                .map(|&t| plan_h0.evaluate(t))
                .collect::<Result<Vec<_>, _>>()
        },
        || {
            db_tables
                .par_iter()
                .map(|&t| plan_h1.evaluate(t))
                .collect::<Result<Vec<_>, _>>()
        },
    );
    let digit_a_ntt_values: Vec<Vec<F>> = da_res?
        .into_iter()
        .map(|v| evaluation_parameters.normalize_values(v))
        .collect();
    let digit_b_ntt_values: Vec<Vec<F>> = db_res?
        .into_iter()
        .map(|v| evaluation_parameters.normalize_values(v))
        .collect();

    let v1 = evaluation_parameters.normalize_values(reconstruct_virtual_monomial_terminal(
        width,
        radix,
        &input_acc_ntt_value,
        &digit_a_ntt_values,
        &digit_b_ntt_values,
    ));
    subclaim
        .check(
            &shape,
            &[
                input_acc_ntt_value.clone(),
                evaluation_parameters.normalize_values(plan.evaluate(width, &subclaim.query)?),
                v1,
            ],
        )
        .map_err(convert)?;
    trans.append_message(
        b"virtual-cmux monomial terminal values v16",
        &(
            &input_acc_ntt_value,
            &digit_a_ntt_values,
            &digit_b_ntt_values,
        ),
    );

    let ac0_claims = (vec![subclaim.query], vec![vec![input_acc_ntt_value.clone()]]);
    let da_claims = (
        vec![q_h0],
        digit_a_ntt_values
            .iter()
            .cloned()
            .map(|v| vec![v])
            .collect(),
    );
    let db_claims = (
        vec![q_h1],
        digit_b_ntt_values
            .iter()
            .cloned()
            .map(|v| vec![v])
            .collect(),
    );
    Ok((
        VirtualCmuxDeferredProof {
            product,
            input_acc_ntt_value,
            digit_a_ntt_values,
            digit_b_ntt_values,
        },
        (ac0_claims, da_claims, db_claims),
    ))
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
    let exp_vars = evaluation_parameters.num_vars();
    let width = evaluation_parameters.width();
    let shape = product_shape(exp_vars, width);
    let raw_tables: Vec<&PackedTable<F>> = coefficients.iter().map(|s| s.table()).collect();
    for &table in &raw_tables {
        if table.num_vars() != exp_vars || table.width() != width {
            return Err(error("coefficient table shape"));
        }
    }
    let (tables_res, public_table_res) = rayon::join(
        || {
            raw_tables
                .par_iter()
                .map(|&table| transform(plan, table))
                .collect::<Result<Vec<_>, _>>()
        },
        || plan.table::<F>(width),
    );
    let tables = tables_res?;
    let public_table = public_table_res?;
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
    let exp_vars = evaluation_parameters.num_vars();
    let width = evaluation_parameters.width();
    let shape = product_shape(exp_vars, width);
    let raw_tables: Vec<&PackedTable<F>> = coefficients.iter().map(|s| s.table()).collect();
    for &table in &raw_tables {
        if table.num_vars() != exp_vars || table.width() != width {
            return Err(error("coefficient table shape"));
        }
    }
    let (tables_res, public_table_res) = rayon::join(
        || {
            raw_tables
                .par_iter()
                .map(|&table| transform(plan, table))
                .collect::<Result<Vec<_>, _>>()
        },
        || plan.table::<F>(width),
    );
    let tables = tables_res?;
    let public_table = public_table_res?;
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

/// Fused cross-gate Prefix-Sum Virtual-Accumulator Monomial Proof (`Protocol-17`, adapted from
/// Auditorus §5.3.2): eliminates `ac[0]` commitment and `VirtualCmuxProof` completely by
/// substituting `acc_0[i] = init + sum_{j < i} co[2d][j]` via `r_vars` exact binary strict-
/// inequality matrix-pair queries `prefix_gt_round_queries`, and fuses all `K` gates into ONE
/// `(exp_vars + ceil(log2 K))`-variable ZeroCheck (collapsing `3*K` BatchFold stages to `3`!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FusedPrefixMonomialProof<F> {
    /// Single cross-gate ZeroCheck for `NTT(ac_0) * (plan - 1) - NTT(E) == 0`.
    pub product: ZeroProof<F>,
    /// Per-gate `co[2d]` Virtual-NTT evaluations at `prefix_gt_round_queries`:
    /// `co2d_gt_ntt_values[gate][bit][lane]`.
    pub co2d_gt_ntt_values: Vec<Vec<Vec<F>>>,
    /// Per-gate `co[0..d]` Virtual-NTT evaluations at `q_h0`: `digit_a_ntt_values[gate][j][lane]`.
    pub digit_a_ntt_values: Vec<Vec<Vec<F>>>,
    /// Per-gate `co[d..2d]` Virtual-NTT evaluations at `q_h1`: `digit_b_ntt_values[gate][j][lane]`.
    pub digit_b_ntt_values: Vec<Vec<Vec<F>>>,
}

/// Build the `r_vars` exact binary strict-inequality matrix-pair queries `q_gt[0..r_vars]`
/// satisfying `sum_{b < r_vars} eval(T, q_gt[b]) == eval(prefix_sum(T), base_q)` identically
/// for ANY (even non-commutative!) `MatrixPair<F>` query `base_q = [q_poly, q_round, q_half]`.
pub fn prefix_gt_round_queries<F: PrimeField>(
    poly_size: usize,
    padded_rounds: usize,
    width: usize,
    base_q: &[MatrixPair<F>],
) -> Result<Vec<Vec<MatrixPair<F>>>, Error> {
    use algebra::matrix_weighted::Matrix;
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let expected = c_vars + r_vars + 1;
    if base_q.len() != expected {
        return Err(error("prefix_gt_round_queries variable count mismatch"));
    }
    let zero_mat = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let sum_pairs: Vec<MatrixPair<F>> = (0..r_vars)
        .map(|t| {
            let pair = &base_q[c_vars + t];
            let summed: Vec<F> = pair
                .zero
                .values()
                .iter()
                .zip(pair.one.values())
                .map(|(&a, &b)| a + b)
                .collect();
            let m = Matrix::new(width, summed).map_err(convert)?;
            Ok(MatrixPair {
                zero: m.clone(),
                one: m,
            })
        })
        .collect::<Result<Vec<_>, Error>>()?;

    let mut out = Vec::with_capacity(r_vars);
    for b in 0..r_vars {
        let mut q = base_q.to_vec();
        for t in 0..b {
            q[c_vars + t] = sum_pairs[t].clone();
        }
        q[c_vars + b] = MatrixPair {
            zero: base_q[c_vars + b].one.clone(),
            one: zero_mat.clone(),
        };
        out.push(q);
    }
    Ok(out)
}

/// Build the single `(I, I)`-on-rounds query `q_sum` that sums a `co[2d]` table across all
/// `2^{r_vars}` rounds at `(q_poly, q_half)` (matching `final_acc - init` since padded rounds = 0).
pub fn sum_all_rounds_query<F: PrimeField>(
    poly_size: usize,
    padded_rounds: usize,
    width: usize,
    q_poly: &[MatrixPair<F>],
    q_half: &MatrixPair<F>,
) -> Result<Vec<MatrixPair<F>>, Error> {
    use algebra::matrix_weighted::Matrix;
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    if q_poly.len() != c_vars {
        return Err(error("sum_all_rounds_query q_poly length mismatch"));
    }
    let mut id_vals = vec![F::zero(); width * width];
    for i in 0..width {
        id_vals[i * width + i] = F::one();
    }
    let id = Matrix::new(width, id_vals).map_err(convert)?;
    let sum_pair = MatrixPair {
        zero: id.clone(),
        one: id,
    };
    let mut q = Vec::with_capacity(c_vars + r_vars + 1);
    q.extend_from_slice(q_poly);
    for _ in 0..r_vars {
        q.push(sum_pair.clone());
    }
    q.push(q_half.clone());
    Ok(q)
}

/// Evaluate the round-constant table `NTT_N(init)` (duplicated identically across all `2^{r_vars}`
/// rounds for each half) at `base_q = [q_poly, q_round, q_half]` in O(N log N) work.
pub fn eval_init_ntt_at_query<F: NTTField>(
    poly_size: usize,
    padded_rounds: usize,
    width: usize,
    initial: &[F],
    base_q: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    if initial.len() != 2 * poly_size {
        return Err(error("initial accumulator length mismatch"));
    }
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    if base_q.len() != c_vars + r_vars + 1 {
        return Err(error("eval_init_ntt_at_query variable count mismatch"));
    }
    ntt_table::<F>(poly_size)?;
    let native = F::get_ntt_table(poly_size.ilog2()).map_err(convert)?;
    let mut h0 = initial[..poly_size].to_vec();
    let mut h1 = initial[poly_size..2 * poly_size].to_vec();
    if h0.iter().any(|v| !v.is_zero()) {
        native.transform_slice(&mut h0);
    }
    if h1.iter().any(|v| !v.is_zero()) {
        native.transform_slice(&mut h1);
    }
    let mut v0 = PackedTable::new(c_vars, width, h0)
        .map_err(convert)?
        .evaluate(&base_q[..c_vars])
        .map_err(convert)?;
    let mut v1 = PackedTable::new(c_vars, width, h1)
        .map_err(convert)?
        .evaluate(&base_q[..c_vars])
        .map_err(convert)?;
    for pair in &base_q[c_vars..c_vars + r_vars] {
        let mut n0 = vec![F::zero(); width];
        pair.zero.add_mul(&v0, &mut n0);
        pair.one.add_mul(&v0, &mut n0);
        v0 = n0;
        let mut n1 = vec![F::zero(); width];
        pair.zero.add_mul(&v1, &mut n1);
        pair.one.add_mul(&v1, &mut n1);
        v1 = n1;
    }
    let mut out = vec![F::zero(); width];
    let q_half = &base_q[c_vars + r_vars];
    q_half.zero.add_mul(&v0, &mut out);
    q_half.one.add_mul(&v1, &mut out);
    Ok(out)
}

/// Fold `K` gate-level length-`width` vectors (zero-padded to `K_pad = 2^ell`) through `gate_q`.
pub fn fold_gate_vectors_with_pairs<F: PrimeField>(
    width: usize,
    gate_vecs: &[Vec<F>],
    gate_q: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    let k_pad = 1usize << gate_q.len();
    if gate_vecs.is_empty() || gate_vecs.len() > k_pad {
        return Err(error("gate vector count exceeds gate_q dimension"));
    }
    if gate_q.is_empty() {
        return Ok(gate_vecs[0].clone());
    }
    let mut flat = vec![F::zero(); k_pad * width];
    for (g, v) in gate_vecs.iter().enumerate() {
        if v.len() != width {
            return Err(error("gate vector width mismatch"));
        }
        flat[g * width..(g + 1) * width].copy_from_slice(v);
    }
    PackedTable::new(gate_q.len(), width, flat)
        .map_err(convert)?
        .evaluate(gate_q)
        .map_err(convert)
}

/// Reconstruct `NTT(E)` from `digit_a_ntt_values` and `digit_b_ntt_values` (`E = sum B^j co_j`).
fn reconstruct_virtual_ext_input_terminal<F: PrimeField>(
    width: usize,
    radix: F,
    da: &[Vec<F>],
    db: &[Vec<F>],
) -> Vec<F> {
    let mut out = vec![F::zero(); width];
    let mut pow = F::one();
    for (a, b) in da.iter().zip(db) {
        for lane in 0..width {
            out[lane] += pow * (a[lane] + b[lane]);
        }
        pow *= radix;
    }
    out
}

/// Prove Fused Cross-Gate Prefix-Sum Virtual-Accumulator Monomial rotations (`Protocol-17`)
/// across `K >= 1` gates using ONLY `co[0..2d+1]` (ZERO `ac[0]` commitment!), returning
/// `(proof, gt_queries, q_h0, q_h1)` for 3 constant-count Role-0 Virtual-NTT `BatchFold` stages!
#[allow(clippy::too_many_arguments)]
pub fn prove_prefix_monomial_batch<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    evaluation_parameters: &P,
    co_tables_per_gate: &[Vec<&PackedTable<F>>],
    d: usize,
    radix: F,
) -> Result<
    (
        FusedPrefixMonomialProof<F>,
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = plans.len();
    if num_gates == 0
        || initials.len() != num_gates
        || co_tables_per_gate.len() != num_gates
        || co_tables_per_gate.iter().any(|gt| gt.len() != 2 * d + 1)
    {
        return Err(error("prefix monomial batch gate/table count mismatch"));
    }
    let width = evaluation_parameters.width();
    let exp_vars = evaluation_parameters.num_vars();
    let poly_size = plans[0].polynomial_size();
    let padded_rounds = plans[0].padded_rounds();
    let active_rounds = plans[0].rotations().len();
    for plan in plans {
        if plan.polynomial_size() != poly_size
            || plan.padded_rounds() != padded_rounds
            || plan.rotations().len() != active_rounds
            || plan.variables(width)? != exp_vars
        {
            return Err(error("incompatible monomial plan dimensions in v17 batch"));
        }
    }
    let k_pad = num_gates.next_power_of_two();
    let gate_vars = k_pad.ilog2() as usize;
    let stacked_vars = exp_vars + gate_vars;
    let gate_len = (1usize << exp_vars) * width;
    let half_len = gate_len / 2;
    let active_len = active_rounds * poly_size;
    let log_n = poly_size.ilog2();
    ntt_table::<F>(poly_size)?;
    trans.append_message(
        b"HasteBoots prefix-acc fused monomial v17",
        &(
            num_gates as u64,
            stacked_vars as u64,
            plans,
            evaluation_parameters.context().map_err(convert)?,
        ),
    );

    let mut powers = Vec::with_capacity(d);
    let mut pw = F::one();
    for _ in 0..d {
        powers.push(pw);
        pw *= radix;
    }

    // Build per-gate `(ntt_ac0, delta_plan, ntt_E)` in parallel across gates!
    let gate_triples: Vec<(Vec<F>, Vec<F>, Vec<F>)> = (0..num_gates)
        .into_par_iter()
        .map(|g| -> Result<(Vec<F>, Vec<F>, Vec<F>), Error> {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let co2d_vals = co_tables_per_gate[g][2 * d].values();
            let mut ntt_co2d = co2d_vals.to_vec();
            for half in 0..2 {
                let base = half * half_len;
                for poly in ntt_co2d[base..base + active_len].chunks_exact_mut(poly_size) {
                    if poly.iter().any(|v| !v.is_zero()) {
                        native.transform_slice(poly);
                    }
                }
            }
            let mut init_h0 = initials[g][..poly_size].to_vec();
            let mut init_h1 = initials[g][poly_size..2 * poly_size].to_vec();
            if init_h0.iter().any(|v| !v.is_zero()) {
                native.transform_slice(&mut init_h0);
            }
            if init_h1.iter().any(|v| !v.is_zero()) {
                native.transform_slice(&mut init_h1);
            }
            let mut ntt_ac0 = vec![F::zero(); gate_len];
            for (half, init_h) in [(0usize, &init_h0), (1usize, &init_h1)] {
                let base = half * half_len;
                let mut acc = init_h.clone();
                for r in 0..padded_rounds {
                    let row_off = base + r * poly_size;
                    ntt_ac0[row_off..row_off + poly_size].copy_from_slice(&acc);
                    if r < active_rounds {
                        let add = &ntt_co2d[row_off..row_off + poly_size];
                        for (a, &b) in acc.iter_mut().zip(add.iter()) {
                            *a += b;
                        }
                    }
                }
            }
            drop(ntt_co2d);

            let mut ntt_e = vec![F::zero(); gate_len];
            for j in 0..d {
                let sc = powers[j];
                let src_a = &co_tables_per_gate[g][j].values()[..active_len];
                for (dst, &s) in ntt_e[..active_len].iter_mut().zip(src_a.iter()) {
                    *dst += sc * s;
                }
                let src_b = &co_tables_per_gate[g][d + j].values()[..active_len];
                for (dst, &s) in ntt_e[half_len..half_len + active_len]
                    .iter_mut()
                    .zip(src_b.iter())
                {
                    *dst += sc * s;
                }
            }
            for half in 0..2 {
                let base = half * half_len;
                for poly in ntt_e[base..base + active_len].chunks_exact_mut(poly_size) {
                    if poly.iter().any(|v| !v.is_zero()) {
                        native.transform_slice(poly);
                    }
                }
            }
            let delta = plans[g].delta_table::<F>(width)?.values().to_vec();
            Ok((ntt_ac0, delta, ntt_e))
        })
        .collect::<Result<Vec<_>, _>>()?;

    let total_len = k_pad * gate_len;
    let mut stacked_ac0_vals = vec![F::zero(); total_len];
    let mut stacked_delta_vals = vec![F::zero(); total_len];
    let mut stacked_e_vals = vec![F::zero(); total_len];
    for (g, (ac0, delta, ev)) in gate_triples.into_iter().enumerate() {
        let off = g * gate_len;
        stacked_ac0_vals[off..off + gate_len].copy_from_slice(&ac0);
        stacked_delta_vals[off..off + gate_len].copy_from_slice(&delta);
        stacked_e_vals[off..off + gate_len].copy_from_slice(&ev);
    }
    let stacked_ac0 = PackedTable::new(stacked_vars, width, stacked_ac0_vals).map_err(convert)?;
    let stacked_delta =
        PackedTable::new(stacked_vars, width, stacked_delta_vals).map_err(convert)?;
    let stacked_e = PackedTable::new(stacked_vars, width, stacked_e_vals).map_err(convert)?;

    let shape = product_shape(stacked_vars, width);
    let factors = [&stacked_ac0, &stacked_delta, &stacked_e];
    let (product, subclaim, _terminals) =
        packed_zero::prove_with_borrowed_terminal_values(trans, &shape, &factors)
            .map_err(convert)?;
    drop((stacked_ac0, stacked_delta, stacked_e));

    let base_q = &subclaim.query[..exp_vars];
    let gate_q = &subclaim.query[exp_vars..];
    let gt_queries = prefix_gt_round_queries(poly_size, padded_rounds, width, base_q)?;
    let (q_h0, q_h1) = project_half_queries(width, base_q)?;

    let gt_plans: Vec<VirtualNttQueryPlan<F>> = gt_queries
        .iter()
        .map(|q| VirtualNttQueryPlan::new(poly_size, width, q))
        .collect::<Result<Vec<_>, _>>()?;
    let plan_h0 = VirtualNttQueryPlan::new(poly_size, width, &q_h0)?;
    let plan_h1 = VirtualNttQueryPlan::new(poly_size, width, &q_h1)?;

    // Evaluate all K gates' `co[2d]` at `gt_queries` and `co[0..2d]` at `q_h0 / q_h1` in parallel!
    let (co2d_raw, digits_raw) = rayon::join(
        || {
            (0..num_gates)
                .into_par_iter()
                .map(|g| {
                    let t = co_tables_per_gate[g][2 * d];
                    gt_plans
                        .iter()
                        .map(|pl| pl.evaluate(t))
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()
        },
        || {
            let flat_tasks: Vec<(usize, bool, &PackedTable<F>)> = (0..num_gates)
                .flat_map(|g| {
                    (0..d)
                        .map(move |j| (g, false, co_tables_per_gate[g][j]))
                        .chain((0..d).map(move |j| (g, true, co_tables_per_gate[g][d + j])))
                })
                .collect();
            flat_tasks
                .par_iter()
                .map(|&(_, is_b, t)| {
                    if is_b {
                        plan_h1.evaluate(t)
                    } else {
                        plan_h0.evaluate(t)
                    }
                })
                .collect::<Result<Vec<_>, _>>()
        },
    );

    let co2d_gt_ntt_values: Vec<Vec<Vec<F>>> = co2d_raw?
        .into_iter()
        .map(|gv| {
            gv.into_iter()
                .map(|v| evaluation_parameters.normalize_values(v))
                .collect()
        })
        .collect();
    let digits_flat = digits_raw?;
    let mut digit_a_ntt_values: Vec<Vec<Vec<F>>> = Vec::with_capacity(num_gates);
    let mut digit_b_ntt_values: Vec<Vec<Vec<F>>> = Vec::with_capacity(num_gates);
    for chunk in digits_flat.chunks_exact(2 * d) {
        digit_a_ntt_values.push(
            chunk[..d]
                .iter()
                .map(|v| evaluation_parameters.normalize_values(v.clone()))
                .collect(),
        );
        digit_b_ntt_values.push(
            chunk[d..2 * d]
                .iter()
                .map(|v| evaluation_parameters.normalize_values(v.clone()))
                .collect(),
        );
    }

    // Reconstruct per-gate terminal vectors and verify subclaim consistency!
    let mut ac0_per_gate = Vec::with_capacity(num_gates);
    let mut delta_per_gate = Vec::with_capacity(num_gates);
    let mut e_per_gate = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let mut v_ac0 =
            eval_init_ntt_at_query(poly_size, padded_rounds, width, initials[g], base_q)?;
        for gt_v in &co2d_gt_ntt_values[g] {
            for (o, &x) in v_ac0.iter_mut().zip(gt_v.iter()) {
                *o += x;
            }
        }
        ac0_per_gate.push(evaluation_parameters.normalize_values(v_ac0));
        delta_per_gate.push(
            evaluation_parameters.normalize_values(plans[g].evaluate_delta(width, base_q)?),
        );
        e_per_gate.push(
            evaluation_parameters.normalize_values(reconstruct_virtual_ext_input_terminal(
                width,
                radix,
                &digit_a_ntt_values[g],
                &digit_b_ntt_values[g],
            )),
        );
    }
    let term_ac0 = evaluation_parameters.normalize_values(fold_gate_vectors_with_pairs(
        width,
        &ac0_per_gate,
        gate_q,
    )?);
    let term_delta = evaluation_parameters.normalize_values(fold_gate_vectors_with_pairs(
        width,
        &delta_per_gate,
        gate_q,
    )?);
    let term_e = evaluation_parameters.normalize_values(fold_gate_vectors_with_pairs(
        width,
        &e_per_gate,
        gate_q,
    )?);
    subclaim
        .check(&shape, &[term_ac0, term_delta, term_e])
        .map_err(convert)?;

    trans.append_message(
        b"HasteBoots prefix-acc fused monomial values v17",
        &(&co2d_gt_ntt_values, &digit_a_ntt_values, &digit_b_ntt_values),
    );

    Ok((
        FusedPrefixMonomialProof {
            product,
            co2d_gt_ntt_values,
            digit_a_ntt_values,
            digit_b_ntt_values,
        },
        gt_queries,
        q_h0,
        q_h1,
    ))
}

/// Verify Fused Cross-Gate Prefix-Sum Virtual-Accumulator Monomial proof (`Protocol-17`),
/// returning `(gt_queries, q_h0, q_h1)` for Role-0 Virtual-NTT `BatchFold` authentication!
#[allow(clippy::too_many_arguments)]
pub fn verify_prefix_monomial_batch<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    evaluation_parameters: &P,
    d: usize,
    radix: F,
    proof: &FusedPrefixMonomialProof<F>,
) -> Result<
    (
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = plans.len();
    if num_gates == 0 || initials.len() != num_gates {
        return Err(error("prefix monomial batch gate count mismatch"));
    }
    let width = evaluation_parameters.width();
    let exp_vars = evaluation_parameters.num_vars();
    let poly_size = plans[0].polynomial_size();
    let padded_rounds = plans[0].padded_rounds();
    let active_rounds = plans[0].rotations().len();
    let r_vars = padded_rounds.ilog2() as usize;
    for plan in plans {
        if plan.polynomial_size() != poly_size
            || plan.padded_rounds() != padded_rounds
            || plan.rotations().len() != active_rounds
            || plan.variables(width)? != exp_vars
        {
            return Err(error("incompatible monomial plan dimensions in v17 batch"));
        }
    }
    if proof.co2d_gt_ntt_values.len() != num_gates
        || proof.digit_a_ntt_values.len() != num_gates
        || proof.digit_b_ntt_values.len() != num_gates
        || proof
            .co2d_gt_ntt_values
            .iter()
            .any(|gv| gv.len() != r_vars || gv.iter().any(|v| v.len() != width))
        || proof
            .digit_a_ntt_values
            .iter()
            .any(|gv| gv.len() != d || gv.iter().any(|v| v.len() != width))
        || proof
            .digit_b_ntt_values
            .iter()
            .any(|gv| gv.len() != d || gv.iter().any(|v| v.len() != width))
    {
        return Err(error("prefix monomial proof shape mismatch"));
    }
    for gv in &proof.co2d_gt_ntt_values {
        for v in gv {
            evaluation_parameters.validate_values(v).map_err(convert)?;
        }
    }
    for gv in proof
        .digit_a_ntt_values
        .iter()
        .chain(&proof.digit_b_ntt_values)
    {
        for v in gv {
            evaluation_parameters.validate_values(v).map_err(convert)?;
        }
    }

    let k_pad = num_gates.next_power_of_two();
    let gate_vars = k_pad.ilog2() as usize;
    let stacked_vars = exp_vars + gate_vars;
    trans.append_message(
        b"HasteBoots prefix-acc fused monomial v17",
        &(
            num_gates as u64,
            stacked_vars as u64,
            plans,
            evaluation_parameters.context().map_err(convert)?,
        ),
    );
    let shape = product_shape(stacked_vars, width);
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    let base_q = &subclaim.query[..exp_vars];
    let gate_q = &subclaim.query[exp_vars..];
    let gt_queries = prefix_gt_round_queries(poly_size, padded_rounds, width, base_q)?;
    let (q_h0, q_h1) = project_half_queries(width, base_q)?;

    let mut ac0_per_gate = Vec::with_capacity(num_gates);
    let mut delta_per_gate = Vec::with_capacity(num_gates);
    let mut e_per_gate = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let mut v_ac0 =
            eval_init_ntt_at_query(poly_size, padded_rounds, width, initials[g], base_q)?;
        for gt_v in &proof.co2d_gt_ntt_values[g] {
            for (o, &x) in v_ac0.iter_mut().zip(gt_v.iter()) {
                *o += x;
            }
        }
        ac0_per_gate.push(evaluation_parameters.normalize_values(v_ac0));
        delta_per_gate.push(
            evaluation_parameters.normalize_values(plans[g].evaluate_delta(width, base_q)?),
        );
        e_per_gate.push(
            evaluation_parameters.normalize_values(reconstruct_virtual_ext_input_terminal(
                width,
                radix,
                &proof.digit_a_ntt_values[g],
                &proof.digit_b_ntt_values[g],
            )),
        );
    }
    let term_ac0 = evaluation_parameters.normalize_values(fold_gate_vectors_with_pairs(
        width,
        &ac0_per_gate,
        gate_q,
    )?);
    let term_delta = evaluation_parameters.normalize_values(fold_gate_vectors_with_pairs(
        width,
        &delta_per_gate,
        gate_q,
    )?);
    let term_e = evaluation_parameters.normalize_values(fold_gate_vectors_with_pairs(
        width,
        &e_per_gate,
        gate_q,
    )?);
    subclaim
        .check(&shape, &[term_ac0, term_delta, term_e])
        .map_err(convert)?;

    trans.append_message(
        b"HasteBoots prefix-acc fused monomial values v17",
        &(
            &proof.co2d_gt_ntt_values,
            &proof.digit_a_ntt_values,
            &proof.digit_b_ntt_values,
        ),
    );
    Ok((gt_queries, q_h0, q_h1))
}

/// Protocol-18 Hypercube-Stacked Prefix-Sum Monomial Proof (`[half | round | gate | poly]`):
/// CONSTANT proof size (`r_vars + 2d = 26` vectors = `832` bytes) for ANY batch size `K >= 1`!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HypercubePrefixMonomialProof<F> {
    /// Single `(19 + g_bits)`-var ZeroCheck proving `NTT(ac0) * delta_plan == NTT(E)` across all `K` gates.
    pub product: ZeroProof<F>,
    /// `r_vars` Virtual-NTT evaluations of the SINGLE stacked `co_stacked[2d]` at `gt_queries_stacked`.
    pub co2d_gt_ntt_values: Vec<Vec<F>>,
    /// `d` Virtual-NTT evaluations of stacked `co_stacked[0..d]` at `q_h0_stacked`.
    pub digit_a_ntt_values: Vec<Vec<F>>,
    /// `d` Virtual-NTT evaluations of stacked `co_stacked[d..2d]` at `q_h1_stacked`.
    pub digit_b_ntt_values: Vec<Vec<F>>,
}

/// Build the `r_vars` rank-1 strict-inequality queries `gt(i, j)` for the Protocol-18 hypercube
/// layout `[half (1) | round (r_vars) | gate (g_bits) | poly (c_vars)]` (LSB -> MSB).
pub fn hypercube_prefix_gt_queries<F: PrimeField>(
    poly_size: usize,
    padded_rounds: usize,
    g_bits: usize,
    width: usize,
    query: &[MatrixPair<F>],
) -> Result<Vec<Vec<MatrixPair<F>>>, Error> {
    use algebra::matrix_weighted::Matrix;
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let total_vars = c_vars + g_bits + r_vars + 1;
    if query.len() != total_vars {
        return Err(error("hypercube prefix_gt query variable count"));
    }
    let zero_mat = Matrix::new(width, vec![F::zero(); width * width]).map_err(convert)?;
    let r_start = c_vars + g_bits;
    let mut out = Vec::with_capacity(r_vars);
    for b in 0..r_vars {
        let mut q = Vec::with_capacity(total_vars);
        q.extend_from_slice(&query[..r_start]);
        for t in 0..r_vars {
            let pair = &query[r_start + t];
            if t < b {
                let sum_vals: Vec<F> = pair
                    .zero
                    .values()
                    .iter()
                    .zip(pair.one.values())
                    .map(|(&a, &c)| a + c)
                    .collect();
                let sum_mat = Matrix::new(width, sum_vals).map_err(convert)?;
                q.push(MatrixPair {
                    zero: sum_mat.clone(),
                    one: sum_mat,
                });
            } else if t == b {
                q.push(MatrixPair {
                    zero: pair.one.clone(),
                    one: zero_mat.clone(),
                });
            } else {
                q.push(pair.clone());
            }
        }
        q.push(query[total_vars - 1].clone());
        out.push(q);
    }
    Ok(out)
}

/// Build the 1-query sum-all-rounds query `[q_poly, q_gate, (I, I)^{r_vars}, q_half]` for Protocol-18
/// zero-proof-byte final-accumulator sum check on the single stacked `co_stacked[2d]`.
pub fn hypercube_sum_all_rounds_query<F: PrimeField>(
    poly_size: usize,
    padded_rounds: usize,
    g_bits: usize,
    width: usize,
    q_poly: &[MatrixPair<F>],
    q_gate: &[MatrixPair<F>],
    q_half: &MatrixPair<F>,
) -> Result<Vec<MatrixPair<F>>, Error> {
    use algebra::matrix_weighted::Matrix;
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    if q_poly.len() != c_vars || q_gate.len() != g_bits {
        return Err(error("hypercube sum_all_rounds query length mismatch"));
    }
    let id = Matrix::identity(width).map_err(convert)?;
    let mut q = Vec::with_capacity(c_vars + g_bits + r_vars + 1);
    q.extend_from_slice(q_poly);
    q.extend_from_slice(q_gate);
    for _ in 0..r_vars {
        q.push(MatrixPair {
            zero: id.clone(),
            one: id.clone(),
        });
    }
    q.push(q_half.clone());
    Ok(q)
}

/// Evaluate `NTT(init_stacked)` (`init_g` replicated across all `padded_rounds` for each `g < K`)
/// at a Protocol-18 `[half | round | gate | poly]` query in `O(K * N log N)` time.
pub fn hypercube_eval_init_ntt_at_query<F: NTTField>(
    poly_size: usize,
    padded_rounds: usize,
    g_bits: usize,
    width: usize,
    initials: &[&[F]],
    query: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let total_vars = c_vars + g_bits + r_vars + 1;
    if query.len() != total_vars || initials.is_empty() {
        return Err(error("hypercube eval_init query/initials mismatch"));
    }
    let q_poly = &query[..c_vars];
    let q_gate = &query[c_vars..c_vars + g_bits];
    let q_round = &query[c_vars + g_bits..c_vars + g_bits + r_vars];
    let q_half = &query[total_vars - 1];
    let log_n = poly_size.ilog2();
    let native = F::get_ntt_table(log_n).map_err(convert)?;

    let mut v0_per_gate = Vec::with_capacity(initials.len());
    let mut v1_per_gate = Vec::with_capacity(initials.len());
    for &init in initials {
        if init.len() != 2 * poly_size {
            return Err(error("hypercube init length mismatch"));
        }
        let mut h0 = init[..poly_size].to_vec();
        let mut h1 = init[poly_size..].to_vec();
        if h0.iter().any(|v| !v.is_zero()) {
            native.transform_slice(&mut h0);
        }
        if h1.iter().any(|v| !v.is_zero()) {
            native.transform_slice(&mut h1);
        }
        v0_per_gate.push(
            PackedTable::new(c_vars, width, h0)
                .map_err(convert)?
                .evaluate(q_poly)
                .map_err(convert)?,
        );
        v1_per_gate.push(
            PackedTable::new(c_vars, width, h1)
                .map_err(convert)?
                .evaluate(q_poly)
                .map_err(convert)?,
        );
    }
    let mut u0 = fold_gate_vectors_with_pairs(width, &v0_per_gate, q_gate)?;
    let mut u1 = fold_gate_vectors_with_pairs(width, &v1_per_gate, q_gate)?;
    for pair in q_round {
        let mut n0 = vec![F::zero(); width];
        let mut n1 = vec![F::zero(); width];
        pair.zero.add_mul(&u0, &mut n0);
        pair.one.add_mul(&u0, &mut n0);
        pair.zero.add_mul(&u1, &mut n1);
        pair.one.add_mul(&u1, &mut n1);
        u0 = n0;
        u1 = n1;
    }
    let mut out = vec![F::zero(); width];
    q_half.zero.add_mul(&u0, &mut out);
    q_half.one.add_mul(&u1, &mut out);
    Ok(out)
}

/// Compute the exact linear contribution of a single gate `g`'s initial accumulator `init`
/// (length `2 * poly_size`) to `hypercube_eval_init_ntt_at_query(..., query)`:
/// summing `S[k, g] * hypercube_init_ntt_gate_contribution(..., g, T_{g, k}, query)` over
/// `(k, g)` matches `hypercube_eval_init_ntt_at_query` bit-for-bit!
pub fn hypercube_init_ntt_gate_contribution<F: NTTField>(
    poly_size: usize,
    padded_rounds: usize,
    g_bits: usize,
    width: usize,
    gate_idx: usize,
    init: &[F],
    query: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let total_vars = c_vars + g_bits + r_vars + 1;
    if query.len() != total_vars || init.len() != 2 * poly_size || gate_idx >= (1usize << g_bits) {
        return Err(error("hypercube init gate contribution dimension mismatch"));
    }
    let q_poly = &query[..c_vars];
    let q_gate = &query[c_vars..c_vars + g_bits];
    let q_round = &query[c_vars + g_bits..c_vars + g_bits + r_vars];
    let q_half = &query[total_vars - 1];
    let log_n = poly_size.ilog2();
    ntt_table::<F>(poly_size)?;
    let native = F::get_ntt_table(log_n).map_err(convert)?;

    let mut h0 = init[..poly_size].to_vec();
    let mut h1 = init[poly_size..].to_vec();
    if h0.iter().any(|v| !v.is_zero()) {
        native.transform_slice(&mut h0);
    }
    if h1.iter().any(|v| !v.is_zero()) {
        native.transform_slice(&mut h1);
    }
    let mut u0 = PackedTable::new(c_vars, width, h0)
        .map_err(convert)?
        .evaluate(q_poly)
        .map_err(convert)?;
    let mut u1 = PackedTable::new(c_vars, width, h1)
        .map_err(convert)?
        .evaluate(q_poly)
        .map_err(convert)?;
    for (b, pair) in q_gate.iter().enumerate() {
        let m = if (gate_idx >> b) & 1 == 0 {
            &pair.zero
        } else {
            &pair.one
        };
        let mut n0 = vec![F::zero(); width];
        let mut n1 = vec![F::zero(); width];
        m.add_mul(&u0, &mut n0);
        m.add_mul(&u1, &mut n1);
        u0 = n0;
        u1 = n1;
    }
    for pair in q_round {
        let mut n0 = vec![F::zero(); width];
        let mut n1 = vec![F::zero(); width];
        pair.zero.add_mul(&u0, &mut n0);
        pair.one.add_mul(&u0, &mut n0);
        pair.zero.add_mul(&u1, &mut n1);
        pair.one.add_mul(&u1, &mut n1);
        u0 = n0;
        u1 = n1;
    }
    let mut out = vec![F::zero(); width];
    q_half.zero.add_mul(&u0, &mut out);
    q_half.one.add_mul(&u1, &mut out);
    Ok(out)
}

/// Evaluate `delta_plan_stacked` (`[half | round | gate | poly]`) directly in `O(K * R * log N)` time.
pub fn hypercube_eval_delta_at_query<F: NTTField>(
    plans: &[Plan],
    g_bits: usize,
    width: usize,
    query: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    if plans.is_empty() {
        return Err(error("hypercube eval_delta empty plans"));
    }
    let poly_size = plans[0].polynomial_size();
    let padded_rounds = plans[0].padded_rounds();
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let total_vars = c_vars + g_bits + r_vars + 1;
    let k_pad = 1usize << g_bits;
    if query.len() != total_vars || plans.len() > k_pad {
        return Err(error("hypercube eval_delta query/plan mismatch"));
    }
    let q_poly = &query[..c_vars];
    let q_gate_round = &query[c_vars..c_vars + g_bits + r_vars];
    let q_half = &query[total_vars - 1];
    let per_gate_rows: Vec<Vec<F>> = plans
        .par_iter()
        .map(|pl| pl.evaluate_delta_rows(width, q_poly))
        .collect::<Result<Vec<_>, _>>()?;
    let mut flat = vec![F::zero(); padded_rounds * k_pad * width];
    for r in 0..padded_rounds {
        for g in 0..plans.len() {
            let dst = (r * k_pad + g) * width;
            let src = r * width;
            flat[dst..dst + width].copy_from_slice(&per_gate_rows[g][src..src + width]);
        }
    }
    let folded = PackedTable::new(g_bits + r_vars, width, flat)
        .map_err(convert)?
        .evaluate(q_gate_round)
        .map_err(convert)?;
    let mut out = vec![F::zero(); width];
    q_half.zero.add_mul(&folded, &mut out);
    q_half.one.add_mul(&folded, &mut out);
    Ok(out)
}

/// Prove Protocol-18 Hypercube-Stacked Prefix-Sum Monomial rotations across `K >= 1` gates
/// directly against the `2d + 1` stacked witness tables `co_stacked[0..2d+1]` (`[half | round | gate | poly]`),
/// returning `(proof, gt_queries, q_h0, q_h1)` with CONSTANT proof size in `K`!
/// Same as `prove_hypercube_prefix_monomial`, also returning `(subclaim.query, init_ntt_at_q)`
/// for private-plaintext / zero-wire callers that bind `init_ntt_at_q` via ZK-WHIR!
#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_prefix_monomial_with_query<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    stacked_parameters: &P,
    co_stacked: &[&PackedTable<F>],
    d: usize,
    radix: F,
    hide_plans: bool,
) -> Result<
    (
        HypercubePrefixMonomialProof<F>,
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
        Vec<F>,
        Vec<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = plans.len();
    if num_gates == 0 || initials.len() != num_gates || co_stacked.len() != 2 * d + 1 {
        return Err(error("hypercube prefix monomial gate/table count mismatch"));
    }
    let width = stacked_parameters.width();
    let stacked_vars = stacked_parameters.num_vars();
    let poly_size = plans[0].polynomial_size();
    let padded_rounds = plans[0].padded_rounds();
    let active_rounds = plans[0].rotations().len();
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let exp_vars = plans[0].variables(width)?;
    if stacked_vars != exp_vars + g_bits {
        return Err(error("hypercube prefix monomial stacked_vars mismatch"));
    }
    for plan in plans {
        if plan.polynomial_size() != poly_size
            || plan.padded_rounds() != padded_rounds
            || plan.rotations().len() != active_rounds
            || plan.variables(width)? != exp_vars
        {
            return Err(error("incompatible monomial plan dimensions in v18 batch"));
        }
    }
    let total_len = (1usize << stacked_vars) * width;
    let half_len = total_len / 2;
    let round_stride = k_pad * poly_size;
    let log_n = poly_size.ilog2();
    ntt_table::<F>(poly_size)?;
    if hide_plans {
        trans.append_message(
            b"HasteBoots hypercube prefix-acc monomial zero-wire v18",
            &(
                num_gates as u64,
                stacked_vars as u64,
                poly_size as u64,
                padded_rounds as u64,
                active_rounds as u64,
                stacked_parameters.context().map_err(convert)?,
            ),
        );
    } else {
        trans.append_message(
            b"HasteBoots hypercube prefix-acc monomial v18",
            &(
                num_gates as u64,
                stacked_vars as u64,
                plans,
                stacked_parameters.context().map_err(convert)?,
            ),
        );
    }

    let mut powers = Vec::with_capacity(d);
    let mut pw = F::one();
    for _ in 0..d {
        powers.push(pw);
        pw *= radix;
    }

    // Build `(ntt_ac0, delta_plan, ntt_e)` in `[half | round | gate | poly]` layout in parallel.
    let co2d_vals = co_stacked[2 * d].values();
    let mut ntt_ac0 = vec![F::zero(); total_len];
    let mut delta_vals = vec![F::zero(); total_len];
    let mut ntt_e = vec![F::zero(); total_len];

    // 1. Compute `ntt_ac0` per `(half, gate)` in parallel.
    let per_gate_ac0: Vec<(Vec<F>, Vec<F>)> = (0..num_gates)
        .into_par_iter()
        .map(|g| -> Result<(Vec<F>, Vec<F>), Error> {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let mut init_h0 = initials[g][..poly_size].to_vec();
            let mut init_h1 = initials[g][poly_size..2 * poly_size].to_vec();
            if init_h0.iter().any(|v| !v.is_zero()) {
                native.transform_slice(&mut init_h0);
            }
            if init_h1.iter().any(|v| !v.is_zero()) {
                native.transform_slice(&mut init_h1);
            }
            let mut out0 = vec![F::zero(); padded_rounds * poly_size];
            let mut out1 = vec![F::zero(); padded_rounds * poly_size];
            let mut acc0 = init_h0;
            let mut acc1 = init_h1;
            let mut tmp = vec![F::zero(); poly_size];
            for r in 0..padded_rounds {
                out0[r * poly_size..(r + 1) * poly_size].copy_from_slice(&acc0);
                out1[r * poly_size..(r + 1) * poly_size].copy_from_slice(&acc1);
                if r < active_rounds {
                    let src0 = r * round_stride + g * poly_size;
                    tmp.copy_from_slice(&co2d_vals[src0..src0 + poly_size]);
                    if tmp.iter().any(|v| !v.is_zero()) {
                        native.transform_slice(&mut tmp);
                        for (a, &b) in acc0.iter_mut().zip(&tmp) {
                            *a += b;
                        }
                    }
                    let src1 = half_len + src0;
                    tmp.copy_from_slice(&co2d_vals[src1..src1 + poly_size]);
                    if tmp.iter().any(|v| !v.is_zero()) {
                        native.transform_slice(&mut tmp);
                        for (a, &b) in acc1.iter_mut().zip(&tmp) {
                            *a += b;
                        }
                    }
                }
            }
            Ok((out0, out1))
        })
        .collect::<Result<Vec<_>, _>>()?;
    {
        let (ac0_lo, ac0_hi) = ntt_ac0.split_at_mut(half_len);
        rayon::join(
            || {
                ac0_lo
                    .par_chunks_exact_mut(round_stride)
                    .enumerate()
                    .for_each(|(r, dst_round)| {
                        for (g, (g0, _)) in per_gate_ac0.iter().enumerate() {
                            dst_round[g * poly_size..(g + 1) * poly_size]
                                .copy_from_slice(&g0[r * poly_size..(r + 1) * poly_size]);
                        }
                    });
            },
            || {
                ac0_hi
                    .par_chunks_exact_mut(round_stride)
                    .enumerate()
                    .for_each(|(r, dst_round)| {
                        for (g, (_, g1)) in per_gate_ac0.iter().enumerate() {
                            dst_round[g * poly_size..(g + 1) * poly_size]
                                .copy_from_slice(&g1[r * poly_size..(r + 1) * poly_size]);
                        }
                    });
            },
        );
    }
    drop(per_gate_ac0);

    // 2. Build `delta_vals` (`[half | round | gate | poly]`).
    let gate_deltas: Vec<Vec<F>> = plans
        .par_iter()
        .map(|pl| Ok(pl.delta_table::<F>(width)?.values().to_vec()))
        .collect::<Result<Vec<_>, Error>>()?;
    {
        let (d_lo, d_hi) = delta_vals.split_at_mut(half_len);
        d_lo[..active_rounds * round_stride]
            .par_chunks_exact_mut(round_stride)
            .enumerate()
            .for_each(|(r, dst_round)| {
                for (g, dg) in gate_deltas.iter().enumerate() {
                    dst_round[g * poly_size..(g + 1) * poly_size]
                        .copy_from_slice(&dg[r * poly_size..(r + 1) * poly_size]);
                }
            });
        d_hi[..active_rounds * round_stride]
            .copy_from_slice(&d_lo[..active_rounds * round_stride]);
    }
    drop(gate_deltas);

    // 3. Build `ntt_e` directly from `co_stacked[0..2d]` in parallel!
    let active_total = active_rounds * round_stride;
    {
        let (e_lo, e_hi) = ntt_e.split_at_mut(half_len);
        let (r0, r1) = rayon::join(
            || {
                e_lo[..active_total]
                    .par_chunks_exact_mut(poly_size)
                    .enumerate()
                    .try_for_each(|(pi, dst)| {
                        let off = pi * poly_size;
                        for j in 0..d {
                            let sc = powers[j];
                            let src = &co_stacked[j].values()[off..off + poly_size];
                            for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                *o += sc * s;
                            }
                        }
                        if dst.iter().any(|v| !v.is_zero()) {
                            F::get_ntt_table(log_n).map_err(convert)?.transform_slice(dst);
                        }
                        Ok::<(), Error>(())
                    })
            },
            || {
                e_hi[..active_total]
                    .par_chunks_exact_mut(poly_size)
                    .enumerate()
                    .try_for_each(|(pi, dst)| {
                        let off = pi * poly_size;
                        for j in 0..d {
                            let sc = powers[j];
                            let src = &co_stacked[d + j].values()[off..off + poly_size];
                            for (o, &s) in dst.iter_mut().zip(src.iter()) {
                                *o += sc * s;
                            }
                        }
                        if dst.iter().any(|v| !v.is_zero()) {
                            F::get_ntt_table(log_n).map_err(convert)?.transform_slice(dst);
                        }
                        Ok::<(), Error>(())
                    })
            },
        );
        r0?;
        r1?;
    }

    let tbl_ac0 = PackedTable::new(stacked_vars, width, ntt_ac0).map_err(convert)?;
    let tbl_delta = PackedTable::new(stacked_vars, width, delta_vals).map_err(convert)?;
    let tbl_e = PackedTable::new(stacked_vars, width, ntt_e).map_err(convert)?;
    let shape = product_shape(stacked_vars, width);
    let (product, subclaim) =
        packed_zero::prove(trans, &shape, &[tbl_ac0, tbl_delta, tbl_e]).map_err(convert)?;

    let gt_queries =
        hypercube_prefix_gt_queries(poly_size, padded_rounds, g_bits, width, &subclaim.query)?;
    let (q_h0, q_h1) = project_half_queries(width, &subclaim.query)?;

    let gt_plans: Vec<VirtualNttQueryPlan<F>> = gt_queries
        .iter()
        .map(|q| VirtualNttQueryPlan::new(poly_size, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let plan_h0 = VirtualNttQueryPlan::new(poly_size, width, &q_h0).map_err(convert)?;
    let plan_h1 = VirtualNttQueryPlan::new(poly_size, width, &q_h1).map_err(convert)?;

    let co2d_gt_ntt_values: Vec<Vec<F>> = gt_plans
        .par_iter()
        .map(|pl| pl.evaluate(co_stacked[2 * d]).map_err(convert))
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .map(|v| stacked_parameters.normalize_values(v))
        .collect();
    let digit_a_ntt_values: Vec<Vec<F>> = (0..d)
        .into_par_iter()
        .map(|j| plan_h0.evaluate(co_stacked[j]).map_err(convert))
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .map(|v| stacked_parameters.normalize_values(v))
        .collect();
    let digit_b_ntt_values: Vec<Vec<F>> = (0..d)
        .into_par_iter()
        .map(|j| plan_h1.evaluate(co_stacked[d + j]).map_err(convert))
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .map(|v| stacked_parameters.normalize_values(v))
        .collect();

    let init_ntt_at_q = stacked_parameters.normalize_values(hypercube_eval_init_ntt_at_query(
        poly_size,
        padded_rounds,
        g_bits,
        width,
        initials,
        &subclaim.query,
    )?);
    let mut term_ac0 = init_ntt_at_q.clone();
    for gt_v in &co2d_gt_ntt_values {
        for (o, &x) in term_ac0.iter_mut().zip(gt_v.iter()) {
            *o += x;
        }
    }
    let term_ac0 = stacked_parameters.normalize_values(term_ac0);
    let term_delta = stacked_parameters.normalize_values(hypercube_eval_delta_at_query(
        plans,
        g_bits,
        width,
        &subclaim.query,
    )?);
    let term_e = stacked_parameters.normalize_values(reconstruct_virtual_ext_input_terminal(
        width,
        radix,
        &digit_a_ntt_values,
        &digit_b_ntt_values,
    ));
    subclaim
        .check(&shape, &[term_ac0, term_delta.clone(), term_e])
        .map_err(convert)?;

    trans.append_message(
        b"HasteBoots hypercube prefix-acc monomial values v18",
        &(&co2d_gt_ntt_values, &digit_a_ntt_values, &digit_b_ntt_values),
    );
    Ok((
        HypercubePrefixMonomialProof {
            product,
            co2d_gt_ntt_values,
            digit_a_ntt_values,
            digit_b_ntt_values,
        },
        gt_queries,
        q_h0,
        q_h1,
        subclaim.query,
        init_ntt_at_q,
        term_delta,
    ))
}

#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_prefix_monomial<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    stacked_parameters: &P,
    co_stacked: &[&PackedTable<F>],
    d: usize,
    radix: F,
) -> Result<
    (
        HypercubePrefixMonomialProof<F>,
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (proof, gt_queries, q_h0, q_h1, _, _, _) = prove_hypercube_prefix_monomial_with_query::<
        F,
        H,
        P,
    >(trans, plans, initials, stacked_parameters, co_stacked, d, radix, false)?;
    Ok((proof, gt_queries, q_h0, q_h1))
}

/// Compact-memory variant of `prove_hypercube_prefix_monomial_with_query` reading `2*d` active
/// `u8` half-duplicated digit buffers + `(sum_prod_lo, sum_prod_hi)` directly!
#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_prefix_monomial_compact_with_query<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    stacked_parameters: &P,
    digits_u8: &[Vec<u8>],
    sum_prod_lo: &[F],
    sum_prod_hi: &[F],
    d: usize,
    radix: F,
    hide_plans: bool,
) -> Result<
    (
        HypercubePrefixMonomialProof<F>,
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
        Vec<F>,
        Vec<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let num_gates = plans.len();
    if num_gates == 0 || initials.len() != num_gates || digits_u8.len() != 2 * d {
        return Err(error("compact hypercube prefix monomial gate/table count mismatch"));
    }
    let width = stacked_parameters.width();
    let stacked_vars = stacked_parameters.num_vars();
    let poly_size = plans[0].polynomial_size();
    let padded_rounds = plans[0].padded_rounds();
    let active_rounds = plans[0].rotations().len();
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let exp_vars = plans[0].variables(width)?;
    if stacked_vars != exp_vars + g_bits {
        return Err(error("compact hypercube prefix monomial stacked_vars mismatch"));
    }
    let total_len = (1usize << stacked_vars) * width;
    let half_len = total_len / 2;
    let round_stride = k_pad * poly_size;
    let active_total = active_rounds * round_stride;
    if sum_prod_lo.len() != active_total
        || sum_prod_hi.len() != active_total
        || digits_u8.iter().any(|b| b.len() != active_total)
    {
        return Err(error("compact hypercube prefix monomial active buffer length mismatch"));
    }
    let log_n = poly_size.ilog2();
    ntt_table::<F>(poly_size)?;
    if hide_plans {
        trans.append_message(
            b"HasteBoots hypercube prefix-acc monomial zero-wire v18",
            &(
                num_gates as u64,
                stacked_vars as u64,
                poly_size as u64,
                padded_rounds as u64,
                active_rounds as u64,
                stacked_parameters.context().map_err(convert)?,
            ),
        );
    } else {
        trans.append_message(
            b"HasteBoots hypercube prefix-acc monomial v18",
            &(
                num_gates as u64,
                stacked_vars as u64,
                plans,
                stacked_parameters.context().map_err(convert)?,
            ),
        );
    }

    let mut powers = Vec::with_capacity(d);
    let mut pw = F::one();
    for _ in 0..d {
        powers.push(pw);
        pw *= radix;
    }
    let mut u8_lut = [F::zero(); 256];
    let mut cur = F::zero();
    for slot in &mut u8_lut {
        *slot = cur;
        cur += F::one();
    }

    let mut ntt_ac0 = vec![F::zero(); total_len];
    let mut delta_vals = vec![F::zero(); total_len];
    let mut ntt_e = vec![F::zero(); total_len];

    let per_gate_ac0: Vec<(Vec<F>, Vec<F>)> = (0..num_gates)
        .into_par_iter()
        .map(|g| -> Result<(Vec<F>, Vec<F>), Error> {
            let native = F::get_ntt_table(log_n).map_err(convert)?;
            let mut init_h0 = initials[g][..poly_size].to_vec();
            let mut init_h1 = initials[g][poly_size..2 * poly_size].to_vec();
            if init_h0.iter().any(|v| !v.is_zero()) {
                native.transform_slice(&mut init_h0);
            }
            if init_h1.iter().any(|v| !v.is_zero()) {
                native.transform_slice(&mut init_h1);
            }
            let mut out0 = vec![F::zero(); padded_rounds * poly_size];
            let mut out1 = vec![F::zero(); padded_rounds * poly_size];
            let mut acc0 = init_h0;
            let mut acc1 = init_h1;
            let mut tmp = vec![F::zero(); poly_size];
            for r in 0..padded_rounds {
                out0[r * poly_size..(r + 1) * poly_size].copy_from_slice(&acc0);
                out1[r * poly_size..(r + 1) * poly_size].copy_from_slice(&acc1);
                if r < active_rounds {
                    let src0 = r * round_stride + g * poly_size;
                    tmp.copy_from_slice(&sum_prod_lo[src0..src0 + poly_size]);
                    if tmp.iter().any(|v| !v.is_zero()) {
                        native.transform_slice(&mut tmp);
                        for (a, &b) in acc0.iter_mut().zip(&tmp) {
                            *a += b;
                        }
                    }
                    tmp.copy_from_slice(&sum_prod_hi[src0..src0 + poly_size]);
                    if tmp.iter().any(|v| !v.is_zero()) {
                        native.transform_slice(&mut tmp);
                        for (a, &b) in acc1.iter_mut().zip(&tmp) {
                            *a += b;
                        }
                    }
                }
            }
            Ok((out0, out1))
        })
        .collect::<Result<Vec<_>, _>>()?;
    {
        let (ac0_lo, ac0_hi) = ntt_ac0.split_at_mut(half_len);
        rayon::join(
            || {
                ac0_lo
                    .par_chunks_exact_mut(round_stride)
                    .enumerate()
                    .for_each(|(r, dst_round)| {
                        for (g, (g0, _)) in per_gate_ac0.iter().enumerate() {
                            dst_round[g * poly_size..(g + 1) * poly_size]
                                .copy_from_slice(&g0[r * poly_size..(r + 1) * poly_size]);
                        }
                    });
            },
            || {
                ac0_hi
                    .par_chunks_exact_mut(round_stride)
                    .enumerate()
                    .for_each(|(r, dst_round)| {
                        for (g, (_, g1)) in per_gate_ac0.iter().enumerate() {
                            dst_round[g * poly_size..(g + 1) * poly_size]
                                .copy_from_slice(&g1[r * poly_size..(r + 1) * poly_size]);
                        }
                    });
            },
        );
    }
    drop(per_gate_ac0);

    let gate_deltas: Vec<Vec<F>> = plans
        .par_iter()
        .map(|pl| Ok(pl.delta_table::<F>(width)?.values().to_vec()))
        .collect::<Result<Vec<_>, Error>>()?;
    {
        let (d_lo, d_hi) = delta_vals.split_at_mut(half_len);
        d_lo[..active_total]
            .par_chunks_exact_mut(round_stride)
            .enumerate()
            .for_each(|(r, dst_round)| {
                for (g, dg) in gate_deltas.iter().enumerate() {
                    dst_round[g * poly_size..(g + 1) * poly_size]
                        .copy_from_slice(&dg[r * poly_size..(r + 1) * poly_size]);
                }
            });
        d_hi[..active_total].copy_from_slice(&d_lo[..active_total]);
    }
    drop(gate_deltas);

    {
        let (e_lo, e_hi) = ntt_e.split_at_mut(half_len);
        let (r0, r1) = rayon::join(
            || {
                e_lo[..active_total]
                    .par_chunks_exact_mut(poly_size)
                    .enumerate()
                    .try_for_each(|(pi, dst)| {
                        let off = pi * poly_size;
                        for j in 0..d {
                            let sc = powers[j];
                            let src = &digits_u8[j][off..off + poly_size];
                            for (o, &b) in dst.iter_mut().zip(src.iter()) {
                                if b != 0 {
                                    *o += sc * u8_lut[b as usize];
                                }
                            }
                        }
                        if dst.iter().any(|v| !v.is_zero()) {
                            F::get_ntt_table(log_n).map_err(convert)?.transform_slice(dst);
                        }
                        Ok::<(), Error>(())
                    })
            },
            || {
                e_hi[..active_total]
                    .par_chunks_exact_mut(poly_size)
                    .enumerate()
                    .try_for_each(|(pi, dst)| {
                        let off = pi * poly_size;
                        for j in 0..d {
                            let sc = powers[j];
                            let src = &digits_u8[d + j][off..off + poly_size];
                            for (o, &b) in dst.iter_mut().zip(src.iter()) {
                                if b != 0 {
                                    *o += sc * u8_lut[b as usize];
                                }
                            }
                        }
                        if dst.iter().any(|v| !v.is_zero()) {
                            F::get_ntt_table(log_n).map_err(convert)?.transform_slice(dst);
                        }
                        Ok::<(), Error>(())
                    })
            },
        );
        r0?;
        r1?;
    }

    let tbl_ac0 = PackedTable::new(stacked_vars, width, ntt_ac0).map_err(convert)?;
    let tbl_delta = PackedTable::new(stacked_vars, width, delta_vals).map_err(convert)?;
    let tbl_e = PackedTable::new(stacked_vars, width, ntt_e).map_err(convert)?;
    let shape = product_shape(stacked_vars, width);
    let (product, subclaim) =
        packed_zero::prove(trans, &shape, &[tbl_ac0, tbl_delta, tbl_e]).map_err(convert)?;

    let gt_queries =
        hypercube_prefix_gt_queries(poly_size, padded_rounds, g_bits, width, &subclaim.query)?;
    let (q_h0, q_h1) = project_half_queries(width, &subclaim.query)?;

    let gt_plans: Vec<VirtualNttQueryPlan<F>> = gt_queries
        .iter()
        .map(|q| VirtualNttQueryPlan::new(poly_size, width, q).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?;
    let plan_h0 = VirtualNttQueryPlan::new(poly_size, width, &q_h0).map_err(convert)?;
    let plan_h1 = VirtualNttQueryPlan::new(poly_size, width, &q_h1).map_err(convert)?;

    let co2d_gt_ntt_values: Vec<Vec<F>> = gt_plans
        .par_iter()
        .map(|pl| {
            pl.evaluate_active_halves(sum_prod_lo, sum_prod_hi, stacked_vars)
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .map(|v| stacked_parameters.normalize_values(v))
        .collect();
    let digit_a_ntt_values: Vec<Vec<F>> = (0..d)
        .into_par_iter()
        .map(|j| {
            plan_h0
                .evaluate_u8_half_dup(&digits_u8[j], stacked_vars)
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .map(|v| stacked_parameters.normalize_values(v))
        .collect();
    let digit_b_ntt_values: Vec<Vec<F>> = (0..d)
        .into_par_iter()
        .map(|j| {
            plan_h1
                .evaluate_u8_half_dup(&digits_u8[d + j], stacked_vars)
                .map_err(convert)
        })
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .map(|v| stacked_parameters.normalize_values(v))
        .collect();

    let init_ntt_at_q = stacked_parameters.normalize_values(hypercube_eval_init_ntt_at_query(
        poly_size,
        padded_rounds,
        g_bits,
        width,
        initials,
        &subclaim.query,
    )?);
    let mut term_ac0 = init_ntt_at_q.clone();
    for gt_v in &co2d_gt_ntt_values {
        for (o, &x) in term_ac0.iter_mut().zip(gt_v.iter()) {
            *o += x;
        }
    }
    let term_ac0 = stacked_parameters.normalize_values(term_ac0);
    let term_delta = stacked_parameters.normalize_values(hypercube_eval_delta_at_query(
        plans,
        g_bits,
        width,
        &subclaim.query,
    )?);
    let term_e = stacked_parameters.normalize_values(reconstruct_virtual_ext_input_terminal(
        width,
        radix,
        &digit_a_ntt_values,
        &digit_b_ntt_values,
    ));
    subclaim
        .check(&shape, &[term_ac0, term_delta.clone(), term_e])
        .map_err(convert)?;

    trans.append_message(
        b"HasteBoots hypercube prefix-acc monomial values v18",
        &(&co2d_gt_ntt_values, &digit_a_ntt_values, &digit_b_ntt_values),
    );
    Ok((
        HypercubePrefixMonomialProof {
            product,
            co2d_gt_ntt_values,
            digit_a_ntt_values,
            digit_b_ntt_values,
        },
        gt_queries,
        q_h0,
        q_h1,
        subclaim.query,
        init_ntt_at_q,
        term_delta,
    ))
}

#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_prefix_monomial_compact<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    stacked_parameters: &P,
    digits_u8: &[Vec<u8>],
    sum_prod_lo: &[F],
    sum_prod_hi: &[F],
    d: usize,
    radix: F,
) -> Result<
    (
        HypercubePrefixMonomialProof<F>,
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (proof, gt_queries, q_h0, q_h1, _, _, _) =
        prove_hypercube_prefix_monomial_compact_with_query::<F, H, P>(
            trans,
            plans,
            initials,
            stacked_parameters,
            digits_u8,
            sum_prod_lo,
            sum_prod_hi,
            d,
            radix,
            false,
        )?;
    Ok((proof, gt_queries, q_h0, q_h1))
}

/// Verify Protocol-18 Hypercube-Stacked Prefix-Sum Monomial proof with optional private-init
/// or zero-wire terminal overrides, returning `(gt_queries, q_h0, q_h1, subclaim.query)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_hypercube_prefix_monomial_with_overrides<F, H, P>(
    trans: &mut Transcript<F>,
    plans: Option<&[Plan]>,
    zero_wire_shape: Option<(usize, usize, usize, usize)>,
    initials: Option<&[&[F]]>,
    init_ntt_override: Option<&[F]>,
    delta_override: Option<&[F]>,
    stacked_parameters: &P,
    d: usize,
    radix: F,
    proof: &HypercubePrefixMonomialProof<F>,
) -> Result<
    (
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let width = stacked_parameters.width();
    let stacked_vars = stacked_parameters.num_vars();
    let (num_gates, poly_size, padded_rounds, active_rounds, hide_plans) =
        match (plans, zero_wire_shape) {
            (Some(ps), None) => {
                if ps.is_empty() {
                    return Err(error("hypercube prefix monomial gate count mismatch"));
                }
                let ps0 = &ps[0];
                let poly_size = ps0.polynomial_size();
                let padded_rounds = ps0.padded_rounds();
                let active_rounds = ps0.rotations().len();
                let exp_vars = ps0.variables(width)?;
                for plan in ps {
                    if plan.polynomial_size() != poly_size
                        || plan.padded_rounds() != padded_rounds
                        || plan.rotations().len() != active_rounds
                        || plan.variables(width)? != exp_vars
                    {
                        return Err(error("incompatible monomial plan dimensions in v18 batch"));
                    }
                }
                (ps.len(), poly_size, padded_rounds, active_rounds, false)
            }
            (None, Some((ng, ps, pr, ar))) => {
                if ng == 0
                    || !ps.is_power_of_two()
                    || !pr.is_power_of_two()
                    || delta_override.is_none()
                {
                    return Err(error("hypercube prefix monomial zero-wire shape invalid"));
                }
                (ng, ps, pr, ar, true)
            }
            _ => return Err(error("hypercube prefix monomial plans/zero_wire_shape mismatch")),
        };
    if let Some(inits) = initials {
        if inits.len() != num_gates {
            return Err(error("hypercube prefix monomial gate count mismatch"));
        }
    }
    let r_vars = padded_rounds.ilog2() as usize;
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let exp_vars = (poly_size / width).ilog2() as usize + r_vars + 1;
    if stacked_vars != exp_vars + g_bits {
        return Err(error("hypercube prefix monomial stacked_vars mismatch"));
    }
    if proof.co2d_gt_ntt_values.len() != r_vars
        || proof.digit_a_ntt_values.len() != d
        || proof.digit_b_ntt_values.len() != d
        || proof.co2d_gt_ntt_values.iter().any(|v| v.len() != width)
        || proof.digit_a_ntt_values.iter().any(|v| v.len() != width)
        || proof.digit_b_ntt_values.iter().any(|v| v.len() != width)
    {
        return Err(error("hypercube prefix monomial proof shape mismatch"));
    }
    for v in proof
        .co2d_gt_ntt_values
        .iter()
        .chain(&proof.digit_a_ntt_values)
        .chain(&proof.digit_b_ntt_values)
    {
        stacked_parameters.validate_values(v).map_err(convert)?;
    }

    if hide_plans {
        trans.append_message(
            b"HasteBoots hypercube prefix-acc monomial zero-wire v18",
            &(
                num_gates as u64,
                stacked_vars as u64,
                poly_size as u64,
                padded_rounds as u64,
                active_rounds as u64,
                stacked_parameters.context().map_err(convert)?,
            ),
        );
    } else {
        trans.append_message(
            b"HasteBoots hypercube prefix-acc monomial v18",
            &(
                num_gates as u64,
                stacked_vars as u64,
                plans.unwrap(),
                stacked_parameters.context().map_err(convert)?,
            ),
        );
    }
    let shape = product_shape(stacked_vars, width);
    let subclaim = packed_zero::verify(trans, &shape, &proof.product).map_err(convert)?;
    let gt_queries =
        hypercube_prefix_gt_queries(poly_size, padded_rounds, g_bits, width, &subclaim.query)?;
    let (q_h0, q_h1) = project_half_queries(width, &subclaim.query)?;

    let mut term_ac0 = if let Some(ov) = init_ntt_override {
        if ov.len() != width {
            return Err(error("hypercube prefix monomial init_ntt_override width mismatch"));
        }
        stacked_parameters.validate_values(ov).map_err(convert)?;
        ov.to_vec()
    } else {
        let inits = initials.ok_or_else(|| error("missing initials for monomial verify"))?;
        hypercube_eval_init_ntt_at_query(
            poly_size,
            padded_rounds,
            g_bits,
            width,
            inits,
            &subclaim.query,
        )?
    };
    for gt_v in &proof.co2d_gt_ntt_values {
        for (o, &x) in term_ac0.iter_mut().zip(gt_v.iter()) {
            *o += x;
        }
    }
    let term_ac0 = stacked_parameters.normalize_values(term_ac0);
    let term_delta = if let Some(ov) = delta_override {
        if ov.len() != width {
            return Err(error("hypercube prefix monomial delta_override width mismatch"));
        }
        stacked_parameters.validate_values(ov).map_err(convert)?;
        stacked_parameters.normalize_values(ov.to_vec())
    } else {
        stacked_parameters.normalize_values(hypercube_eval_delta_at_query(
            plans.ok_or_else(|| error("missing plans for monomial verify"))?,
            g_bits,
            width,
            &subclaim.query,
        )?)
    };
    let term_e = stacked_parameters.normalize_values(reconstruct_virtual_ext_input_terminal(
        width,
        radix,
        &proof.digit_a_ntt_values,
        &proof.digit_b_ntt_values,
    ));
    subclaim
        .check(&shape, &[term_ac0, term_delta, term_e])
        .map_err(convert)?;

    trans.append_message(
        b"HasteBoots hypercube prefix-acc monomial values v18",
        &(
            &proof.co2d_gt_ntt_values,
            &proof.digit_a_ntt_values,
            &proof.digit_b_ntt_values,
        ),
    );
    Ok((gt_queries, q_h0, q_h1, subclaim.query))
}

/// Verify Protocol-18 Hypercube-Stacked Prefix-Sum Monomial proof (`CONSTANT` size in `K`!).
#[allow(clippy::too_many_arguments)]
pub fn verify_hypercube_prefix_monomial<F, H, P>(
    trans: &mut Transcript<F>,
    plans: &[Plan],
    initials: &[&[F]],
    stacked_parameters: &P,
    d: usize,
    radix: F,
    proof: &HypercubePrefixMonomialProof<F>,
) -> Result<
    (
        Vec<Vec<MatrixPair<F>>>,
        Vec<MatrixPair<F>>,
        Vec<MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (gt_queries, q_h0, q_h1, _) = verify_hypercube_prefix_monomial_with_overrides::<F, H, P>(
        trans,
        Some(plans),
        None,
        Some(initials),
        None,
        None,
        stacked_parameters,
        d,
        radix,
        proof,
    )?;
    Ok((gt_queries, q_h0, q_h1))
}

#[test]
fn hypercube_round_outer_prefix_monomial_exact_identity() {
    use algebra::{Field, Goldilocks, matrix_weighted::Matrix};
    use num_traits::Zero;
    use rand::{SeedableRng, rngs::StdRng};
    type F = Goldilocks;
    let mut rng = StdRng::seed_from_u64(1801);
    let poly_size = 16usize;
    let active_rounds = 5usize;
    let padded_rounds = 8usize;
    let num_gates = 3usize;
    let k_pad = 4usize;
    let g_bits = 2usize;
    let width = 4usize;
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let stacked_vars = c_vars + g_bits + r_vars + 1;
    let round_stride = k_pad * poly_size;
    let half_len = padded_rounds * round_stride;

    let plans: Vec<Plan> = (0..num_gates)
        .map(|g| {
            Plan::new(
                poly_size,
                (0..active_rounds).map(|r| (g * 7 + r * 5) % (2 * poly_size)).collect(),
            )
            .unwrap()
        })
        .collect();
    let query: Vec<MatrixPair<F>> = (0..stacked_vars)
        .map(|_| MatrixPair {
            zero: Matrix::new(
                width,
                (0..width * width).map(|_| F::random(&mut rng)).collect(),
            )
            .unwrap(),
            one: Matrix::new(
                width,
                (0..width * width).map(|_| F::random(&mut rng)).collect(),
            )
            .unwrap(),
        })
        .collect();

    // 1. Check `hypercube_eval_delta_at_query` vs direct stacked delta table!
    let mut delta_vals = vec![F::zero(); 2 * half_len];
    for (g, pl) in plans.iter().enumerate() {
        let dg = pl.delta_table::<F>(width).unwrap();
        for r in 0..padded_rounds {
            let off = r * round_stride + g * poly_size;
            delta_vals[off..off + poly_size]
                .copy_from_slice(&dg.values()[r * poly_size..(r + 1) * poly_size]);
            delta_vals[half_len + off..half_len + off + poly_size]
                .copy_from_slice(&dg.values()[r * poly_size..(r + 1) * poly_size]);
        }
    }
    let direct_delta = PackedTable::new(stacked_vars, width, delta_vals)
        .unwrap()
        .evaluate(&query)
        .unwrap();
    assert_eq!(
        direct_delta,
        hypercube_eval_delta_at_query(&plans, g_bits, width, &query).unwrap()
    );

    // 2. Check `hypercube_prefix_gt_queries` + `hypercube_eval_init_ntt_at_query` vs direct!
    let mut co2d_vals = vec![F::zero(); 2 * half_len];
    for half in 0..2 {
        for r in 0..active_rounds {
            for g in 0..num_gates {
                let off = half * half_len + r * round_stride + g * poly_size;
                for k in 0..poly_size {
                    co2d_vals[off + k] = F::random(&mut rng);
                }
            }
        }
    }
    let inits: Vec<Vec<F>> = (0..num_gates)
        .map(|_| (0..2 * poly_size).map(|_| F::random(&mut rng)).collect())
        .collect();
    let init_refs: Vec<&[F]> = inits.iter().map(Vec::as_slice).collect();
    let co2d_tbl = PackedTable::new(stacked_vars, width, co2d_vals.clone()).unwrap();
    let native = F::get_ntt_table(poly_size.ilog2()).unwrap();
    let mut direct_ac0 = vec![F::zero(); 2 * half_len];
    for g in 0..num_gates {
        for half in 0..2 {
            let mut acc = inits[g][half * poly_size..(half + 1) * poly_size].to_vec();
            native.transform_slice(&mut acc);
            let mut tmp = vec![F::zero(); poly_size];
            for r in 0..padded_rounds {
                let off = half * half_len + r * round_stride + g * poly_size;
                direct_ac0[off..off + poly_size].copy_from_slice(&acc);
                tmp.copy_from_slice(&co2d_vals[off..off + poly_size]);
                native.transform_slice(&mut tmp);
                for (a, &b) in acc.iter_mut().zip(&tmp) {
                    *a += b;
                }
            }
        }
    }
    let direct_ac0_eval = PackedTable::new(stacked_vars, width, direct_ac0)
        .unwrap()
        .evaluate(&query)
        .unwrap();
    let gt_qs = hypercube_prefix_gt_queries(poly_size, padded_rounds, g_bits, width, &query).unwrap();
    let mut recon = hypercube_eval_init_ntt_at_query(
        poly_size,
        padded_rounds,
        g_bits,
        width,
        &init_refs,
        &query,
    )
    .unwrap();
    for q in &gt_qs {
        let v = VirtualNttQueryPlan::new(poly_size, width, q)
            .unwrap()
            .evaluate(&co2d_tbl)
            .unwrap();
        for (o, &x) in recon.iter_mut().zip(&v) {
            *o += x;
        }
    }
    assert_eq!(direct_ac0_eval, recon);
}

#[test]
fn prefix_gt_and_delta_plan_exact_identity() {
    use algebra::{Field, Goldilocks, matrix_weighted::Matrix};
    use num_traits::Zero;
    use rand::{SeedableRng, rngs::StdRng};
    type F = Goldilocks;
    let mut rng = StdRng::seed_from_u64(1701);
    let poly_size = 16usize;
    let active_rounds = 5usize;
    let padded_rounds = 8usize;
    let width = 4usize;
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let vars = c_vars + r_vars + 1;

    // 1. Verify `Plan::evaluate_delta` matches `Plan::delta_table().evaluate()` bit-for-bit.
    let plan = Plan::new(poly_size, vec![0, 3, 15, 22, 31]).unwrap();
    let delta_tbl = plan.delta_table::<F>(width).unwrap();
    let query: Vec<MatrixPair<F>> = (0..vars)
        .map(|_| MatrixPair {
            zero: Matrix::new(
                width,
                (0..width * width).map(|_| F::random(&mut rng)).collect(),
            )
            .unwrap(),
            one: Matrix::new(
                width,
                (0..width * width).map(|_| F::random(&mut rng)).collect(),
            )
            .unwrap(),
        })
        .collect();
    assert_eq!(
        delta_tbl.evaluate(&query).unwrap(),
        plan.evaluate_delta(width, &query).unwrap()
    );

    // 2. Verify `prefix_gt_round_queries` + `eval_init_ntt_at_query` match direct prefix-sum
    //    table evaluation bit-for-bit on random non-commutative `MatrixPair`s!
    let half_len = padded_rounds * poly_size;
    let mut co2d_vals = vec![F::zero(); 2 * half_len];
    for half in 0..2 {
        for r in 0..active_rounds {
            let off = half * half_len + r * poly_size;
            for k in 0..poly_size {
                co2d_vals[off + k] = F::random(&mut rng);
            }
        }
    }
    let init: Vec<F> = (0..2 * poly_size).map(|_| F::random(&mut rng)).collect();
    let co2d_tbl = PackedTable::new(vars, width, co2d_vals.clone()).unwrap();
    let ntt_co2d = transform(&plan, &co2d_tbl).unwrap();
    let native = F::get_ntt_table(poly_size.ilog2()).unwrap();
    let mut init_ntt_h0 = init[..poly_size].to_vec();
    let mut init_ntt_h1 = init[poly_size..].to_vec();
    native.transform_slice(&mut init_ntt_h0);
    native.transform_slice(&mut init_ntt_h1);

    let mut direct_ac0_ntt = vec![F::zero(); 2 * half_len];
    for (half, init_h) in [(0usize, &init_ntt_h0), (1usize, &init_ntt_h1)] {
        let mut acc = init_h.clone();
        for r in 0..padded_rounds {
            let off = half * half_len + r * poly_size;
            direct_ac0_ntt[off..off + poly_size].copy_from_slice(&acc);
            for (a, &b) in acc
                .iter_mut()
                .zip(&ntt_co2d.values()[off..off + poly_size])
            {
                *a += b;
            }
        }
    }
    let direct_eval = PackedTable::new(vars, width, direct_ac0_ntt)
        .unwrap()
        .evaluate(&query)
        .unwrap();

    let gt_queries = prefix_gt_round_queries(poly_size, padded_rounds, width, &query).unwrap();
    let mut recon = eval_init_ntt_at_query(poly_size, padded_rounds, width, &init, &query).unwrap();
    for q in &gt_queries {
        let v = VirtualNttQueryPlan::new(poly_size, width, q)
            .unwrap()
            .evaluate(&co2d_tbl)
            .unwrap();
        for (o, &x) in recon.iter_mut().zip(&v) {
            *o += x;
        }
    }
    assert_eq!(direct_eval, recon);

    // 3. Verify `sum_all_rounds_query` matches `final_acc - init` bit-for-bit!
    let mut final_minus_init = vec![F::zero(); 2 * poly_size];
    for half in 0..2 {
        for r in 0..active_rounds {
            let off = half * half_len + r * poly_size;
            for k in 0..poly_size {
                final_minus_init[half * poly_size + k] += co2d_vals[off + k];
            }
        }
    }
    let q_sum = sum_all_rounds_query(
        poly_size,
        padded_rounds,
        width,
        &query[..c_vars],
        &query[vars - 1],
    )
    .unwrap();
    let sum_eval = co2d_tbl.evaluate(&q_sum).unwrap();
    let mut fin_q = query[..c_vars].to_vec();
    fin_q.push(query[vars - 1].clone());
    let direct_fin = PackedTable::new(c_vars + 1, width, final_minus_init)
        .unwrap()
        .evaluate(&fin_q)
        .unwrap();
    assert_eq!(sum_eval, direct_fin);
}

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) mod audit;
