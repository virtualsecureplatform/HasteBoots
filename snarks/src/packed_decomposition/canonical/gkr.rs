//! Radix reconstruction and canonicity using zero-helper-commitment LogUp-GKR
//! (`refs/2023-1284.pdf`) across all limbs.
use super::*;
use crate::packed_extension_lookup::canonical::gkr as comparisons;

/// Radix decomposition proof using LogUp-GKR and multi-root batched openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F: Field, EF: Field, O, M> {
    /// Original borrow roots, in least-significant-first order.
    pub borrow_commitments: Vec<Commitment<O>>,
    /// Reconstruction and initial/final zero-borrow identities.
    pub linear: packed_linear::BatchedCanonicalProof<F, M>,
    /// All limb transitions proved via batched LogUp-GKR with zero helper roots.
    pub comparisons: comparisons::Proof<F, EF, M>,
}

fn bind<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    trans.append_message(b"packed canonical gkr radix decomposition v2 interior", &());
    super::bind::<F, EF, H, P>(trans, config, source, borrow, helper, digits)
}

/// Only the radix reconstruction relation `source = sum_{i=0}^{d-1} B^i * digit[i]`.
/// Zero endpoint borrows (`b_0 = 0`, `b_d = 0`) are enforced directly by the endpoint
/// comparison tables, eliminating both zero-borrow commitments and all borrow linear openings.
fn reconstruction_relations<F: PrimeField>(config: &Config) -> Result<Vec<Relation<F>>, Error> {
    let d = config.num_digits::<F>()?;
    let mut power = F::one();
    let radix = field::<F>(config.radix()?)?;
    let mut terms = vec![(-F::one(), 0)];
    for i in 0..d {
        terms.push((power, i + 1));
        power *= radix;
    }
    Ok(vec![Relation { terms }])
}

/// Comparison requests over registry `[digits[0..d], interior_borrows[0..d-1]]`:
/// limb `0` enforces `borrow_in = 0` directly and limb `d - 1` enforces `borrow_out = 0` directly.
fn comparison_requests_interior<F: PrimeField>(
    config: &Config,
) -> Result<Vec<comparisons::Request<F>>, Error> {
    let d = config.num_digits::<F>()?;
    let radix = config.radix()?;
    let mut requests = Vec::with_capacity(d);
    if d == 1 {
        let bound = config.modulus_digit::<F>(0)?;
        let table: Vec<Vec<F>> = (0..=bound).map(|v| Ok(vec![field::<F>(v)?])).collect::<Result<_, Error>>()?;
        let cfg = crate::packed_tuple_lookup::Config::new(
            config.logical_len(),
            table,
            config.repetitions(),
        )
        .map_err(convert)?;
        requests.push(comparisons::Request {
            config: cfg,
            source_slots: vec![0],
        });
        return Ok(requests);
    }
    for i in 0..d {
        let bound = config.modulus_digit::<F>(i)?;
        if i == 0 {
            let table: Vec<Vec<F>> = (0..radix)
                .map(|v| Ok(vec![field::<F>(v)?, field::<F>(usize::from(v > bound))?]))
                .collect::<Result<_, Error>>()?;
            let cfg = crate::packed_tuple_lookup::Config::new(
                config.logical_len(),
                table,
                config.repetitions(),
            )
            .map_err(convert)?;
            requests.push(comparisons::Request {
                config: cfg,
                source_slots: vec![0, d],
            });
        } else if i + 1 == d {
            let mut table = Vec::with_capacity(2 * radix);
            for v in 0..radix {
                for b_in in 0..2 {
                    if v + b_in <= bound {
                        table.push(vec![field::<F>(v)?, field::<F>(b_in)?]);
                    }
                }
            }
            let cfg = crate::packed_tuple_lookup::Config::new(
                config.logical_len(),
                table,
                config.repetitions(),
            )
            .map_err(convert)?;
            requests.push(comparisons::Request {
                config: cfg,
                source_slots: vec![i, d + i - 1],
            });
        } else {
            let cfg = crate::packed_tuple_lookup::Config::new(
                config.logical_len(),
                config.comparison_table::<F>(i)?,
                config.repetitions(),
            )
            .map_err(convert)?;
            requests.push(comparisons::Request {
                config: cfg,
                source_slots: vec![i, d + i - 1, d + i],
            });
        }
    }
    Ok(requests)
}

/// Prove radix decomposition and canonical limb comparisons using LogUp-GKR.
pub fn prove<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_with_statistics::<F, EF, H, P, R>(
        trans,
        config,
        source,
        borrow,
        helper,
        digits,
        &mut crate::packed_extension_lookup::ProverStatistics::default(),
        rng,
    )
}

/// Prove radix decomposition using LogUp-GKR with lookup phase counters.
pub fn prove_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = digits.iter().map(|d| d.verifier()).collect();
    bind::<F, EF, H, P>(trans, config, &source.verifier(), borrow, helper, &public)?;
    let columns = borrow_tables_interior::<F, H, P>(config, source, digits)?;
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition interior borrow roots",
        &borrow_commitments,
    );
    let borrows: Vec<_> = borrow_commitments
        .iter()
        .zip(&states)
        .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
            parameters: borrow,
            commitment,
            state,
        })
        .collect();
    let mut linear_sources = Vec::with_capacity(digits.len() + 1);
    linear_sources.push(source);
    linear_sources.extend(digits.iter().copied());
    let linear = packed_linear::prove_batched_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations::<F>(config)?,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits.iter().copied().chain(borrows.iter()).collect();
    let comparisons = comparisons::prove_with_statistics::<F, EF, H, P, R>(
        trans,
        helper,
        &registry,
        &comparison_requests_interior::<F>(config)?,
        statistics,
        rng,
    )
    .map_err(convert)?;
    Ok(Proof {
        borrow_commitments,
        linear,
        comparisons,
    })
}

/// Verify reconstruction, zero borrow endpoints, and LogUp-GKR limb comparisons.
pub fn verify<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &Proof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, EF, H, P>(trans, config, source, borrow, helper, digits)?;
    let d = config.num_digits::<F>()?;
    if proof.borrow_commitments.len() != d.saturating_sub(1) {
        return Err(error("decomposition proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition interior borrow roots",
        &proof.borrow_commitments,
    );
    let borrows: Vec<_> = proof
        .borrow_commitments
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: borrow,
            commitment,
        })
        .collect();
    let mut linear_sources = Vec::with_capacity(d + 1);
    for s in std::iter::once(source).chain(digits) {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    packed_linear::verify_batched_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits
        .iter()
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    comparisons::verify::<F, EF, H, P>(
        trans,
        helper,
        &registry,
        &comparison_requests_interior::<F>(config)?,
        &proof.comparisons,
    )
    .map_err(convert)
}
