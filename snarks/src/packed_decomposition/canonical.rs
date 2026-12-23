//! Canonical radix decomposition with backend-authenticated extension comparisons.
//! Trusted source/digit roots stay fixed; borrow and reciprocal roots are helpers.
use super::*;
use crate::{
    packed_extension_lookup::canonical as lookup,
    packed_oracle::{CanonicalProverOracle, CanonicalVerifierOracle},
};
use algebra::{AbstractExtensionField, Field};
use pcs::matrix_weighted::backend::CanonicalPcs;
use rand::{CryptoRng, Rng};
use rayon::prelude::*;

/// Reconstruction, zero borrow endpoints, and every limb's integer comparison.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F: Field, EF: Field, O, L, B> {
    pub borrow_commitments: Vec<Commitment<O>>,
    pub linear: packed_linear::CanonicalProof<F, L>,
    pub comparisons: Vec<lookup::Proof<F, EF, O, B>>,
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
    config.validate::<F>()?;
    if digits.len() != config.num_digits::<F>()? {
        return Err(error("canonical digit count"));
    }
    let pp = source.parameters;
    let width = pp.width();
    let scalar_vars = pp
        .num_vars()
        .checked_add(width.checked_ilog2().ok_or_else(|| error("source width"))? as usize)
        .ok_or_else(|| error("source capacity overflow"))?;
    let capacity = 1usize
        .checked_shl(u32::try_from(scalar_vars).map_err(convert)?)
        .ok_or_else(|| error("source capacity overflow"))?;
    if pp.num_vars() == 0
        || !width.is_power_of_two()
        || width < EF::D
        || EF::D == 0
        || config.logical_len() > capacity
        || (helper.width() != width && helper.width() != EF::D)
        || helper.num_vars() != scalar_vars
        || borrow.width() != width
        || borrow.num_vars() != pp.num_vars()
        || digits
            .iter()
            .any(|d| d.parameters.width() != width || d.parameters.num_vars() != pp.num_vars())
    {
        return Err(error("source/borrow/helper dimensions"));
    }
    let contexts = std::iter::once(source)
        .chain(digits)
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    trans.append_message(
        b"packed canonical backend radix decomposition v1",
        &(
            config,
            F::MODULUS_VALUE.to_string(),
            EF::D,
            borrow.context().map_err(convert)?,
            helper.context().map_err(convert)?,
            contexts,
        ),
    );
    Ok(())
}
fn borrow_tables<F, H, P>(
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<Vec<PackedTable<F>>, Error>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let pp = source.parameters;
    let d = config.num_digits::<F>()?;
    for s in std::iter::once(source).chain(digits.iter().copied()) {
        s.table().validate().map_err(convert)?;
        if s.table().num_vars() != pp.num_vars() || s.table().width() != pp.width() {
            return Err(error("source table shape"));
        }
    }
    let total_len = source.table().values().len();
    let logical_len = config.logical_len();
    let radix = config.radix()?;
    let bounds = (0..d)
        .map(|i| config.modulus_digit::<F>(i))
        .collect::<Result<Vec<_>, _>>()?;
    let digit_slices: Vec<&[F]> = digits.iter().map(|dig| dig.table().values()).collect();
    let zero_f = F::zero();
    let one_f = F::one();
    let chunk_size = 4096usize;
    let num_chunks = logical_len.div_ceil(chunk_size);
    let chunk_results: Vec<Vec<Vec<F>>> = (0..num_chunks)
        .into_par_iter()
        .map(|chunk_idx| {
            let start = chunk_idx * chunk_size;
            let end = (start + chunk_size).min(logical_len);
            let len = end - start;
            let mut local = vec![vec![zero_f; len]; d];
            for offset in 0..len {
                let row = start + offset;
                let mut carry = 0usize;
                for i in 0..d {
                    let digit: usize = digit_slices[i][row]
                        .canonicalized()
                        .value()
                        .try_into()
                        .map_err(|_| error("digit conversion"))?;
                    if digit >= radix {
                        return Err(error("out-of-range digit"));
                    }
                    carry = usize::from(digit + carry > bounds[i]);
                    if carry != 0 {
                        local[i][offset] = one_f;
                    }
                }
                if carry != 0 {
                    return Err(error("digit string is not below the modulus"));
                }
            }
            Ok(local)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut borrows = vec![vec![zero_f; total_len]; d + 1];
    borrows[1..]
        .par_iter_mut()
        .enumerate()
        .for_each(|(i, dst)| {
            for (chunk_idx, chunk) in chunk_results.iter().enumerate() {
                let start = chunk_idx * chunk_size;
                let src = &chunk[i];
                dst[start..start + src.len()].copy_from_slice(src);
            }
        });
    borrows
        .into_iter()
        .map(|v| PackedTable::new(pp.num_vars(), pp.width(), v).map_err(convert))
        .collect()
}

/// Build only the `d - 1` interior borrow tables `borrows[1..d]` from raw `PackedTable`s.
pub(super) fn borrow_tables_interior_raw<F>(
    config: &Config,
    num_vars: usize,
    width: usize,
    source: &PackedTable<F>,
    digits: &[&PackedTable<F>],
) -> Result<Vec<PackedTable<F>>, Error>
where
    F: PrimeField,
{
    let d = config.num_digits::<F>()?;
    for s in std::iter::once(source).chain(digits.iter().copied()) {
        s.validate().map_err(convert)?;
        if s.num_vars() != num_vars || s.width() != width {
            return Err(error("source table shape"));
        }
    }
    let total_len = source.values().len();
    let logical_len = config.logical_len();
    let radix = config.radix()?;
    let bounds = (0..d)
        .map(|i| config.modulus_digit::<F>(i))
        .collect::<Result<Vec<_>, _>>()?;
    let digit_slices: Vec<&[F]> = digits.iter().map(|dig| dig.values()).collect();
    let interior = d.saturating_sub(1);
    let zero_f = F::zero();
    let one_f = F::one();
    let chunk_size = 4096usize;
    let num_chunks = logical_len.div_ceil(chunk_size);
    let chunk_results: Vec<Vec<Vec<F>>> = (0..num_chunks)
        .into_par_iter()
        .map(|chunk_idx| {
            let start = chunk_idx * chunk_size;
            let end = (start + chunk_size).min(logical_len);
            let len = end - start;
            let mut local = vec![vec![zero_f; len]; interior];
            for offset in 0..len {
                let row = start + offset;
                let mut carry = 0usize;
                for i in 0..d {
                    let digit: usize = digit_slices[i][row]
                        .canonicalized()
                        .value()
                        .try_into()
                        .map_err(|_| error("digit conversion"))?;
                    if digit >= radix {
                        return Err(error("out-of-range digit"));
                    }
                    carry = usize::from(digit + carry > bounds[i]);
                    if i < interior && carry != 0 {
                        local[i][offset] = one_f;
                    }
                }
                if carry != 0 {
                    return Err(error("digit string is not below the modulus"));
                }
            }
            Ok(local)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut borrows = vec![vec![zero_f; total_len]; interior];
    borrows
        .par_iter_mut()
        .enumerate()
        .for_each(|(i, dst)| {
            for (chunk_idx, chunk) in chunk_results.iter().enumerate() {
                let start = chunk_idx * chunk_size;
                let src = &chunk[i];
                dst[start..start + src.len()].copy_from_slice(src);
            }
        });
    borrows
        .into_iter()
        .map(|v| PackedTable::new(num_vars, width, v).map_err(convert))
        .collect()
}

/// Build only the `d - 1` interior borrow tables `borrows[1..d]` (omitting the fixed-zero
/// endpoint borrows `borrows[0] == 0` and `borrows[d] == 0`).
pub(super) fn borrow_tables_interior<F, H, P>(
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<Vec<PackedTable<F>>, Error>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let pp = source.parameters;
    let digit_tables: Vec<&PackedTable<F>> = digits.iter().map(|d| d.table()).collect();
    borrow_tables_interior_raw(config, pp.num_vars(), pp.width(), source.table(), &digit_tables)
}

/// Prove exact integer digits from original retained source states.
/// Borrow parameters cover one linear opening and one/two adjacent comparisons;
/// reciprocal helper parameters cover two openings per independently committed root.
pub fn prove<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>, Error>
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
/// Prove with lookup phase counters; counters never enter the transcript.
pub fn prove_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = digits.iter().map(|d| d.verifier()).collect();
    bind::<F, EF, H, P>(trans, config, &source.verifier(), borrow, helper, &public)?;
    let columns = borrow_tables::<F, H, P>(config, source, digits)?;
    let (borrow_commitments, states): (Vec<_>, Vec<_>) = columns
        .into_iter()
        .map(|table| borrow.commit(&table, rng).map_err(convert))
        .collect::<Result<Vec<_>, Error>>()?
        .into_iter()
        .unzip();
    trans.append_message(
        b"packed canonical decomposition borrow roots",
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
    let mut linear_sources = vec![source];
    linear_sources.extend(digits.iter().copied());
    linear_sources.extend(borrows.iter());
    let linear =
        packed_linear::prove_canonical::<F, H, P>(trans, &linear_sources, &relations::<F>(config)?)
            .map_err(convert)?;
    let registry: Vec<_> = digits.iter().copied().chain(borrows.iter()).collect();
    let comparisons = comparison_requests::<F>(config)?
        .iter()
        .map(|request| {
            let sources: Vec<_> = request
                .source_slots
                .iter()
                .map(|&slot| registry[slot])
                .collect();
            lookup::prove_with_statistics::<F, EF, H, P, R>(
                trans,
                &request.config,
                helper,
                &sources,
                statistics,
                rng,
            )
            .map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Proof {
        borrow_commitments,
        linear,
        comparisons,
    })
}
/// Verify reconstruction, zero borrow endpoints, ranges and subtraction from p-1.
pub fn verify<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, EF, H, P>(trans, config, source, borrow, helper, digits)?;
    let d = config.num_digits::<F>()?;
    if proof.borrow_commitments.len() != d + 1 || proof.comparisons.len() != d {
        return Err(error("decomposition proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 * d + 2);
    for s in std::iter::once(source).chain(digits).chain(&borrows) {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    packed_linear::verify_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &relations::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits.iter().chain(&borrows).collect();
    for (request, comparison) in comparison_requests::<F>(config)?
        .iter()
        .zip(&proof.comparisons)
    {
        let sources: Vec<_> = request
            .source_slots
            .iter()
            .map(|&slot| CanonicalVerifierOracle {
                parameters: registry[slot].parameters,
                commitment: registry[slot].commitment,
            })
            .collect();
        lookup::verify::<F, EF, H, P>(trans, &request.config, helper, &sources, comparison)
            .map_err(convert)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) mod audit;

#[cfg(test)]
mod wire_tests;

/// All limb comparisons share one scalar point and canonical terminal query.
pub mod shared;

/// All limb comparisons proved via zero-helper-commitment LogUp-GKR (`refs/2023-1284.pdf`).
pub mod gkr;
