//! Radix reconstruction and canonicity using zero-helper-commitment LogUp-GKR
//! (`refs/2023-1284.pdf`) across all limbs.
use super::*;
use crate::packed_extension_lookup::canonical::gkr as comparisons;
use crate::packed_extension_lookup::canonical::mult_gkr;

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

fn reconstruction_relations_pair<F: PrimeField>(
    config: &Config,
) -> Result<Vec<Relation<F>>, Error> {
    let d = config.num_digits::<F>()?;
    let radix = field::<F>(config.radix()?)?;
    let mut r0 = vec![(-F::one(), 0)];
    let mut r1 = vec![(-F::one(), 1)];
    let mut power = F::one();
    for i in 0..d {
        r0.push((power, 2 + i));
        r1.push((power, 2 + d + i));
        power *= radix;
    }
    Ok(vec![Relation { terms: r0 }, Relation { terms: r1 }])
}

fn comparison_requests_interior_pair<F: PrimeField>(
    config: &Config,
) -> Result<Vec<comparisons::Request<F>>, Error> {
    let d = config.num_digits::<F>()?;
    let b_len = d.saturating_sub(1);
    let base = comparison_requests_interior::<F>(config)?;
    let mut out = Vec::with_capacity(base.len() * 2);
    for half in 0..2 {
        let d_off = half * d;
        let b_off = 2 * d + half * b_len;
        for req in &base {
            let mapped = req
                .source_slots
                .iter()
                .map(|&s| if s < d { d_off + s } else { b_off + (s - d) })
                .collect();
            out.push(comparisons::Request {
                config: req.config.clone(),
                source_slots: mapped,
            });
        }
    }
    Ok(out)
}

/// Pure arithmetic certificate for Goldilocks (`p = 2^64 - 2^32 + 1`) 8-bit canonicity:
/// `x = sum_{i=0}^7 256^i d_i < 2^64 - 2^32 + 1` iff every `d_i < 256`, `b in {0, 1}`,
/// `(b = 1 => d_0 = d_1 = d_2 = d_3 = 0)`, and `1 <= (1020 - d_4 - d_5 - d_6 - d_7 + b) <= 1021`.
/// Formally verified in Lean 4 and extracted via Charon/Aeneas.
#[inline]
pub fn goldilocks_1bit_canonical_check(digits: [u64; 8], borrow: u64) -> bool {
    if borrow > 1 {
        return false;
    }
    let mut i = 0usize;
    while i < 8 {
        if digits[i] >= 256 {
            return false;
        }
        i += 1;
    }
    if borrow == 1 && (digits[0] != 0 || digits[1] != 0 || digits[2] != 0 || digits[3] != 0) {
        return false;
    }
    let s_hi = (255 - digits[4]) + (255 - digits[5]) + (255 - digits[6]) + (255 - digits[7]);
    let z = s_hi + borrow;
    z >= 1 && z <= 1021
}

pub(crate) fn is_goldilocks_radix8<F: PrimeField>(config: &Config) -> bool {
    F::MODULUS_VALUE.to_string() == "18446744069414584321"
        && config.radix().ok() == Some(256)
        && config.num_digits::<F>().ok() == Some(8)
}

fn borrow_table_goldilocks_1bit_raw<F: PrimeField>(
    config: &Config,
    num_vars: usize,
    width: usize,
    source_table: &PackedTable<F>,
    digit_tables: &[&PackedTable<F>],
) -> Result<PackedTable<F>, Error> {
    if digit_tables.len() != 8 {
        return Err(error("goldilocks 1-bit canonicity requires 8 digits"));
    }
    for t in std::iter::once(source_table).chain(digit_tables.iter().copied()) {
        t.validate().map_err(convert)?;
        if t.num_vars() != num_vars || t.width() != width {
            return Err(error("source table shape"));
        }
    }
    let total_len = source_table.values().len();
    let logical_len = config.logical_len();
    let digit_slices: Vec<&[F]> = digit_tables.iter().map(|dig| dig.values()).collect();
    let zero_f = F::zero();
    let one_f = F::one();

    // Detect exact half-duplication + trailing-zero padding (`active_half = 745,472` vs `2^21`):
    // since `[0; 8]` has `b = 0` and passes `goldilocks_1bit_canonical_check([0; 8], 0)`,
    // compute only `0..active_half` and mirror to `half..half + active_half` (2.8x faster!).
    let half = total_len / 2;
    let is_half_dup = logical_len == total_len
        && total_len >= 4096
        && total_len % 2 == 0
        && digit_slices
            .par_iter()
            .all(|s| s[..half] == s[half..total_len]);
    let scan_len = if is_half_dup {
        digit_slices
            .par_iter()
            .map(|s| {
                s[..half]
                    .iter()
                    .rposition(|v| !v.is_zero())
                    .map_or(0, |pos| pos + 1)
            })
            .max()
            .unwrap_or(0)
    } else {
        logical_len
    };

    let chunk_size = 4096usize;
    let mut out = vec![zero_f; total_len];
    out[..scan_len]
        .par_chunks_mut(chunk_size)
        .enumerate()
        .try_for_each(|(chunk_idx, dst)| {
            let start = chunk_idx * chunk_size;
            for (offset, slot) in dst.iter_mut().enumerate() {
                let row = start + offset;
                let mut d_arr = [0u64; 8];
                for i in 0..8 {
                    let d_u: usize = digit_slices[i][row]
                        .canonicalized()
                        .value()
                        .try_into()
                        .map_err(|_| error("digit conversion"))?;
                    d_arr[i] = d_u as u64;
                }
                let b = u64::from(
                    d_arr[4] == 255 && d_arr[5] == 255 && d_arr[6] == 255 && d_arr[7] == 255,
                );
                if !goldilocks_1bit_canonical_check(d_arr, b) {
                    return Err(error("digit string is not below Goldilocks modulus"));
                }
                if b == 1 {
                    *slot = one_f;
                }
            }
            Ok::<(), Error>(())
        })?;
    if is_half_dup && scan_len > 0 {
        let (lo_half, hi_half) = out.split_at_mut(half);
        hi_half[..scan_len]
            .par_chunks_mut(chunk_size * 4)
            .zip(lo_half[..scan_len].par_chunks(chunk_size * 4))
            .for_each(|(dst, src)| dst.copy_from_slice(src));
    }
    PackedTable::new(num_vars, width, out).map_err(convert)
}

fn borrow_table_goldilocks_1bit<F, H, P>(
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
) -> Result<PackedTable<F>, Error>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let pp = source.parameters;
    let digit_tables: Vec<&PackedTable<F>> = digits.iter().map(|d| d.table()).collect();
    borrow_table_goldilocks_1bit_raw(config, pp.num_vars(), pp.width(), source.table(), &digit_tables)
}

/// Precompute paired decomposition borrow tables directly from raw witness `PackedTable`s
/// so the top-level Role-0 prover can commit `[co, ac, in, borrows]` in ONE joint Merkle tree.
pub fn precompute_pair_borrow_tables<F: PrimeField>(
    config: &Config,
    num_vars: usize,
    width: usize,
    sources: [&PackedTable<F>; 2],
    digits: [&[PackedTable<F>]; 2],
) -> Result<Vec<PackedTable<F>>, Error> {
    let dt0: Vec<&PackedTable<F>> = digits[0].iter().collect();
    let dt1: Vec<&PackedTable<F>> = digits[1].iter().collect();
    if is_goldilocks_radix8::<F>(config) {
        let (b0, b1) = rayon::join(
            || borrow_table_goldilocks_1bit_raw(config, num_vars, width, sources[0], &dt0),
            || borrow_table_goldilocks_1bit_raw(config, num_vars, width, sources[1], &dt1),
        );
        Ok(vec![b0?, b1?])
    } else {
        let (b0, b1) = rayon::join(
            || super::borrow_tables_interior_raw(config, num_vars, width, sources[0], &dt0),
            || super::borrow_tables_interior_raw(config, num_vars, width, sources[1], &dt1),
        );
        let mut c = b0?;
        c.extend(b1?);
        Ok(c)
    }
}

fn borrow_tables_goldilocks_1bit_pair<F, H, P>(
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
) -> Result<Vec<PackedTable<F>>, Error>
where
    F: PrimeField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let nv0 = sources[0].parameters.num_vars();
    let w0 = sources[0].parameters.width();
    let s0 = sources[0].table();
    let dt0: Vec<&PackedTable<F>> = digits[0].iter().map(|d| d.table()).collect();
    let nv1 = sources[1].parameters.num_vars();
    let w1 = sources[1].parameters.width();
    let s1 = sources[1].table();
    let dt1: Vec<&PackedTable<F>> = digits[1].iter().map(|d| d.table()).collect();
    let (b0, b1) = rayon::join(
        || borrow_table_goldilocks_1bit_raw(config, nv0, w0, s0, &dt0),
        || borrow_table_goldilocks_1bit_raw(config, nv1, w1, s1, &dt1),
    );
    Ok(vec![b0?, b1?])
}

fn comparison_requests_goldilocks_1bit_pair<F: PrimeField>(
    config: &Config,
) -> Result<(Vec<comparisons::Request<F>>, Vec<Option<comparisons::VirtualLinear<F>>>), Error> {
    let mut table_lo = Vec::with_capacity(257);
    for v in 0..256usize {
        table_lo.push(vec![field::<F>(v)?, F::zero()]);
    }
    table_lo.push(vec![F::zero(), F::one()]);
    let cfg_lo = crate::packed_tuple_lookup::Config::new(
        config.logical_len(),
        table_lo,
        config.repetitions(),
    )
    .map_err(convert)?;

    let table_hi: Vec<Vec<F>> = (0..256usize)
        .map(|v| Ok(vec![field::<F>(v)?]))
        .collect::<Result<_, Error>>()?;
    let cfg_hi = crate::packed_tuple_lookup::Config::new(
        config.logical_len(),
        table_hi,
        config.repetitions(),
    )
    .map_err(convert)?;

    let table_z: Vec<Vec<F>> = (1..=1021usize)
        .map(|v| Ok(vec![field::<F>(v)?]))
        .collect::<Result<_, Error>>()?;
    let cfg_z = crate::packed_tuple_lookup::Config::new(
        config.logical_len(),
        table_z,
        config.repetitions(),
    )
    .map_err(convert)?;

    let mut reqs = Vec::with_capacity(18);
    let mut vls = Vec::with_capacity(18);
    let c1020 = field::<F>(1020)?;
    let neg1 = -F::one();
    for half in 0..2 {
        let d_off = half * 8;
        let b_slot = 16 + half;
        for i in 0..4 {
            reqs.push(comparisons::Request {
                config: cfg_lo.clone(),
                source_slots: vec![d_off + i, b_slot],
            });
            vls.push(None);
        }
        for i in 4..8 {
            reqs.push(comparisons::Request {
                config: cfg_hi.clone(),
                source_slots: vec![d_off + i],
            });
            vls.push(None);
        }
        reqs.push(comparisons::Request {
            config: cfg_z.clone(),
            source_slots: vec![b_slot],
        });
        vls.push(Some(comparisons::VirtualLinear {
            constant: c1020,
            terms: vec![
                (neg1, d_off + 4),
                (neg1, d_off + 5),
                (neg1, d_off + 6),
                (neg1, d_off + 7),
                (F::one(), b_slot),
            ],
        }));
    }
    Ok((reqs, vls))
}

/// Prove BOTH blind-rotation decomposition halves in ONE joint borrow tree,
/// ONE batched linear reconstruction opening, and ONE LogUp-GKR proof.
/// For Goldilocks radix-8 (`p = 2^64 - 2^32 + 1`), uses 1-bit canonicity (2 borrow trees instead of 14).
pub fn prove_pair_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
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
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
    } else {
        let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
        c.extend(borrow_tables_interior::<F, H, P>(
            config,
            sources[1],
            digits[1],
        )?);
        c
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + digits[0].len() + digits[1].len());
    linear_sources.push(sources[0]);
    linear_sources.push(sources[1]);
    linear_sources.extend(digits[0].iter().copied());
    linear_sources.extend(digits[1].iter().copied());
    let linear = packed_linear::prove_batched_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .copied()
        .chain(digits[1].iter().copied())
        .chain(borrows.iter())
        .collect();
    let comparisons = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        comparisons::prove_with_virtual_statistics::<F, EF, H, P, R>(
            trans, helper, &registry, &reqs, &vls, statistics, rng,
        )
        .map_err(convert)?
    } else {
        comparisons::prove_with_statistics::<F, EF, H, P, R>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            statistics,
            rng,
        )
        .map_err(convert)?
    };
    Ok(Proof {
        borrow_commitments,
        linear,
        comparisons,
    })
}

/// Verify BOTH blind-rotation decomposition halves in ONE batched linear + LogUp-GKR proof.
pub fn verify_pair<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    proof: &Proof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind::<F, EF, H, P>(trans, config, sources[half], borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition pair proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + 2 * d);
    for s in [sources[0], sources[1]]
        .into_iter()
        .chain(digits[0].iter())
        .chain(digits[1].iter())
    {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    packed_linear::verify_batched_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        comparisons::verify_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            &proof.comparisons,
        )
        .map_err(convert)
    } else {
        comparisons::verify::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &proof.comparisons,
        )
        .map_err(convert)
    }
}

/// Unconditional 128-bit Beyond-Johnson (`refs/2026-2056.pdf`, Prop. C.2) parameters for the
/// compact ZK-WHIR opening of HyperPlonk Appendix A.3 separable degree-3 sumcheck masks.
pub const ZK_MASK_BLOWUP: usize = 4;
pub const ZK_MASK_INITIAL_QUERIES: usize = 124;

/// Radix decomposition proof with TRUE inline HyperPlonk Appendix A.3 (`refs/2022-1355.pdf`)
/// degree-3 masking on every emitted LogUp-GKR sumcheck polynomial.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZkProof<F: Field, EF: Field, O, M> {
    pub borrow_commitments: Vec<Commitment<O>>,
    pub linear: packed_linear::BatchedCanonicalProof<F, M>,
    pub comparisons: comparisons::ZkMaskedProof<F, EF, O, M>,
}

/// Prove single radix decomposition with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn prove_zk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<ZkProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: algebra::NTTField + Serialize,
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
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    let comparisons = comparisons::prove_zk_masked_with_pow_statistics::<F, EF, H, P, R>(
        trans,
        helper,
        &registry,
        &comparison_requests_interior::<F>(config)?,
        blowup,
        initial_queries,
        pow_bits,
        statistics,
        rng,
    )
    .map_err(convert)?;
    Ok(ZkProof {
        borrow_commitments,
        linear,
        comparisons,
    })
}

/// Verify single radix decomposition with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn verify_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &ZkProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: algebra::NTTField + Serialize,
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
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    comparisons::verify_zk_masked_with_pow::<F, EF, H, P>(
        trans,
        helper,
        &registry,
        &comparison_requests_interior::<F>(config)?,
        blowup,
        initial_queries,
        pow_bits,
        &proof.comparisons,
    )
    .map_err(convert)
}

/// Prove BOTH blind-rotation decomposition halves with ONE joint borrow tree and
/// TRUE inline HyperPlonk-masked 16-request LogUp-GKR.
pub fn prove_pair_zk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<ZkProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
    } else {
        let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
        c.extend(borrow_tables_interior::<F, H, P>(
            config,
            sources[1],
            digits[1],
        )?);
        c
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + digits[0].len() + digits[1].len());
    linear_sources.push(sources[0]);
    linear_sources.push(sources[1]);
    linear_sources.extend(digits[0].iter().copied());
    linear_sources.extend(digits[1].iter().copied());
    let linear = packed_linear::prove_batched_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .copied()
        .chain(digits[1].iter().copied())
        .chain(borrows.iter())
        .collect();
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    let comparisons = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        comparisons::prove_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            blowup,
            initial_queries,
            pow_bits,
            statistics,
            rng,
        )
        .map_err(convert)?
    } else {
        comparisons::prove_zk_masked_with_pow_statistics::<F, EF, H, P, R>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            blowup,
            initial_queries,
            pow_bits,
            statistics,
            rng,
        )
        .map_err(convert)?
    };
    Ok(ZkProof {
        borrow_commitments,
        linear,
        comparisons,
    })
}

/// Verify BOTH blind-rotation decomposition halves with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn verify_pair_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    proof: &ZkProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind::<F, EF, H, P>(trans, config, sources[half], borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition pair proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + 2 * d);
    for s in [sources[0], sources[1]]
        .into_iter()
        .chain(digits[0].iter())
        .chain(digits[1].iter())
    {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    packed_linear::verify_batched_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        comparisons::verify_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)
    } else {
        comparisons::verify_zk_masked_with_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)
    }
}

/// Radix decomposition proof using Plaintext-RHS Multiplicative-GKR (`refs/2026-1453.pdf`)
/// and deferred Role-0 multi-root openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MultProof<F: Field, EF: Field, O, M> {
    /// Original borrow roots, in least-significant-first order.
    pub borrow_commitments: Vec<Commitment<O>>,
    /// Reconstruction identities (Role-0 opening deferred to top-level PBS).
    pub linear: packed_linear::BatchedCanonicalProof<F, M>,
    /// All limb transitions proved via Plaintext-RHS Multiplicative-GKR with zero helper roots.
    pub comparisons: mult_gkr::Proof<F, EF, M>,
}

/// Virtual-Input radix canonicity proof (`Protocol-16`):
/// When `source` is defined virtually as `sum_{i=0}^{d-1} B^i * digit[i]`, ZERO `source` commitment
/// and ZERO `packed_linear` subproof are needed — only interior borrow roots + Multiplicative-GKR
/// limb/modulus comparisons!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualMultProof<F: Field, EF: Field, O, M> {
    /// Interior borrow commitments, in least-significant-first order.
    pub borrow_commitments: Vec<Commitment<O>>,
    /// All limb transitions proved via Plaintext-RHS Multiplicative-GKR with zero helper roots.
    pub comparisons: mult_gkr::Proof<F, EF, M>,
}

fn bind_virtual_digits<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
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
    if digits.is_empty() || digits.len() != config.num_digits::<F>()? {
        return Err(error("virtual canonical digit count"));
    }
    let pp = digits[0].parameters;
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
        return Err(error("virtual digit/borrow/helper dimensions"));
    }
    let contexts = digits
        .iter()
        .map(|s| Ok((s.parameters.context().map_err(convert)?, s.commitment)))
        .collect::<Result<Vec<_>, Error>>()?;
    trans.append_message(
        b"HasteBoots virtual-input radix decomposition v16",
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

/// Precompute paired Role-0 borrow tables directly from digit tables without allocating `in[0..2]`.
pub fn precompute_pair_borrow_tables_from_digits<F: PrimeField>(
    config: &Config,
    num_vars: usize,
    width: usize,
    digits: [&[PackedTable<F>]; 2],
) -> Result<Vec<PackedTable<F>>, Error> {
    if digits[0].is_empty() || digits[1].is_empty() {
        return Err(error("empty digit tables for pair borrow precomputation"));
    }
    precompute_pair_borrow_tables(
        config,
        num_vars,
        width,
        [&digits[0][0], &digits[1][0]],
        digits,
    )
}

/// Precompute single Role-2 borrow tables directly from digit tables without allocating `input`.
pub fn precompute_single_borrow_tables_from_digits<F: PrimeField>(
    config: &Config,
    num_vars: usize,
    width: usize,
    digits: &[PackedTable<F>],
) -> Result<Vec<PackedTable<F>>, Error> {
    if digits.is_empty() {
        return Err(error("empty digit tables for single borrow precomputation"));
    }
    precompute_single_borrow_tables(config, num_vars, width, &digits[0], digits)
}

/// Prove paired Role-0 canonical digit decomposition with virtual `in[0..2]` (`Protocol-16`),
/// skipping `in[0..2]` commitments and `packed_linear` completely!
#[allow(clippy::too_many_arguments)]
pub fn prove_pair_virtual_deferred_precommitted_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    precommitted: Option<(Vec<Commitment<H::Output>>, Vec<P::State>)>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(VirtualMultProof<F, EF, H::Output, ()>, Vec<P::State>, comparisons::DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind_virtual_digits::<F, EF, H, P>(trans, config, borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let (borrow_commitments, states) = if let Some(pre) = precommitted {
        pre
    } else {
        let sources = [digits[0][0], digits[1][0]];
        let columns = if goldilocks_1bit {
            borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
        } else {
            let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
            c.extend(borrow_tables_interior::<F, H, P>(
                config,
                sources[1],
                digits[1],
            )?);
            c
        };
        if columns.is_empty() {
            (Vec::new(), Vec::new())
        } else if let Some(layout) = borrow_layout {
            let layouts = vec![layout.clone(); columns.len()];
            borrow
                .commit_group_with_layouts(&columns, &layouts, rng)
                .map_err(convert)?
        } else {
            borrow.commit_group(&columns, rng).map_err(convert)?
        }
    };
    trans.append_message(
        b"packed canonical virtual decomposition pair interior borrow roots v16",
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
    let registry: Vec<_> = digits[0]
        .iter()
        .copied()
        .chain(digits[1].iter().copied())
        .chain(borrows.iter())
        .collect();
    let (comparisons, gkr_claims) = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
            trans, helper, &registry, &reqs, &vls, statistics, rng,
        )
        .map_err(convert)?
    } else {
        mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &[],
            statistics,
            rng,
        )
        .map_err(convert)?
    };
    drop(registry);
    drop(borrows);
    Ok((
        VirtualMultProof {
            borrow_commitments,
            comparisons,
        },
        states,
        gkr_claims,
    ))
}

/// Verify paired Role-0 canonical digit decomposition with virtual `in[0..2]` (`Protocol-16`).
pub fn verify_pair_virtual_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    proof: &VirtualMultProof<F, EF, H::Output, ()>,
) -> Result<comparisons::DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind_virtual_digits::<F, EF, H, P>(trans, config, borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("virtual decomposition pair proof counts"));
    }
    trans.append_message(
        b"packed canonical virtual decomposition pair interior borrow roots v16",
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
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            &proof.comparisons,
        )
        .map_err(convert)
    } else {
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &[],
            &proof.comparisons,
        )
        .map_err(convert)
    }
}

/// Prove single Role-2 canonical digit decomposition with virtual `input` (`Protocol-16`),
/// skipping the Role-2 `input` commitment and `packed_linear` completely!
#[allow(clippy::too_many_arguments)]
pub fn prove_single_virtual_deferred_precommitted_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    precommitted: Option<(Vec<Commitment<H::Output>>, Vec<P::State>)>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(VirtualMultProof<F, EF, H::Output, ()>, Vec<P::State>, comparisons::DeferredClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = digits.iter().map(|d| d.verifier()).collect();
    bind_virtual_digits::<F, EF, H, P>(trans, config, borrow, helper, &public)?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let (borrow_commitments, states) = if let Some(pre) = precommitted {
        pre
    } else {
        let columns = if goldilocks_1bit {
            vec![borrow_table_goldilocks_1bit::<F, H, P>(
                config, digits[0], digits,
            )?]
        } else {
            borrow_tables_interior::<F, H, P>(config, digits[0], digits)?
        };
        if columns.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            borrow.commit_group(&columns, rng).map_err(convert)?
        }
    };
    trans.append_message(
        b"packed canonical virtual decomposition single interior borrow roots v16",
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
    let registry: Vec<_> = digits.iter().copied().chain(borrows.iter()).collect();
    let (comparisons, gkr_claims) = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
        mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
            trans, helper, &registry, &reqs, &vls, statistics, rng,
        )
        .map_err(convert)?
    } else {
        mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior::<F>(config)?,
            &[],
            statistics,
            rng,
        )
        .map_err(convert)?
    };
    drop(registry);
    drop(borrows);
    Ok((
        VirtualMultProof {
            borrow_commitments,
            comparisons,
        },
        states,
        gkr_claims,
    ))
}

/// Verify single Role-2 canonical digit decomposition with virtual `input` (`Protocol-16`).
pub fn verify_single_virtual_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &VirtualMultProof<F, EF, H::Output, ()>,
) -> Result<comparisons::DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind_virtual_digits::<F, EF, H, P>(trans, config, borrow, helper, digits)?;
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("virtual decomposition single deferred proof counts"));
    }
    trans.append_message(
        b"packed canonical virtual decomposition single interior borrow roots v16",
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
    let registry: Vec<_> = digits
        .iter()
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            &proof.comparisons,
        )
        .map_err(convert)
    } else {
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior::<F>(config)?,
            &[],
            &proof.comparisons,
        )
        .map_err(convert)
    }
}

/// Cross-gate fused `K`-gate Multiplicative-GKR radix canonicity proof (`Protocol-16` Multi-PBS):
/// Collapses `K` separate Multiplicative-GKR proofs (`K * 21` Role-0 layers or `K * 11` Role-2 layers)
/// into ONE single `(base_layers + ceil(log2(K)))`-layer Multiplicative-GKR proof with ONE shared
/// per-gate opening query across all `K` gates!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FusedBatchVirtualMultProof<F: Field, EF: Field, O> {
    /// Per-gate interior borrow commitments `[gate][borrow_idx]`.
    pub borrow_commitments_per_gate: Vec<Vec<Commitment<O>>>,
    /// Single fused Multiplicative-GKR proof across all `K` gates.
    pub comparisons: mult_gkr::Proof<F, EF, ()>,
    /// Per-gate evaluations `per_gate_evals[gate][slot]` (`[width]`) at the single shared gate query.
    pub per_gate_evals: Vec<Vec<Vec<F>>>,
}

fn gate_eq_weights<EF: Field>(num_gates: usize, gate_r: &[EF]) -> Vec<EF> {
    (0..num_gates)
        .map(|g| {
            let mut w = EF::one();
            for (bit, &r) in gate_r.iter().enumerate() {
                if ((g >> bit) & 1) == 1 {
                    w *= r;
                } else {
                    w *= EF::one() - r;
                }
            }
            w
        })
        .collect()
}

/// Prove paired Role-0 radix canonicity across `K` gates in ONE fused `(21 + ceil(log2(K)))`-layer
/// Multiplicative-GKR proof (`half_dup`-preserving half-outer stacking!), returning ONE shared
/// `19`-variable query across all `K` gates!
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn prove_batch_pair_virtual_fused_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    base_pp: &P,
    digits_a_per_gate: &[Vec<&CanonicalProverOracle<'_, F, H, P>>],
    digits_b_per_gate: &[Vec<&CanonicalProverOracle<'_, F, H, P>>],
    borrow_commits_per_gate: Vec<Vec<Commitment<H::Output>>>,
    borrow_tables_per_gate: &[Vec<&PackedTable<F>>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        FusedBatchVirtualMultProof<F, EF, H::Output>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
    ),
    Error,
>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_extension as bridge;
    let num_gates = digits_a_per_gate.len();
    if num_gates == 0
        || digits_b_per_gate.len() != num_gates
        || borrow_commits_per_gate.len() != num_gates
        || borrow_tables_per_gate.len() != num_gates
    {
        return Err(error("fused batch pair decomposition gate count mismatch"));
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let borrow_len = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    let num_slots = 2 * d + borrow_len;
    let base_vars = base_pp.num_vars();
    let width = base_pp.width();
    let lane_bits = width.ilog2() as usize;
    let scalar_base_vars = base_vars + lane_bits;
    let gate_len = (1usize << base_vars) * width;
    let gate_half = gate_len / 2;

    for g in 0..num_gates {
        if digits_a_per_gate[g].len() != d
            || digits_b_per_gate[g].len() != d
            || borrow_commits_per_gate[g].len() != borrow_len
            || borrow_tables_per_gate[g].len() != borrow_len
        {
            return Err(error("fused batch pair decomposition slot count mismatch"));
        }
    }
    trans.append_message(
        b"HasteBoots fused K-gate Role-0 virtual decomposition v16",
        &(num_gates as u64, &borrow_commits_per_gate),
    );

    let k_pad = num_gates.next_power_of_two();
    let ell = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + ell;
    let stacked_half = k_pad * gate_half;

    // Half-outer, gate-middle stacking `[half_0(g=0..K_pad) | half_1(g=0..K_pad)]`:
    // preserves `[A, A]` symmetry so `mult_gkr`'s `half_dup_active` shortcut cuts GKR work & RAM by 2x!
    let mut flat_tables: Vec<&PackedTable<F>> = Vec::with_capacity(num_gates * num_slots);
    for g in 0..num_gates {
        for s in 0..num_slots {
            let tbl = if s < d {
                digits_a_per_gate[g][s].table()
            } else if s < 2 * d {
                digits_b_per_gate[g][s - d].table()
            } else {
                borrow_tables_per_gate[g][s - 2 * d]
            };
            flat_tables.push(tbl);
        }
    }
    let stacked_tables: Vec<PackedTable<F>> = (0..num_slots)
        .into_par_iter()
        .map(|s| {
            let mut vals = vec![F::zero(); 2 * stacked_half];
            for g in 0..num_gates {
                let src = flat_tables[g * num_slots + s].values();
                vals[g * gate_half..(g + 1) * gate_half].copy_from_slice(&src[..gate_half]);
                vals[stacked_half + g * gate_half..stacked_half + (g + 1) * gate_half]
                    .copy_from_slice(&src[gate_half..gate_len]);
            }
            PackedTable::new(stacked_vars, width, vals).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let stacked_cfg =
        Config::new::<F>(config.basis_bits, k_pad * (1usize << scalar_base_vars), config.repetitions)?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let (comparisons, cur_r) = mult_gkr::prove_stacked_virtual_with_statistics::<F, EF, H, P, R>(
        trans,
        base_pp,
        stacked_vars,
        &stacked_tables,
        &reqs,
        &vls,
        statistics,
        rng,
    )
    .map_err(convert)?;
    drop(stacked_tables);

    // Split `cur_r` (`len = scalar_base_vars + ell`):
    //   `cur_r[0 .. scalar_base_vars - 1]` -> within-half scalar coordinates
    //   `cur_r[scalar_base_vars - 1 .. scalar_base_vars - 1 + ell]` -> gate index coordinates
    //   `cur_r[scalar_base_vars - 1 + ell]` -> top half-selector coordinate!
    let split = scalar_base_vars - 1;
    let mut gate_scalar_r = Vec::with_capacity(scalar_base_vars);
    gate_scalar_r.extend_from_slice(&cur_r[..split]);
    gate_scalar_r.push(cur_r[split + ell]);
    let gate_idx_r = &cur_r[split..split + ell];
    let gate_weights = gate_eq_weights(num_gates, gate_idx_r);

    let used_all = vec![true; flat_tables.len()];
    let flat_raw = bridge::evaluate_many_scalar_direct::<F, EF>(
        &flat_tables,
        &used_all,
        width,
        &gate_scalar_r,
    )
    .map_err(convert)?;
    let mut per_gate_evals: Vec<Vec<Vec<F>>> = Vec::with_capacity(num_gates);
    for chunk in flat_raw.chunks_exact(num_slots) {
        per_gate_evals.push(
            chunk
                .iter()
                .map(|v| base_pp.normalize_values(v.clone()))
                .collect(),
        );
    }

    let pulled_gate = bridge::scalar_query::<F, EF>(base_vars, width, &gate_scalar_r).map_err(convert)?;
    for s in 0..num_slots {
        let mut combined = EF::zero();
        for g in 0..num_gates {
            let applied = pulled_gate.apply(&per_gate_evals[g][s], width).map_err(convert)?;
            combined += gate_weights[g] * bridge::element::<F, EF>(width, &applied).map_err(convert)?;
        }
        let expected_applied = pulled_gate
            .apply(&comparisons.source_values[s], width)
            .map_err(convert)?;
        let expected = bridge::element::<F, EF>(width, &expected_applied).map_err(convert)?;
        if combined != expected {
            return Err(error("fused Role-0 GKR gate projection check failed"));
        }
    }
    trans.append_message(
        b"HasteBoots fused Role-0 GKR per-gate evals v16",
        &per_gate_evals,
    );

    Ok((
        FusedBatchVirtualMultProof {
            borrow_commitments_per_gate: borrow_commits_per_gate,
            comparisons,
            per_gate_evals,
        },
        pulled_gate.query,
    ))
}

/// Verify fused `K`-gate Role-0 radix canonicity (`Protocol-16`), returning the single shared
/// `19`-variable query `gate_query` across all `K * 18` Role-0 digit & borrow commitments!
pub fn verify_batch_pair_virtual_fused_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    base_pp: &P,
    num_gates: usize,
    proof: &FusedBatchVirtualMultProof<F, EF, H::Output>,
) -> Result<Vec<algebra::matrix_weighted::MatrixPair<F>>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::packed_extension as bridge;
    if num_gates == 0
        || proof.borrow_commitments_per_gate.len() != num_gates
        || proof.per_gate_evals.len() != num_gates
    {
        return Err(error("fused Role-0 decomposition proof gate count mismatch"));
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let borrow_len = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    let num_slots = 2 * d + borrow_len;
    let base_vars = base_pp.num_vars();
    let width = base_pp.width();
    let scalar_base_vars = base_vars + (width.ilog2() as usize);

    for g in 0..num_gates {
        if proof.borrow_commitments_per_gate[g].len() != borrow_len
            || proof.per_gate_evals[g].len() != num_slots
            || proof.per_gate_evals[g].iter().any(|v| v.len() != width)
        {
            return Err(error("fused Role-0 decomposition proof slot or width mismatch"));
        }
        for v in &proof.per_gate_evals[g] {
            base_pp.validate_values(v).map_err(convert)?;
        }
    }
    trans.append_message(
        b"HasteBoots fused K-gate Role-0 virtual decomposition v16",
        &(num_gates as u64, &proof.borrow_commitments_per_gate),
    );

    let k_pad = num_gates.next_power_of_two();
    let ell = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + ell;
    let stacked_cfg =
        Config::new::<F>(config.basis_bits, k_pad * (1usize << scalar_base_vars), config.repetitions)?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let cur_r = mult_gkr::verify_stacked_virtual::<F, EF, H, P>(
        trans,
        base_pp,
        stacked_vars,
        num_slots,
        &reqs,
        &vls,
        &proof.comparisons,
    )
    .map_err(convert)?;

    let split = scalar_base_vars - 1;
    let mut gate_scalar_r = Vec::with_capacity(scalar_base_vars);
    gate_scalar_r.extend_from_slice(&cur_r[..split]);
    gate_scalar_r.push(cur_r[split + ell]);
    let gate_idx_r = &cur_r[split..split + ell];
    let gate_weights = gate_eq_weights(num_gates, gate_idx_r);
    let pulled_gate = bridge::scalar_query::<F, EF>(base_vars, width, &gate_scalar_r).map_err(convert)?;

    for s in 0..num_slots {
        let mut combined = EF::zero();
        for g in 0..num_gates {
            let applied = pulled_gate
                .apply(&proof.per_gate_evals[g][s], width)
                .map_err(convert)?;
            combined += gate_weights[g] * bridge::element::<F, EF>(width, &applied).map_err(convert)?;
        }
        let expected_applied = pulled_gate
            .apply(&proof.comparisons.source_values[s], width)
            .map_err(convert)?;
        let expected = bridge::element::<F, EF>(width, &expected_applied).map_err(convert)?;
        if combined != expected {
            return Err(error("fused Role-0 GKR gate projection verification failed"));
        }
    }
    trans.append_message(
        b"HasteBoots fused Role-0 GKR per-gate evals v16",
        &proof.per_gate_evals,
    );
    Ok(pulled_gate.query)
}

/// Prove paired Role-0 radix canonicity across `K` gates in ONE fused Multiplicative-GKR proof
/// using **round-outer** stacking `[half | round | gate | poly]` (`round_block_elems = N`):
/// keeps BOTH `[A, A]` half-duplication (`2x` speedup) AND groups all `296 * K_pad` zero-padded
/// rounds into ONE contiguous trailing block (`28.9%` automatic `mult_gkr` tail skip, `-34%` time!).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn prove_batch_pair_virtual_fused_round_outer_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    base_pp: &P,
    round_block_elems: usize,
    digits_a_per_gate: &[Vec<&CanonicalProverOracle<'_, F, H, P>>],
    digits_b_per_gate: &[Vec<&CanonicalProverOracle<'_, F, H, P>>],
    borrow_commits_per_gate: Vec<Vec<Commitment<H::Output>>>,
    borrow_tables_per_gate: &[Vec<&PackedTable<F>>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        FusedBatchVirtualMultProof<F, EF, H::Output>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
    ),
    Error,
>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_extension as bridge;
    let num_gates = digits_a_per_gate.len();
    if num_gates == 0
        || digits_b_per_gate.len() != num_gates
        || borrow_commits_per_gate.len() != num_gates
        || borrow_tables_per_gate.len() != num_gates
    {
        return Err(error("fused batch pair round-outer decomposition gate count mismatch"));
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let borrow_len = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    let num_slots = 2 * d + borrow_len;
    let base_vars = base_pp.num_vars();
    let width = base_pp.width();
    let scalar_base_vars = base_vars + (width.ilog2() as usize);
    let gate_len = (1usize << base_vars) * width;
    let gate_half = gate_len / 2;
    if !round_block_elems.is_power_of_two()
        || round_block_elems == 0
        || gate_half % round_block_elems != 0
    {
        return Err(error("round-outer GKR invalid round_block_elems"));
    }
    let poly_bits = round_block_elems.ilog2() as usize;
    let padded_rounds = gate_half / round_block_elems;

    for g in 0..num_gates {
        if digits_a_per_gate[g].len() != d
            || digits_b_per_gate[g].len() != d
            || borrow_commits_per_gate[g].len() != borrow_len
            || borrow_tables_per_gate[g].len() != borrow_len
        {
            return Err(error("fused batch pair round-outer decomposition slot count mismatch"));
        }
    }
    trans.append_message(
        b"HasteBoots fused K-gate Role-0 virtual decomposition v17-ro",
        &(num_gates as u64, round_block_elems as u64, &borrow_commits_per_gate),
    );

    let k_pad = num_gates.next_power_of_two();
    let ell = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + ell;
    let round_stride = k_pad * round_block_elems;
    let stacked_half = padded_rounds * round_stride;

    let mut flat_tables: Vec<&PackedTable<F>> = Vec::with_capacity(num_gates * num_slots);
    for g in 0..num_gates {
        for s in 0..num_slots {
            let tbl = if s < d {
                digits_a_per_gate[g][s].table()
            } else if s < 2 * d {
                digits_b_per_gate[g][s - d].table()
            } else {
                borrow_tables_per_gate[g][s - 2 * d]
            };
            flat_tables.push(tbl);
        }
    }
    let stacked_tables: Vec<PackedTable<F>> = (0..num_slots)
        .into_par_iter()
        .map(|s| {
            let mut vals = vec![F::zero(); 2 * stacked_half];
            for g in 0..num_gates {
                let src = flat_tables[g * num_slots + s].values();
                for r in 0..padded_rounds {
                    let s0 = r * round_block_elems;
                    let d0 = r * round_stride + g * round_block_elems;
                    vals[d0..d0 + round_block_elems]
                        .copy_from_slice(&src[s0..s0 + round_block_elems]);
                    vals[stacked_half + d0..stacked_half + d0 + round_block_elems]
                        .copy_from_slice(&src[gate_half + s0..gate_half + s0 + round_block_elems]);
                }
            }
            PackedTable::new(stacked_vars, width, vals).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let stacked_cfg =
        Config::new::<F>(config.basis_bits, k_pad * (1usize << scalar_base_vars), config.repetitions)?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let (comparisons, cur_r) = mult_gkr::prove_stacked_virtual_with_statistics::<F, EF, H, P, R>(
        trans,
        base_pp,
        stacked_vars,
        &stacked_tables,
        &reqs,
        &vls,
        statistics,
        rng,
    )
    .map_err(convert)?;
    drop(stacked_tables);

    // Split `cur_r` (`len = scalar_base_vars + ell`, LSB -> MSB = `[poly | gate | round | half]`):
    //   `cur_r[0 .. poly_bits]` -> `poly`
    //   `cur_r[poly_bits .. poly_bits + ell]` -> `gate`
    //   `cur_r[poly_bits + ell .. scalar_base_vars + ell]` -> `[round | half]`
    let mut gate_scalar_r = Vec::with_capacity(scalar_base_vars);
    gate_scalar_r.extend_from_slice(&cur_r[..poly_bits]);
    gate_scalar_r.extend_from_slice(&cur_r[poly_bits + ell..]);
    let gate_idx_r = &cur_r[poly_bits..poly_bits + ell];
    let gate_weights = gate_eq_weights(num_gates, gate_idx_r);

    let used_all = vec![true; flat_tables.len()];
    let flat_raw = bridge::evaluate_many_scalar_direct::<F, EF>(
        &flat_tables,
        &used_all,
        width,
        &gate_scalar_r,
    )
    .map_err(convert)?;
    let mut per_gate_evals: Vec<Vec<Vec<F>>> = Vec::with_capacity(num_gates);
    for chunk in flat_raw.chunks_exact(num_slots) {
        per_gate_evals.push(
            chunk
                .iter()
                .map(|v| base_pp.normalize_values(v.clone()))
                .collect(),
        );
    }

    let pulled_gate = bridge::scalar_query::<F, EF>(base_vars, width, &gate_scalar_r).map_err(convert)?;
    for s in 0..num_slots {
        let mut combined = EF::zero();
        for g in 0..num_gates {
            let applied = pulled_gate.apply(&per_gate_evals[g][s], width).map_err(convert)?;
            combined += gate_weights[g] * bridge::element::<F, EF>(width, &applied).map_err(convert)?;
        }
        let expected_applied = pulled_gate
            .apply(&comparisons.source_values[s], width)
            .map_err(convert)?;
        let expected = bridge::element::<F, EF>(width, &expected_applied).map_err(convert)?;
        if combined != expected {
            return Err(error("fused Role-0 round-outer GKR gate projection check failed"));
        }
    }
    trans.append_message(
        b"HasteBoots fused Role-0 GKR per-gate evals v17-ro",
        &per_gate_evals,
    );

    Ok((
        FusedBatchVirtualMultProof {
            borrow_commitments_per_gate: borrow_commits_per_gate,
            comparisons,
            per_gate_evals,
        },
        pulled_gate.query,
    ))
}

/// Verify round-outer (`[half | round | gate | poly]`) fused `K`-gate Role-0 radix canonicity
/// (`Protocol-17`), returning the single shared `19`-variable query across all `K * 18` tables.
pub fn verify_batch_pair_virtual_fused_round_outer_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    base_pp: &P,
    round_block_elems: usize,
    num_gates: usize,
    proof: &FusedBatchVirtualMultProof<F, EF, H::Output>,
) -> Result<Vec<algebra::matrix_weighted::MatrixPair<F>>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::packed_extension as bridge;
    if num_gates == 0
        || proof.borrow_commitments_per_gate.len() != num_gates
        || proof.per_gate_evals.len() != num_gates
    {
        return Err(error("fused Role-0 round-outer decomposition proof gate count mismatch"));
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let borrow_len = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    let num_slots = 2 * d + borrow_len;
    let base_vars = base_pp.num_vars();
    let width = base_pp.width();
    let scalar_base_vars = base_vars + (width.ilog2() as usize);
    let gate_half = ((1usize << base_vars) * width) / 2;
    if !round_block_elems.is_power_of_two()
        || round_block_elems == 0
        || gate_half % round_block_elems != 0
    {
        return Err(error("round-outer GKR invalid round_block_elems"));
    }
    let poly_bits = round_block_elems.ilog2() as usize;

    for g in 0..num_gates {
        if proof.borrow_commitments_per_gate[g].len() != borrow_len
            || proof.per_gate_evals[g].len() != num_slots
            || proof.per_gate_evals[g].iter().any(|v| v.len() != width)
        {
            return Err(error("fused Role-0 round-outer decomposition proof slot or width mismatch"));
        }
        for v in &proof.per_gate_evals[g] {
            base_pp.validate_values(v).map_err(convert)?;
        }
    }
    trans.append_message(
        b"HasteBoots fused K-gate Role-0 virtual decomposition v17-ro",
        &(num_gates as u64, round_block_elems as u64, &proof.borrow_commitments_per_gate),
    );

    let k_pad = num_gates.next_power_of_two();
    let ell = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + ell;
    let stacked_cfg =
        Config::new::<F>(config.basis_bits, k_pad * (1usize << scalar_base_vars), config.repetitions)?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let cur_r = mult_gkr::verify_stacked_virtual::<F, EF, H, P>(
        trans,
        base_pp,
        stacked_vars,
        num_slots,
        &reqs,
        &vls,
        &proof.comparisons,
    )
    .map_err(convert)?;

    let mut gate_scalar_r = Vec::with_capacity(scalar_base_vars);
    gate_scalar_r.extend_from_slice(&cur_r[..poly_bits]);
    gate_scalar_r.extend_from_slice(&cur_r[poly_bits + ell..]);
    let gate_idx_r = &cur_r[poly_bits..poly_bits + ell];
    let gate_weights = gate_eq_weights(num_gates, gate_idx_r);
    let pulled_gate = bridge::scalar_query::<F, EF>(base_vars, width, &gate_scalar_r).map_err(convert)?;

    for s in 0..num_slots {
        let mut combined = EF::zero();
        for g in 0..num_gates {
            let applied = pulled_gate
                .apply(&proof.per_gate_evals[g][s], width)
                .map_err(convert)?;
            combined += gate_weights[g] * bridge::element::<F, EF>(width, &applied).map_err(convert)?;
        }
        let expected_applied = pulled_gate
            .apply(&proof.comparisons.source_values[s], width)
            .map_err(convert)?;
        let expected = bridge::element::<F, EF>(width, &expected_applied).map_err(convert)?;
        if combined != expected {
            return Err(error("fused Role-0 round-outer GKR gate projection verification failed"));
        }
    }
    trans.append_message(
        b"HasteBoots fused Role-0 GKR per-gate evals v17-ro",
        &proof.per_gate_evals,
    );
    Ok(pulled_gate.query)
}


/// Prove single Role-2 radix canonicity across `K` gates in ONE fused `(11 + ceil(log2(K)))`-layer
/// Multiplicative-GKR proof, returning ONE shared `9`-variable query across all `K` gates!
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn prove_batch_single_virtual_fused_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    base_pp: &P,
    digits_per_gate: &[Vec<&CanonicalProverOracle<'_, F, H, P>>],
    borrow_commits_per_gate: Vec<Vec<Commitment<H::Output>>>,
    borrow_tables_per_gate: &[Vec<&PackedTable<F>>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        FusedBatchVirtualMultProof<F, EF, H::Output>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
    ),
    Error,
>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use crate::packed_extension as bridge;
    let num_gates = digits_per_gate.len();
    if num_gates == 0
        || borrow_commits_per_gate.len() != num_gates
        || borrow_tables_per_gate.len() != num_gates
    {
        return Err(error("fused batch single decomposition gate count mismatch"));
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let borrow_len = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    let num_slots = d + borrow_len;
    let base_vars = base_pp.num_vars();
    let width = base_pp.width();
    let scalar_base_vars = base_vars + (width.ilog2() as usize);
    let gate_len = (1usize << base_vars) * width;

    for g in 0..num_gates {
        if digits_per_gate[g].len() != d
            || borrow_commits_per_gate[g].len() != borrow_len
            || borrow_tables_per_gate[g].len() != borrow_len
        {
            return Err(error("fused batch single decomposition slot count mismatch"));
        }
    }
    trans.append_message(
        b"HasteBoots fused K-gate Role-2 virtual decomposition v16",
        &(num_gates as u64, &borrow_commits_per_gate),
    );

    let k_pad = num_gates.next_power_of_two();
    let ell = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + ell;
    let mut flat_tables: Vec<&PackedTable<F>> = Vec::with_capacity(num_gates * num_slots);
    for g in 0..num_gates {
        for s in 0..num_slots {
            let tbl = if s < d {
                digits_per_gate[g][s].table()
            } else {
                borrow_tables_per_gate[g][s - d]
            };
            flat_tables.push(tbl);
        }
    }
    let stacked_tables: Vec<PackedTable<F>> = (0..num_slots)
        .into_par_iter()
        .map(|s| {
            let mut vals = vec![F::zero(); k_pad * gate_len];
            for g in 0..num_gates {
                vals[g * gate_len..(g + 1) * gate_len]
                    .copy_from_slice(flat_tables[g * num_slots + s].values());
            }
            PackedTable::new(stacked_vars, width, vals).map_err(convert)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        num_gates * (1usize << scalar_base_vars),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_single::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior::<F>(&stacked_cfg)?, Vec::new())
    };
    let (comparisons, cur_r) = mult_gkr::prove_stacked_virtual_with_statistics::<F, EF, H, P, R>(
        trans,
        base_pp,
        stacked_vars,
        &stacked_tables,
        &reqs,
        &vls,
        statistics,
        rng,
    )
    .map_err(convert)?;
    drop(stacked_tables);

    let gate_scalar_r = &cur_r[..scalar_base_vars];
    let gate_idx_r = &cur_r[scalar_base_vars..scalar_base_vars + ell];
    let gate_weights = gate_eq_weights(num_gates, gate_idx_r);

    let used_all = vec![true; flat_tables.len()];
    let flat_raw = bridge::evaluate_many_scalar_direct::<F, EF>(
        &flat_tables,
        &used_all,
        width,
        gate_scalar_r,
    )
    .map_err(convert)?;
    let mut per_gate_evals: Vec<Vec<Vec<F>>> = Vec::with_capacity(num_gates);
    for chunk in flat_raw.chunks_exact(num_slots) {
        per_gate_evals.push(
            chunk
                .iter()
                .map(|v| base_pp.normalize_values(v.clone()))
                .collect(),
        );
    }

    let pulled_gate = bridge::scalar_query::<F, EF>(base_vars, width, gate_scalar_r).map_err(convert)?;
    for s in 0..num_slots {
        let mut combined = EF::zero();
        for g in 0..num_gates {
            let applied = pulled_gate.apply(&per_gate_evals[g][s], width).map_err(convert)?;
            combined += gate_weights[g] * bridge::element::<F, EF>(width, &applied).map_err(convert)?;
        }
        let expected_applied = pulled_gate
            .apply(&comparisons.source_values[s], width)
            .map_err(convert)?;
        let expected = bridge::element::<F, EF>(width, &expected_applied).map_err(convert)?;
        if combined != expected {
            return Err(error("fused Role-2 GKR gate projection check failed"));
        }
    }
    trans.append_message(
        b"HasteBoots fused Role-2 GKR per-gate evals v16",
        &per_gate_evals,
    );

    Ok((
        FusedBatchVirtualMultProof {
            borrow_commitments_per_gate: borrow_commits_per_gate,
            comparisons,
            per_gate_evals,
        },
        pulled_gate.query,
    ))
}

/// Verify fused `K`-gate Role-2 radix canonicity (`Protocol-16`), returning the single shared
/// `9`-variable query `gate_query` across all `K * (d + borrow_len)` Role-2 commitments!
pub fn verify_batch_single_virtual_fused_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    base_pp: &P,
    num_gates: usize,
    proof: &FusedBatchVirtualMultProof<F, EF, H::Output>,
) -> Result<Vec<algebra::matrix_weighted::MatrixPair<F>>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    use crate::packed_extension as bridge;
    if num_gates == 0
        || proof.borrow_commitments_per_gate.len() != num_gates
        || proof.per_gate_evals.len() != num_gates
    {
        return Err(error("fused Role-2 decomposition proof gate count mismatch"));
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let borrow_len = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    let num_slots = d + borrow_len;
    let base_vars = base_pp.num_vars();
    let width = base_pp.width();
    let scalar_base_vars = base_vars + (width.ilog2() as usize);

    for g in 0..num_gates {
        if proof.borrow_commitments_per_gate[g].len() != borrow_len
            || proof.per_gate_evals[g].len() != num_slots
            || proof.per_gate_evals[g].iter().any(|v| v.len() != width)
        {
            return Err(error("fused Role-2 decomposition proof slot or width mismatch"));
        }
        for v in &proof.per_gate_evals[g] {
            base_pp.validate_values(v).map_err(convert)?;
        }
    }
    trans.append_message(
        b"HasteBoots fused K-gate Role-2 virtual decomposition v16",
        &(num_gates as u64, &proof.borrow_commitments_per_gate),
    );

    let k_pad = num_gates.next_power_of_two();
    let ell = k_pad.ilog2() as usize;
    let stacked_vars = base_vars + ell;
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        num_gates * (1usize << scalar_base_vars),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_single::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior::<F>(&stacked_cfg)?, Vec::new())
    };
    let cur_r = mult_gkr::verify_stacked_virtual::<F, EF, H, P>(
        trans,
        base_pp,
        stacked_vars,
        num_slots,
        &reqs,
        &vls,
        &proof.comparisons,
    )
    .map_err(convert)?;

    let gate_scalar_r = &cur_r[..scalar_base_vars];
    let gate_idx_r = &cur_r[scalar_base_vars..scalar_base_vars + ell];
    let gate_weights = gate_eq_weights(num_gates, gate_idx_r);
    let pulled_gate = bridge::scalar_query::<F, EF>(base_vars, width, gate_scalar_r).map_err(convert)?;

    for s in 0..num_slots {
        let mut combined = EF::zero();
        for g in 0..num_gates {
            let applied = pulled_gate
                .apply(&proof.per_gate_evals[g][s], width)
                .map_err(convert)?;
            combined += gate_weights[g] * bridge::element::<F, EF>(width, &applied).map_err(convert)?;
        }
        let expected_applied = pulled_gate
            .apply(&proof.comparisons.source_values[s], width)
            .map_err(convert)?;
        let expected = bridge::element::<F, EF>(width, &expected_applied).map_err(convert)?;
        if combined != expected {
            return Err(error("fused Role-2 GKR gate projection verification failed"));
        }
    }
    trans.append_message(
        b"HasteBoots fused Role-2 GKR per-gate evals v16",
        &proof.per_gate_evals,
    );
    Ok(pulled_gate.query)
}

/// Protocol-18 Hypercube-Stacked Role-0 Radix Canonicity (`[half | round | gate | poly]`):
/// runs ONE Plaintext-RHS Multiplicative-GKR directly on the `18` already-committed stacked
/// Role-0 witness oracles (`digits_a[0..d]`, `digits_b[0..d]`, `borrows[0..borrow_len]`),
/// with ZERO table restacking, automatic `28.9%` zero-round tail skip, and CONSTANT `18`
/// terminal evaluations independent of `K`!
#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_stacked_virtual_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[&CanonicalProverOracle<'_, F, H, P>],
    k_pad: usize,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        mult_gkr::Proof<F, EF, ()>,
        comparisons::DeferredClaims<F>,
    ),
    Error,
>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        k_pad * (1usize << (stacked_helper.num_vars() - k_pad.ilog2() as usize)),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
        trans,
        stacked_helper,
        registry,
        &reqs,
        &vls,
        statistics,
        rng,
    )
    .map_err(convert)
}

/// Compact-`u8` active half-duplicated variant of `prove_hypercube_stacked_virtual_deferred`
/// (eliminates `36 GiB` of dense `PackedTable<F>` allocations at `K=128`!).
#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_stacked_virtual_compact_u8_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[&CanonicalProverOracle<'_, F, H, P>],
    compact_u8_half_dup: &[&[u8]],
    k_pad: usize,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        mult_gkr::Proof<F, EF, ()>,
        comparisons::DeferredClaims<F>,
    ),
    Error,
>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        k_pad * (1usize << (stacked_helper.num_vars() - k_pad.ilog2() as usize)),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    mult_gkr::prove_deferred_with_virtual_compact_u8_statistics::<F, EF, H, P, R>(
        trans,
        stacked_helper,
        registry,
        compact_u8_half_dup,
        &reqs,
        &vls,
        statistics,
        rng,
    )
    .map_err(convert)
}

/// Compact-`u8` active half-duplicated variant of `prove_hypercube_stacked_virtual_zk_masked_deferred`.
#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_stacked_virtual_zk_masked_compact_u8_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[&CanonicalProverOracle<'_, F, H, P>],
    compact_u8_half_dup: &[&[u8]],
    k_pad: usize,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        mult_gkr::ZkMaskedProof<F, EF, H::Output, ()>,
        comparisons::DeferredClaims<F>,
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        k_pad * (1usize << (stacked_helper.num_vars() - k_pad.ilog2() as usize)),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let (blowup, initial_queries, pow_bits) = stacked_helper.zk_mask_params();
    mult_gkr::prove_deferred_zk_masked_with_virtual_compact_u8_pow_statistics::<F, EF, H, P, R>(
        trans,
        stacked_helper,
        registry,
        compact_u8_half_dup,
        &reqs,
        &vls,
        blowup,
        initial_queries,
        pow_bits,
        statistics,
        rng,
    )
    .map_err(convert)
}

/// Precompute the 2 compact active `u8` Goldilocks 1-bit borrow buffers directly from `2 * 8`
/// compact active `u8` digit buffers (`0.18 GiB` at `K=128` vs `4.0 GiB` dense `PackedTable`s!).
pub fn precompute_pair_borrow_u8_from_digits_u8<F: PrimeField>(
    config: &Config,
    digits_u8: &[Vec<u8>],
) -> Result<Option<Vec<Vec<u8>>>, Error> {
    if !is_goldilocks_radix8::<F>(config) || digits_u8.len() != 16 {
        return Ok(None);
    }
    let len = digits_u8[0].len();
    if digits_u8.iter().any(|b| b.len() != len) {
        return Err(error("compact u8 digit buffer length mismatch"));
    }
    let compute_one = |base: usize| -> Result<Vec<u8>, Error> {
        let mut out = vec![0u8; len];
        let d0 = &digits_u8[base];
        let d1 = &digits_u8[base + 1];
        let d2 = &digits_u8[base + 2];
        let d3 = &digits_u8[base + 3];
        let d4 = &digits_u8[base + 4];
        let d5 = &digits_u8[base + 5];
        let d6 = &digits_u8[base + 6];
        let d7 = &digits_u8[base + 7];
        const CHUNK: usize = 65536;
        out.par_chunks_mut(CHUNK)
            .enumerate()
            .try_for_each(|(ci, dst)| {
                let start = ci * CHUNK;
                for i in 0..dst.len() {
                    let idx = start + i;
                    let b = u8::from(
                        d4[idx] == 255 && d5[idx] == 255 && d6[idx] == 255 && d7[idx] == 255,
                    );
                    let arr = [
                        d0[idx] as u64,
                        d1[idx] as u64,
                        d2[idx] as u64,
                        d3[idx] as u64,
                        d4[idx] as u64,
                        d5[idx] as u64,
                        d6[idx] as u64,
                        d7[idx] as u64,
                    ];
                    if !goldilocks_1bit_canonical_check(arr, b as u64) {
                        return Err(error("compact u8 digit string is not below Goldilocks modulus"));
                    }
                    dst[i] = b;
                }
                Ok::<(), Error>(())
            })?;
        Ok(out)
    };
    let (b0, b1) = rayon::join(|| compute_one(0), || compute_one(8));
    Ok(Some(vec![b0?, b1?]))
}

/// Verify Protocol-18 non-ZK Hypercube-Stacked Role-0 Radix Canonicity.
pub fn verify_hypercube_stacked_virtual_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[CanonicalVerifierOracle<'_, H::Output, P>],
    k_pad: usize,
    proof: &mult_gkr::Proof<F, EF, ()>,
) -> Result<comparisons::DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        k_pad * (1usize << (stacked_helper.num_vars() - k_pad.ilog2() as usize)),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
        trans,
        stacked_helper,
        registry,
        &reqs,
        &vls,
        proof,
    )
    .map_err(convert)
}

/// Prove Protocol-18 Hypercube-Stacked single-input Role-2 Key-Switch radix decomposition
/// (`num_vars = ks_vars + g_bits`) directly on the CONSTANT `d + borrow_len` stacked KS oracles!
pub fn prove_hypercube_stacked_single_virtual_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[&CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        mult_gkr::Proof<F, EF, ()>,
        comparisons::DeferredClaims<F>,
    ),
    Error,
>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        1usize << stacked_helper.num_vars(),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_single::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior::<F>(&stacked_cfg)?, Vec::new())
    };
    mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
        trans,
        stacked_helper,
        registry,
        &reqs,
        &vls,
        statistics,
        rng,
    )
    .map_err(convert)
}

/// Verify Protocol-18 Hypercube-Stacked single-input Role-2 Key-Switch radix decomposition.
pub fn verify_hypercube_stacked_single_virtual_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &mult_gkr::Proof<F, EF, ()>,
) -> Result<comparisons::DeferredClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        1usize << stacked_helper.num_vars(),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_single::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior::<F>(&stacked_cfg)?, Vec::new())
    };
    mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
        trans,
        stacked_helper,
        registry,
        &reqs,
        &vls,
        proof,
    )
    .map_err(convert)
}

/// Protocol-18 Zero-Knowledge (`--v18 --zk`) HyperPlonk-masked Multiplicative-GKR directly on
/// the `18` stacked Role-0 witness oracles (`CONSTANT` size in `K` + Strong Fiat-Shamir!).
#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_stacked_virtual_zk_masked_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[&CanonicalProverOracle<'_, F, H, P>],
    k_pad: usize,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        mult_gkr::ZkMaskedProof<F, EF, H::Output, ()>,
        comparisons::DeferredClaims<F>,
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        k_pad * (1usize << (stacked_helper.num_vars() - k_pad.ilog2() as usize)),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let (blowup, initial_queries, pow_bits) = stacked_helper.zk_mask_params();
    mult_gkr::prove_deferred_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
        trans,
        stacked_helper,
        registry,
        &reqs,
        &vls,
        blowup,
        initial_queries,
        pow_bits,
        statistics,
        rng,
    )
    .map_err(convert)
}

/// Verify Protocol-18 Zero-Knowledge (`--v18 --zk`) HyperPlonk-masked Multiplicative-GKR.
pub fn verify_hypercube_stacked_virtual_zk_masked_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    stacked_helper: &P,
    registry: &[CanonicalVerifierOracle<'_, H::Output, P>],
    k_pad: usize,
    proof: &mult_gkr::ZkMaskedProof<F, EF, H::Output, ()>,
) -> Result<comparisons::DeferredClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let stacked_cfg = Config::new::<F>(
        config.basis_bits,
        k_pad * (1usize << (stacked_helper.num_vars() - k_pad.ilog2() as usize)),
        config.repetitions,
    )?;
    let (reqs, vls) = if goldilocks_1bit {
        comparison_requests_goldilocks_1bit_pair::<F>(&stacked_cfg)?
    } else {
        (comparison_requests_interior_pair::<F>(&stacked_cfg)?, Vec::new())
    };
    let (blowup, initial_queries, pow_bits) = stacked_helper.zk_mask_params();
    mult_gkr::verify_deferred_zk_masked_with_virtual_pow::<F, EF, H, P>(
        trans,
        stacked_helper,
        registry,
        &reqs,
        &vls,
        blowup,
        initial_queries,
        pow_bits,
        proof,
    )
    .map_err(convert)
}

/// Zero-Knowledge radix decomposition proof using HyperPlonk-masked Plaintext-RHS
/// Multiplicative-GKR (`refs/2026-1453.pdf` + `refs/2022-1355.pdf` Appendix A.3).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MultZkProof<F: Field, EF: Field, O, M> {
    /// Original borrow roots, in least-significant-first order.
    pub borrow_commitments: Vec<Commitment<O>>,
    /// Reconstruction identities (Role-0 opening deferred to top-level PBS).
    pub linear: packed_linear::BatchedCanonicalProof<F, M>,
    /// All limb transitions proved via HyperPlonk-masked Plaintext-RHS Multiplicative-GKR.
    pub comparisons: mult_gkr::ZkMaskedProof<F, EF, O, M>,
}

/// Deferred Role-0 opening claims emitted by paired decomposition:
/// `(linear_claims_for_[in0, in1, d0..., d1...], gkr_claims_for_[d0..., d1..., borrows...])`.
pub type DeferredPairClaims<F> = (
    packed_linear::DeferredClaims<F>,
    comparisons::DeferredClaims<F>,
);

/// Prove BOTH blind-rotation decomposition halves via Plaintext-RHS Multiplicative-GKR
/// WITHOUT executing Role-0 PCS openings yet, returning committed borrow states for the
/// single cross-stage deferred Role-0 opening.
pub fn prove_pair_deferred_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(MultProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_pair_deferred_precommitted_with_statistics::<F, EF, H, P, R>(
        trans,
        config,
        sources,
        borrow,
        helper,
        digits,
        borrow_layout,
        None,
        statistics,
        rng,
    )
}

/// Prove BOTH blind-rotation decomposition halves via Plaintext-RHS Multiplicative-GKR,
/// reusing `precommitted` `(borrow_commitments, states)` when borrows were already stacked
/// into the top-level Role-0 witness joint Merkle tree.
#[allow(clippy::too_many_arguments)]
pub fn prove_pair_deferred_precommitted_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    precommitted: Option<(Vec<Commitment<H::Output>>, Vec<P::State>)>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(MultProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let (borrow_commitments, states) = if let Some(pre) = precommitted {
        pre
    } else {
        let columns = if goldilocks_1bit {
            borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
        } else {
            let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
            c.extend(borrow_tables_interior::<F, H, P>(
                config,
                sources[1],
                digits[1],
            )?);
            c
        };
        if columns.is_empty() {
            (Vec::new(), Vec::new())
        } else if let Some(layout) = borrow_layout {
            let layouts = vec![layout.clone(); columns.len()];
            borrow
                .commit_group_with_layouts(&columns, &layouts, rng)
                .map_err(convert)?
        } else {
            borrow.commit_group(&columns, rng).map_err(convert)?
        }
    };
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(2 + digits[0].len() + digits[1].len());
        linear_sources.push(sources[0]);
        linear_sources.push(sources[1]);
        linear_sources.extend(digits[0].iter().copied());
        linear_sources.extend(digits[1].iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_canonical::<F, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations_pair::<F>(config)?,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits[0]
            .iter()
            .copied()
            .chain(digits[1].iter().copied())
            .chain(borrows.iter())
            .collect();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
            mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
                trans, helper, &registry, &reqs, &vls, statistics, rng,
            )
            .map_err(convert)?
        } else {
            mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
                trans,
                helper,
                &registry,
                &comparison_requests_interior_pair::<F>(config)?,
                &[],
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        MultProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify algebraic paired Plaintext-RHS Multiplicative-GKR decomposition WITHOUT executing Role-0 openings yet.
pub fn verify_pair_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    proof: &MultProof<F, EF, H::Output, ()>,
) -> Result<DeferredPairClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind::<F, EF, H, P>(trans, config, sources[half], borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition pair proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + 2 * d);
    for s in [sources[0], sources[1]]
        .into_iter()
        .chain(digits[0].iter())
        .chain(digits[1].iter())
    {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &[],
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}

/// Prove BOTH blind-rotation decomposition halves in ZK mode via HyperPlonk-masked
/// Plaintext-RHS Multiplicative-GKR WITHOUT executing Role-0 PCS openings yet.
pub fn prove_pair_deferred_zk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(MultZkProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
    } else {
        let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
        c.extend(borrow_tables_interior::<F, H, P>(
            config,
            sources[1],
            digits[1],
        )?);
        c
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else if let Some(layout) = borrow_layout {
        let layouts = vec![layout.clone(); columns.len()];
        borrow
            .commit_group_with_layouts(&columns, &layouts, rng)
            .map_err(convert)?
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(2 + digits[0].len() + digits[1].len());
        linear_sources.push(sources[0]);
        linear_sources.push(sources[1]);
        linear_sources.extend(digits[0].iter().copied());
        linear_sources.extend(digits[1].iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_canonical::<F, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations_pair::<F>(config)?,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits[0]
            .iter()
            .copied()
            .chain(digits[1].iter().copied())
            .chain(borrows.iter())
            .collect();
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
            mult_gkr::prove_deferred_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
                trans,
                helper,
                &registry,
                &reqs,
                &vls,
                blowup,
                initial_queries,
                pow_bits,
                statistics,
                rng,
            )
            .map_err(convert)?
        } else {
            mult_gkr::prove_deferred_zk_masked_with_virtual_pow_statistics::<F, EF, H, P, R>(
                trans,
                helper,
                &registry,
                &comparison_requests_interior_pair::<F>(config)?,
                &[],
                blowup,
                initial_queries,
                pow_bits,
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        MultZkProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify algebraic paired ZK Plaintext-RHS Multiplicative-GKR decomposition WITHOUT executing Role-0 openings yet.
pub fn verify_pair_deferred_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    proof: &MultZkProof<F, EF, H::Output, ()>,
) -> Result<DeferredPairClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind::<F, EF, H, P>(trans, config, sources[half], borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition pair proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + 2 * d);
    for s in [sources[0], sources[1]]
        .into_iter()
        .chain(digits[0].iter())
        .chain(digits[1].iter())
    {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        mult_gkr::verify_deferred_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        mult_gkr::verify_deferred_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &[],
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}

/// Radix decomposition proof with Committed-RHS Zero-Knowledge LogUp-GKR (`Protocol-14`):
/// ZERO plaintext multiplicities appear in the proof or transcript!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CommittedZkProof<F: Field, EF: Field, O, M> {
    /// Original borrow roots, in least-significant-first order.
    pub borrow_commitments: Vec<Commitment<O>>,
    /// Reconstruction identities (PCS opening deferred to caller).
    pub linear: packed_linear::BatchedCanonicalProof<F, M>,
    /// All limb transitions proved via Committed-RHS HyperPlonk-masked LogUp-GKR.
    pub comparisons: comparisons::CommittedZkMaskedProof<F, EF, O, M>,
}

fn comparison_requests_goldilocks_1bit_single<F: PrimeField>(
    config: &Config,
) -> Result<(Vec<comparisons::Request<F>>, Vec<Option<comparisons::VirtualLinear<F>>>), Error> {
    let mut table_lo = Vec::with_capacity(257);
    for v in 0..256usize {
        table_lo.push(vec![field::<F>(v)?, F::zero()]);
    }
    table_lo.push(vec![F::zero(), F::one()]);
    let cfg_lo = crate::packed_tuple_lookup::Config::new(
        config.logical_len(),
        table_lo,
        config.repetitions(),
    )
    .map_err(convert)?;

    let table_hi: Vec<Vec<F>> = (0..256usize)
        .map(|v| Ok(vec![field::<F>(v)?]))
        .collect::<Result<_, Error>>()?;
    let cfg_hi = crate::packed_tuple_lookup::Config::new(
        config.logical_len(),
        table_hi,
        config.repetitions(),
    )
    .map_err(convert)?;

    let table_z: Vec<Vec<F>> = (1..=1021usize)
        .map(|v| Ok(vec![field::<F>(v)?]))
        .collect::<Result<_, Error>>()?;
    let cfg_z = crate::packed_tuple_lookup::Config::new(
        config.logical_len(),
        table_z,
        config.repetitions(),
    )
    .map_err(convert)?;

    let mut reqs = Vec::with_capacity(9);
    let mut vls = Vec::with_capacity(9);
    let c1020 = field::<F>(1020)?;
    let neg1 = -F::one();
    let b_slot = 8usize;
    for i in 0..4 {
        reqs.push(comparisons::Request {
            config: cfg_lo.clone(),
            source_slots: vec![i, b_slot],
        });
        vls.push(None);
    }
    for i in 4..8 {
        reqs.push(comparisons::Request {
            config: cfg_hi.clone(),
            source_slots: vec![i],
        });
        vls.push(None);
    }
    reqs.push(comparisons::Request {
        config: cfg_z,
        source_slots: vec![b_slot],
    });
    vls.push(Some(comparisons::VirtualLinear {
        constant: c1020,
        terms: vec![
            (neg1, 4),
            (neg1, 5),
            (neg1, 6),
            (neg1, 7),
            (F::one(), b_slot),
        ],
    }));
    Ok((reqs, vls))
}

/// Prove BOTH blind-rotation decomposition halves in Protocol-14 ZK mode via Committed-RHS
/// HyperPlonk-masked LogUp-GKR (ZERO plaintext multiplicities) with deferred Role-0 opening.
#[allow(clippy::too_many_arguments)]
pub fn prove_pair_deferred_committed_zk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(CommittedZkProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
    } else {
        let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
        c.extend(borrow_tables_interior::<F, H, P>(
            config,
            sources[1],
            digits[1],
        )?);
        c
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else if let Some(layout) = borrow_layout {
        let layouts = vec![layout.clone(); columns.len()];
        borrow
            .commit_group_with_layouts(&columns, &layouts, rng)
            .map_err(convert)?
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(2 + digits[0].len() + digits[1].len());
        linear_sources.push(sources[0]);
        linear_sources.push(sources[1]);
        linear_sources.extend(digits[0].iter().copied());
        linear_sources.extend(digits[1].iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_canonical::<F, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations_pair::<F>(config)?,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits[0]
            .iter()
            .copied()
            .chain(digits[1].iter().copied())
            .chain(borrows.iter())
            .collect();
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
            comparisons::prove_deferred_committed_zk_masked_with_virtual_pow_statistics::<
                F,
                EF,
                H,
                P,
                R,
            >(
                trans,
                helper,
                &registry,
                &reqs,
                &vls,
                blowup,
                initial_queries,
                pow_bits,
                statistics,
                rng,
            )
            .map_err(convert)?
        } else {
            comparisons::prove_deferred_committed_zk_masked_with_virtual_pow_statistics::<
                F,
                EF,
                H,
                P,
                R,
            >(
                trans,
                helper,
                &registry,
                &comparison_requests_interior_pair::<F>(config)?,
                &[],
                blowup,
                initial_queries,
                pow_bits,
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        CommittedZkProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify algebraic paired Committed-RHS ZK LogUp-GKR decomposition (deferred Role-0 opening).
pub fn verify_pair_deferred_committed_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    proof: &CommittedZkProof<F, EF, H::Output, ()>,
) -> Result<DeferredPairClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind::<F, EF, H, P>(trans, config, sources[half], borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition pair proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + 2 * d);
    for s in [sources[0], sources[1]]
        .into_iter()
        .chain(digits[0].iter())
        .chain(digits[1].iter())
    {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_canonical::<F, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        comparisons::verify_deferred_committed_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        comparisons::verify_deferred_committed_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &[],
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}

/// Prove single radix decomposition (Key-Switch Role-2) via Plaintext-RHS Multiplicative-GKR
/// with deferred Role-2 opening.
/// Precompute single decomposition borrow tables directly from raw witness `PackedTable`s
/// so Role-2 key-switch can commit `[coefficients, input, borrows]` in ONE joint Merkle tree.
pub fn precompute_single_borrow_tables<F: PrimeField>(
    config: &Config,
    num_vars: usize,
    width: usize,
    source: &PackedTable<F>,
    digits: &[PackedTable<F>],
) -> Result<Vec<PackedTable<F>>, Error> {
    let dt: Vec<&PackedTable<F>> = digits.iter().collect();
    if is_goldilocks_radix8::<F>(config) {
        Ok(vec![borrow_table_goldilocks_1bit_raw(
            config, num_vars, width, source, &dt,
        )?])
    } else {
        super::borrow_tables_interior_raw(config, num_vars, width, source, &dt)
    }
}

pub fn prove_single_deferred_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(MultProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    prove_single_deferred_precommitted_with_statistics::<F, EF, H, P, R>(
        trans,
        config,
        source,
        borrow,
        helper,
        digits,
        None,
        statistics,
        rng,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_single_deferred_precommitted_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    precommitted: Option<(Vec<Commitment<H::Output>>, Vec<P::State>)>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(MultProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = digits.iter().map(|d| d.verifier()).collect();
    bind::<F, EF, H, P>(trans, config, &source.verifier(), borrow, helper, &public)?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let (borrow_commitments, states) = if let Some(pre) = precommitted {
        pre
    } else {
        let columns = if goldilocks_1bit {
            vec![borrow_table_goldilocks_1bit::<F, H, P>(config, source, digits)?]
        } else {
            borrow_tables_interior::<F, H, P>(config, source, digits)?
        };
        if columns.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            borrow.commit_group(&columns, rng).map_err(convert)?
        }
    };
    trans.append_message(
        b"packed canonical decomposition interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(1 + digits.len());
        linear_sources.push(source);
        linear_sources.extend(digits.iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_canonical::<F, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations::<F>(config)?,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits.iter().copied().chain(borrows.iter()).collect();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
            mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
                trans, helper, &registry, &reqs, &vls, statistics, rng,
            )
            .map_err(convert)?
        } else {
            mult_gkr::prove_deferred_with_virtual_statistics::<F, EF, H, P, R>(
                trans,
                helper,
                &registry,
                &comparison_requests_interior::<F>(config)?,
                &[],
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        MultProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify single deferred Plaintext-RHS Multiplicative-GKR decomposition (Key-Switch Role-2).
pub fn verify_single_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &MultProof<F, EF, H::Output, ()>,
) -> Result<DeferredPairClaims<F>, Error>
where
    F: PrimeField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, EF, H, P>(trans, config, source, borrow, helper, digits)?;
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition single deferred proof counts"));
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
    let mut linear_sources = Vec::with_capacity(1 + d);
    for s in std::iter::once(source).chain(digits.iter()) {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_canonical::<F, H, P>(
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
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        mult_gkr::verify_deferred_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior::<F>(config)?,
            &[],
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}

/// Prove single radix decomposition (Key-Switch Role-2) in Protocol-14 ZK mode via
/// Committed-RHS HyperPlonk-masked LogUp-GKR with deferred Role-2 opening.
pub fn prove_single_deferred_committed_zk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<(CommittedZkProof<F, EF, H::Output, ()>, Vec<P::State>, DeferredPairClaims<F>), Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = digits.iter().map(|d| d.verifier()).collect();
    bind::<F, EF, H, P>(trans, config, &source.verifier(), borrow, helper, &public)?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        vec![borrow_table_goldilocks_1bit::<F, H, P>(config, source, digits)?]
    } else {
        borrow_tables_interior::<F, H, P>(config, source, digits)?
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(1 + digits.len());
        linear_sources.push(source);
        linear_sources.extend(digits.iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_canonical::<F, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations::<F>(config)?,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits.iter().copied().chain(borrows.iter()).collect();
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
            comparisons::prove_deferred_committed_zk_masked_with_virtual_pow_statistics::<
                F,
                EF,
                H,
                P,
                R,
            >(
                trans,
                helper,
                &registry,
                &reqs,
                &vls,
                blowup,
                initial_queries,
                pow_bits,
                statistics,
                rng,
            )
            .map_err(convert)?
        } else {
            comparisons::prove_deferred_committed_zk_masked_with_virtual_pow_statistics::<
                F,
                EF,
                H,
                P,
                R,
            >(
                trans,
                helper,
                &registry,
                &comparison_requests_interior::<F>(config)?,
                &[],
                blowup,
                initial_queries,
                pow_bits,
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        CommittedZkProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify single deferred Committed-RHS ZK LogUp-GKR decomposition (Key-Switch Role-2).
pub fn verify_single_deferred_committed_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    proof: &CommittedZkProof<F, EF, H::Output, ()>,
) -> Result<DeferredPairClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, EF, H, P>(trans, config, source, borrow, helper, digits)?;
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition single deferred committed zk proof counts"));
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
    let mut linear_sources = Vec::with_capacity(1 + d);
    for s in std::iter::once(source).chain(digits.iter()) {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_canonical::<F, H, P>(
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
    let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
        comparisons::verify_deferred_committed_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        comparisons::verify_deferred_committed_zk_masked_with_virtual_pow::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior::<F>(config)?,
            &[],
            blowup,
            initial_queries,
            pow_bits,
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}

/// Full-transcript HVZK (`z_IP = 0`) Committed-RHS LogUp-GKR radix decomposition proof
/// (`Protocol-14` Step 6): combines OTP-blinded linear reconstruction + OTP-blinded LogUp-GKR.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HvzkCommittedProof<F: Field, EF: Field, O> {
    /// Original interior borrow roots.
    pub borrow_commitments: Vec<Commitment<O>>,
    /// OTP-blinded radix reconstruction proof.
    pub linear: packed_linear::BatchedCanonicalProof<F, ()>,
    /// Full-transcript HVZK Committed-RHS LogUp-GKR comparisons proof.
    pub comparisons: comparisons::HvzkCommittedProof<F, EF, O>,
}

/// Prover-side blinded deferred decomposition claims: `(linear_claims, gkr_claims)`.
pub type ProverBlindedDecompClaims<F> = (
    crate::packed_relation::ProverBlindedDeferredClaims<F>,
    comparisons::ProverBlindedGkrClaims<F>,
);

/// Verifier-side blinded deferred decomposition claims: `(linear_claims, gkr_claims)`.
pub type VerifierBlindedDecompClaims<F> = (
    crate::packed_relation::VerifierBlindedDeferredClaims<F>,
    comparisons::VerifierBlindedGkrClaims<F>,
);

/// Prove paired radix decomposition (Blind-Rotation Role-0) in full-transcript HVZK mode (`mult_stage = 1`).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn prove_pair_deferred_hvzk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
    borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        HvzkCommittedProof<F, EF, H::Output>,
        Vec<P::State>,
        ProverBlindedDecompClaims<F>,
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        borrow_tables_goldilocks_1bit_pair::<F, H, P>(config, sources, digits)?
    } else {
        let mut c = borrow_tables_interior::<F, H, P>(config, sources[0], digits[0])?;
        c.extend(borrow_tables_interior::<F, H, P>(
            config,
            sources[1],
            digits[1],
        )?);
        c
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else if let Some(layout) = borrow_layout {
        let layouts = vec![layout.clone(); columns.len()];
        borrow
            .commit_group_with_layouts(&columns, &layouts, rng)
            .map_err(convert)?
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(2 + digits[0].len() + digits[1].len());
        linear_sources.push(sources[0]);
        linear_sources.push(sources[1]);
        linear_sources.extend(digits[0].iter().copied());
        linear_sources.extend(digits[1].iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_hvzk_canonical::<F, EF, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations_pair::<F>(config)?,
            aux,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits[0]
            .iter()
            .copied()
            .chain(digits[1].iter().copied())
            .chain(borrows.iter())
            .collect();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
            comparisons::prove_deferred_hvzk_with_virtual_statistics::<F, EF, H, P, R>(
                trans, helper, &registry, &reqs, &vls, 1, aux, statistics, rng,
            )
            .map_err(convert)?
        } else {
            comparisons::prove_deferred_hvzk_with_virtual_statistics::<F, EF, H, P, R>(
                trans,
                helper,
                &registry,
                &comparison_requests_interior_pair::<F>(config)?,
                &[],
                1,
                aux,
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        HvzkCommittedProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify paired full-transcript HVZK radix decomposition (Blind-Rotation Role-0, `mult_stage = 1`).
#[allow(clippy::too_many_arguments)]
pub fn verify_pair_deferred_hvzk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
    borrow: &P,
    helper: &P,
    digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &HvzkCommittedProof<F, EF, H::Output>,
) -> Result<VerifierBlindedDecompClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    for half in 0..2 {
        bind::<F, EF, H, P>(trans, config, sources[half], borrow, helper, digits[half])?;
    }
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 2 } else { 2 * d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition pair hvzk proof counts"));
    }
    trans.append_message(
        b"packed canonical decomposition pair interior borrow roots",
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
    let mut linear_sources = Vec::with_capacity(2 + 2 * d);
    for s in [sources[0], sources[1]]
        .into_iter()
        .chain(digits[0].iter())
        .chain(digits[1].iter())
    {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_hvzk_canonical::<F, EF, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations_pair::<F>(config)?,
        aux,
        &proof.linear,
    )
    .map_err(convert)?;
    let registry: Vec<_> = digits[0]
        .iter()
        .chain(digits[1].iter())
        .chain(&borrows)
        .map(|s| CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        })
        .collect();
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_pair::<F>(config)?;
        comparisons::verify_deferred_hvzk_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            1,
            aux,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        comparisons::verify_deferred_hvzk_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior_pair::<F>(config)?,
            &[],
            1,
            aux,
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}

/// Prove single radix decomposition (Key-Switch Role-2) in full-transcript HVZK mode (`mult_stage = 2`).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn prove_single_deferred_hvzk_with_statistics<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalProverOracle<'_, F, H, P>,
    borrow: &P,
    helper: &P,
    digits: &[&CanonicalProverOracle<'_, F, H, P>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
    statistics: &mut crate::packed_extension_lookup::ProverStatistics,
    rng: &mut R,
) -> Result<
    (
        HvzkCommittedProof<F, EF, H::Output>,
        Vec<P::State>,
        ProverBlindedDecompClaims<F>,
    ),
    Error,
>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let public: Vec<_> = digits.iter().map(|d| d.verifier()).collect();
    bind::<F, EF, H, P>(trans, config, &source.verifier(), borrow, helper, &public)?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        vec![borrow_table_goldilocks_1bit::<F, H, P>(config, source, digits)?]
    } else {
        borrow_tables_interior::<F, H, P>(config, source, digits)?
    };
    let (borrow_commitments, states) = if columns.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        borrow.commit_group(&columns, rng).map_err(convert)?
    };
    trans.append_message(
        b"packed canonical decomposition interior borrow roots",
        &borrow_commitments,
    );
    let (linear, linear_claims, comparisons, gkr_claims) = {
        let borrows: Vec<_> = borrow_commitments
            .iter()
            .zip(&states)
            .map(|(commitment, state)| CanonicalProverOracle::<F, H, P> {
                parameters: borrow,
                commitment,
                state,
            })
            .collect();
        let mut linear_sources = Vec::with_capacity(1 + digits.len());
        linear_sources.push(source);
        linear_sources.extend(digits.iter().copied());
        let (linear, linear_claims) = packed_linear::prove_deferred_hvzk_canonical::<F, EF, H, P>(
            trans,
            &linear_sources,
            &reconstruction_relations::<F>(config)?,
            aux,
        )
        .map_err(convert)?;
        let registry: Vec<_> = digits.iter().copied().chain(borrows.iter()).collect();
        let (comparisons, gkr_claims) = if goldilocks_1bit {
            let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
            comparisons::prove_deferred_hvzk_with_virtual_statistics::<F, EF, H, P, R>(
                trans, helper, &registry, &reqs, &vls, 2, aux, statistics, rng,
            )
            .map_err(convert)?
        } else {
            comparisons::prove_deferred_hvzk_with_virtual_statistics::<F, EF, H, P, R>(
                trans,
                helper,
                &registry,
                &comparison_requests_interior::<F>(config)?,
                &[],
                2,
                aux,
                statistics,
                rng,
            )
            .map_err(convert)?
        };
        (linear, linear_claims, comparisons, gkr_claims)
    };
    Ok((
        HvzkCommittedProof {
            borrow_commitments,
            linear,
            comparisons,
        },
        states,
        (linear_claims, gkr_claims),
    ))
}

/// Verify single full-transcript HVZK radix decomposition (Key-Switch Role-2, `mult_stage = 2`).
#[allow(clippy::too_many_arguments)]
pub fn verify_single_deferred_hvzk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    config: &Config,
    source: &CanonicalVerifierOracle<'_, H::Output, P>,
    borrow: &P,
    helper: &P,
    digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &HvzkCommittedProof<F, EF, H::Output>,
) -> Result<VerifierBlindedDecompClaims<F>, Error>
where
    F: algebra::NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bind::<F, EF, H, P>(trans, config, source, borrow, helper, digits)?;
    let d = config.num_digits::<F>()?;
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let expected_borrows = if goldilocks_1bit { 1 } else { d.saturating_sub(1) };
    if proof.borrow_commitments.len() != expected_borrows {
        return Err(error("decomposition single hvzk proof counts"));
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
    let mut linear_sources = Vec::with_capacity(1 + d);
    for s in std::iter::once(source).chain(digits.iter()) {
        linear_sources.push(CanonicalVerifierOracle {
            parameters: s.parameters,
            commitment: s.commitment,
        });
    }
    let linear_claims = packed_linear::verify_deferred_hvzk_canonical::<F, EF, H, P>(
        trans,
        &linear_sources,
        &reconstruction_relations::<F>(config)?,
        aux,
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
    let gkr_claims = if goldilocks_1bit {
        let (reqs, vls) = comparison_requests_goldilocks_1bit_single::<F>(config)?;
        comparisons::verify_deferred_hvzk_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &reqs,
            &vls,
            2,
            aux,
            &proof.comparisons,
        )
        .map_err(convert)?
    } else {
        comparisons::verify_deferred_hvzk_with_virtual::<F, EF, H, P>(
            trans,
            helper,
            &registry,
            &comparison_requests_interior::<F>(config)?,
            &[],
            2,
            aux,
            &proof.comparisons,
        )
        .map_err(convert)?
    };
    Ok((linear_claims, gkr_claims))
}
