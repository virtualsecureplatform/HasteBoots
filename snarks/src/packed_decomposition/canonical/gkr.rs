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

fn is_goldilocks_radix8<F: PrimeField>(config: &Config) -> bool {
    F::MODULUS_VALUE.to_string() == "18446744069414584321"
        && config.radix().ok() == Some(256)
        && config.num_digits::<F>().ok() == Some(8)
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
    if digits.len() != 8 {
        return Err(error("goldilocks 1-bit canonicity requires 8 digits"));
    }
    for s in std::iter::once(source).chain(digits.iter().copied()) {
        s.table().validate().map_err(convert)?;
        if s.table().num_vars() != pp.num_vars() || s.table().width() != pp.width() {
            return Err(error("source table shape"));
        }
    }
    let total_len = source.table().values().len();
    let logical_len = config.logical_len();
    let digit_slices: Vec<&[F]> = digits.iter().map(|dig| dig.table().values()).collect();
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
    let num_chunks = scan_len.div_ceil(chunk_size);
    let chunks: Vec<Vec<F>> = (0..num_chunks)
        .into_par_iter()
        .map(|chunk_idx| {
            let start = chunk_idx * chunk_size;
            let end = (start + chunk_size).min(scan_len);
            let len = end - start;
            let mut local = vec![zero_f; len];
            for offset in 0..len {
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
                    local[offset] = one_f;
                }
            }
            Ok(local)
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut out = vec![zero_f; total_len];
    for (chunk_idx, chunk) in chunks.into_iter().enumerate() {
        let start = chunk_idx * chunk_size;
        out[start..start + chunk.len()].copy_from_slice(&chunk);
    }
    if is_half_dup && scan_len > 0 {
        out.copy_within(0..scan_len, half);
    }
    PackedTable::new(pp.num_vars(), pp.width(), out).map_err(convert)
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
        vec![
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[0], digits[0])?,
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[1], digits[1])?,
        ]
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
        vec![
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[0], digits[0])?,
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[1], digits[1])?,
        ]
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
    for half in 0..2 {
        let public: Vec<_> = digits[half].iter().map(|d| d.verifier()).collect();
        bind::<F, EF, H, P>(trans, config, &sources[half].verifier(), borrow, helper, &public)?;
    }
    let goldilocks_1bit = is_goldilocks_radix8::<F>(config);
    let columns = if goldilocks_1bit {
        vec![
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[0], digits[0])?,
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[1], digits[1])?,
        ]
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
        vec![
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[0], digits[0])?,
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[1], digits[1])?,
        ]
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
        vec![
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[0], digits[0])?,
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[1], digits[1])?,
        ]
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
        vec![
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[0], digits[0])?,
            borrow_table_goldilocks_1bit::<F, H, P>(config, sources[1], digits[1])?,
        ]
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
