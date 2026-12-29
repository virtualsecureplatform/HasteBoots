//! Construct the comparison tables in transcript order. The final digit
//! has no outgoing borrow column and excludes the overflowing input rows.
use super::*;
use crate::packed_tuple_lookup::Config as TupleConfig;

type Jobs<F> = (
    Vec<comparisons::Request<F>>,
    Vec<Option<comparisons::VirtualLinear<F>>>,
);

fn digit_row<F: PrimeField>(
    first: bool,
    last: bool,
    bound: usize,
    row: usize,
) -> Result<Vec<F>, Error> {
    if first {
        let digit = field::<F>(row)?;
        let out = field::<F>(usize::from(row > bound))?;
        return Ok(vec![digit, out]);
    }
    let value = row / 2;
    let carry = row % 2;
    let a = field::<F>(value)?;
    let b = field::<F>(carry)?;
    if last {
        Ok(vec![a, b])
    } else {
        let out = field::<F>(usize::from(value + carry > bound))?;
        Ok(vec![a, b, out])
    }
}

fn transitions<F: PrimeField>(
    first: bool,
    last: bool,
    radix: usize,
    bound: usize,
) -> Result<Vec<Vec<F>>, Error> {
    // The last allowed pair is (bound, 0). Its ordinal is 2*bound.
    let size = if first {
        radix
    } else if last {
        2 * bound + 1
    } else {
        2 * radix
    };
    let mut rows = Vec::with_capacity(size);
    let mut row = 0;
    while row < size {
        rows.push(digit_row(first, last, bound, row)?);
        row += 1;
    }
    Ok(rows)
}

fn slot_list(i: usize, d: usize) -> Vec<usize> {
    if i == 0 {
        vec![0, d]
    } else if i + 1 == d {
        vec![i, d + i - 1]
    } else {
        vec![i, d + i - 1, d + i]
    }
}

// The caller checks d > 1, a nonzero radix and 2*radix fitting in usize.
pub(super) fn interior<F: PrimeField>(
    d: usize,
    radix: usize,
    mut top: u128,
    len: usize,
    repetitions: usize,
) -> Result<Vec<comparisons::Request<F>>, Error> {
    let mut requests = Vec::with_capacity(d);
    let mut i = 0;
    while i < d {
        let bound = (top % radix as u128) as usize;
        let table = transitions(i == 0, i + 1 == d, radix, bound)?;
        let cfg = TupleConfig::new(len, table, repetitions).map_err(convert)?;
        requests.push(comparisons::Request {
            config: cfg,
            source_slots: slot_list(i, d),
        });
        top /= radix as u128;
        i += 1;
    }
    Ok(requests)
}

fn lower<F: PrimeField>() -> Result<Vec<Vec<F>>, Error> {
    let mut rows = Vec::with_capacity(257);
    let mut v = 0;
    while v < 256 {
        let x = field::<F>(v)?;
        rows.push(vec![x, F::zero()]);
        v += 1;
    }
    rows.push(vec![F::zero(), F::one()]);
    Ok(rows)
}

fn singletons<F: PrimeField>(start: usize, size: usize) -> Result<Vec<Vec<F>>, Error> {
    let mut rows = Vec::with_capacity(size);
    let mut i = 0;
    while i < size {
        let x = field::<F>(start + i)?;
        rows.push(vec![x]);
        i += 1;
    }
    Ok(rows)
}

// Four byte/flag queries, four byte queries and the affine guard per half.
fn route<F: PrimeField>(
    idx: usize,
    configs: &[TupleConfig<F>],
    constant: F,
    neg: F,
) -> (
    comparisons::Request<F>,
    Option<comparisons::VirtualLinear<F>>,
) {
    let half = idx / 9;
    let digit = idx % 9;
    let off = half * 8;
    let flag = 16 + half;
    if digit < 4 {
        (
            comparisons::Request {
                config: configs[0].clone(),
                source_slots: vec![off + digit, flag],
            },
            None,
        )
    } else if digit < 8 {
        (
            comparisons::Request {
                config: configs[1].clone(),
                source_slots: vec![off + digit],
            },
            None,
        )
    } else {
        (
            comparisons::Request {
                config: configs[2].clone(),
                source_slots: vec![flag],
            },
            Some(comparisons::VirtualLinear {
                constant,
                terms: vec![
                    (neg, off + 4),
                    (neg, off + 5),
                    (neg, off + 6),
                    (neg, off + 7),
                    (F::one(), flag),
                ],
            }),
        )
    }
}

pub(super) fn rotation_requests<F: PrimeField>(
    len: usize,
    repetitions: usize,
) -> Result<Jobs<F>, Error> {
    let lo = TupleConfig::new(len, lower()?, repetitions).map_err(convert)?;
    let hi = TupleConfig::new(len, singletons(0, 256)?, repetitions).map_err(convert)?;
    let guard = TupleConfig::new(len, singletons(1, 1021)?, repetitions).map_err(convert)?;
    let configs = [lo, hi, guard];
    let constant = field::<F>(1020)?;
    let neg = -F::one();
    let mut requests = Vec::with_capacity(18);
    let mut forms = Vec::with_capacity(18);
    let mut i = 0;
    while i < 18 {
        let (req, form) = route(i, &configs, constant, neg);
        requests.push(req);
        forms.push(form);
        i += 1;
    }
    Ok((requests, forms))
}

fn append_digits<'a, O, P>(
    sources: &mut Vec<CanonicalVerifierOracle<'a, O, P>>,
    digits: &[CanonicalVerifierOracle<'a, O, P>],
) {
    let mut i = 0;
    while i < digits.len() {
        let source = &digits[i];
        sources.push(CanonicalVerifierOracle {
            parameters: source.parameters,
            commitment: source.commitment,
        });
        i += 1;
    }
}

pub(super) fn ordered_sources<'a, O, P>(
    first: &[CanonicalVerifierOracle<'a, O, P>],
    second: &[CanonicalVerifierOracle<'a, O, P>],
    borrow: &'a P,
    roots: &'a [Commitment<O>],
) -> Vec<CanonicalVerifierOracle<'a, O, P>> {
    let mut sources = Vec::with_capacity(first.len() + second.len() + roots.len());
    append_digits(&mut sources, first);
    append_digits(&mut sources, second);
    let mut i = 0;
    while i < roots.len() {
        sources.push(CanonicalVerifierOracle {
            parameters: borrow,
            commitment: &roots[i],
        });
        i += 1;
    }
    sources
}

/// Keep the verifier's digit roots in coefficient order. The carry
/// commitment at the end of the coefficient list is not a digit.
pub(crate) fn digit_oracles<'a, O, P>(
    parameters: &'a P,
    roots: &'a [Commitment<O>],
    count: usize,
    paired: bool,
) -> (
    Vec<CanonicalVerifierOracle<'a, O, P>>,
    Vec<CanonicalVerifierOracle<'a, O, P>>,
) {
    let mut first = Vec::with_capacity(count);
    let mut second = Vec::new();
    let mut i = 0;
    while i < count {
        first.push(CanonicalVerifierOracle {
            parameters,
            commitment: &roots[i],
        });
        if paired {
            second.push(CanonicalVerifierOracle {
                parameters,
                commitment: &roots[count + i],
            });
        }
        i += 1;
    }
    (first, second)
}

pub(super) fn virtual_requests<F: PrimeField>(
    config: &Config,
    paired: bool,
    one_bit: bool,
) -> Result<Jobs<F>, Error> {
    if paired {
        if one_bit {
            rotation_requests(config.logical_len(), config.repetitions())
        } else {
            Ok((comparison_requests_interior_pair(config)?, Vec::new()))
        }
    } else if one_bit {
        comparison_requests_goldilocks_1bit_single(config)
    } else {
        Ok((comparison_requests_interior(config)?, Vec::new()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::Goldilocks as F;

    #[test]
    fn direct_sources_skip_carry_and_preserve_duplicate_slots() {
        let params = 9;
        for (count, paired, flags) in [(8, true, 2), (13, false, 12)] {
            let len = if paired { 2 * count } else { count };
            let coefficients: Vec<_> = (0..=len).map(|i| Commitment { root: i % 3 }).collect();
            let borrows: Vec<_> = (0..flags).map(|i| Commitment { root: i % 3 }).collect();
            let (a, b) = digit_oracles(&params, &coefficients, count, paired);
            assert_eq!(a.len(), count);
            assert_eq!(b.len(), len - count);
            let actual = ordered_sources(&a, &b, &params, &borrows);
            assert_eq!(actual.len(), len + flags);
            let expected = coefficients[..len].iter().chain(&borrows);
            for (oracle, original) in actual.iter().zip(expected) {
                assert!(std::ptr::eq(oracle.parameters, &params));
                assert!(std::ptr::eq(oracle.commitment, original));
            }
        }
    }

    #[test]
    fn exact_request_bytes() {
        fn bytes(x: &Jobs<F>) -> Vec<u8> {
            bincode::serde::encode_to_vec(x, bincode::config::standard()).unwrap()
        }
        for (bits, len) in [
            (8, 1 << 21),
            (8, 1 << 23),
            (8, 1 << 31),
            (5, 1 << 11),
            (5, 3 << 11),
            (5, 1 << 21),
        ] {
            for repetitions in [1, 2] {
                let config = Config::new::<F>(bits, len, repetitions).unwrap();
                let result = virtual_requests::<F>(&config, bits == 8, bits == 8).unwrap();
                let before = reference::<F>(&config, bits == 8);
                assert_eq!(bytes(&result), bytes(&before));
            }
        }
    }

    fn reference<F: PrimeField>(config: &Config, pair: bool) -> Jobs<F> {
        if pair {
            let lo = (0..256)
                .map(|v| vec![field::<F>(v).unwrap(), F::zero()])
                .chain([vec![F::zero(), F::one()]])
                .collect();
            let hi: Vec<Vec<F>> = (0..256).map(|v| vec![field::<F>(v).unwrap()]).collect();
            let guard: Vec<Vec<F>> = (1..=1021).map(|v| vec![field::<F>(v).unwrap()]).collect();
            let mut requests = Vec::new();
            let mut forms = Vec::new();
            for h in 0..2 {
                let off = 8 * h;
                let flag = 16 + h;
                for i in 0..9 {
                    let (table, slots) = match i {
                        0..4 => (&lo, vec![off + i, flag]),
                        4..8 => (&hi, vec![off + i]),
                        _ => (&guard, vec![flag]),
                    };
                    let cfg =
                        TupleConfig::new(config.logical_len(), table.clone(), config.repetitions())
                            .unwrap();
                    requests.push(comparisons::Request {
                        config: cfg,
                        source_slots: slots,
                    });
                    forms.push((i == 8).then(|| {
                        comparisons::VirtualLinear {
                            constant: field::<F>(1020).unwrap(),
                            terms: (4..8)
                                .map(|k| (-F::one(), off + k))
                                .chain([(F::one(), flag)])
                                .collect(),
                        }
                    }));
                }
            }
            return (requests, forms);
        }
        let d = config.num_digits::<F>().unwrap();
        let mut requests = Vec::new();
        for i in 0..d {
            let bound = config.modulus_digit::<F>(i).unwrap();
            let mut table = Vec::new();
            let slots = if i == 0 {
                for v in 0..32 {
                    table.push(vec![
                        field::<F>(v).unwrap(),
                        field::<F>(usize::from(v > bound)).unwrap(),
                    ]);
                }
                vec![0, d]
            } else if i + 1 == d {
                for v in 0..32 {
                    for b in 0..2 {
                        if v + b <= bound {
                            table.push(vec![field::<F>(v).unwrap(), field::<F>(b).unwrap()]);
                        }
                    }
                }
                vec![i, d + i - 1]
            } else {
                table = config.comparison_table::<F>(i).unwrap();
                vec![i, d + i - 1, d + i]
            };
            let cfg = TupleConfig::new(config.logical_len(), table, config.repetitions()).unwrap();
            requests.push(comparisons::Request {
                config: cfg,
                source_slots: slots,
            });
        }
        (requests, Vec::new())
    }
}
