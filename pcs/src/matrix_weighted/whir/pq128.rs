//! Scalar checks for the complete unit-column and helper schedules.

use super::{InnerParams, Parameters, whir};
use crate::classical_profile::pq128::{Rate, basis_entry, modulus};
use algebra::{Field, Goldilocks, GoldilocksExtension6};

fn products(xs: &[Goldilocks]) -> bool {
    if xs.len() != 216 {
        return false;
    }
    let mut i = 0;
    while i < 216 {
        if !xs[i].is_canonical() || xs[i].value() != basis_entry(i) {
            break;
        }
        i += 1;
    }
    i == 216
}

fn root(bits: usize) -> u64 {
    let mut g = 1_753_635_133_440_165_772u128;
    let mut i = bits;
    while i < 32 {
        g = g * g % 18_446_744_069_414_584_321;
        i += 1;
    }
    g as u64
}

fn scaled(r: Rate, extra: usize) -> usize {
    if extra == 0 {
        return r.queries;
    }
    let denominator = (r.beta + extra) * 10;
    (r.queries * r.beta * 11 + denominator - 1) / denominator
}

fn rounds(
    p: &whir::Parameters<Goldilocks, GoldilocksExtension6>,
    r: Rate,
    folds: &[usize],
    shifts: &[usize],
    rates: &[usize],
) -> bool {
    let n = folds.len();
    if p.folding_factors.len() != n || p.domain_shifts.len() != n || p.queries.len() != n {
        return false;
    }
    let mut i = 0;
    while i < n {
        if p.folding_factors[i] != folds[i]
            || p.domain_shifts[i] != shifts[i]
            || p.queries[i] != scaled(r, rates[i])
        {
            break;
        }
        i += 1;
    }
    i == n
}

fn schedule(p: &whir::Parameters<Goldilocks, GoldilocksExtension6>, r: Rate, vars: usize) -> bool {
    if p.num_vars != vars
        || p.blowup != r.blowup
        || p.final_vars != 6
        || p.pow_bits != 0
        || p.beep_samples != 0
        || !p.domain_root.is_canonical()
        || p.domain_root.value() != root(vars + r.beta)
    {
        return false;
    }
    match vars {
        18 => rounds(p, r, &[0, 4, 4, 4], &[0, 2, 2, 2], &[0, 0, 2, 4]),
        21 => rounds(p, r, &[1, 4, 4, 4, 2], &[1, 2, 2, 2, 1], &[0, 0, 2, 4, 6]),
        11 => rounds(p, r, &[0, 3, 2], &[0, 1, 1], &[0, 0, 2]),
        14 => rounds(p, r, &[2, 3, 3], &[1, 1, 1], &[0, 1, 3]),
        _ => false,
    }
}

pub(crate) fn matrix(
    p: &Parameters<Goldilocks, GoldilocksExtension6>,
    r: Rate,
    lifted: bool,
    opened: bool,
) -> bool {
    let vars = if lifted {
        if opened { 18 } else { 21 }
    } else if opened {
        8
    } else {
        11
    };
    if p.logical_vars != vars
        || p.width != 8
        || p.lane_vars != 3
        || !modulus(&p.base_modulus)
        || p.extension_degree != 6
        || !products(&p.basis_products)
        || p.zk_blinding
        || p.batchfold.is_some() != opened
    {
        return false;
    }
    match &p.inner {
        InnerParams::Lifted(lp) => {
            lifted
                && lp.total_vars == vars + 3
                && lp.lift_vars == 3
                && lp.num_rows == 8
                && lp.zk_tail_len == 0
                && schedule(&lp.inner, r, vars)
        }
        InnerParams::Plain(pp) => !lifted && schedule(pp, r, vars + 3),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::classical_profile::{Backend, ClassicalProfile, HashSuite, Role, Specification};

    #[test]
    fn validates_every_field_of_the_schedule() {
        let r = Rate {
            blowup: 2,
            beta: 1,
            queries: 576,
        };
        let spec = Specification {
            backend: Backend::Whir,
            roles: [18, 21, 8, 11].map(|num_vars| Role {
                num_vars,
                width: 8,
                queries: r.queries,
                left_vars: None,
                block_width: None,
            }),
            blowup: 2,
            fragment_vars: None,
        };
        let b = ClassicalProfile::new_atomic_columns::<Goldilocks, GoldilocksExtension6>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256)
            .whir_parameters::<Goldilocks, GoldilocksExtension6>()
            .unwrap()
            .with_batchfold()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        for (i, p) in b.roles().iter().enumerate() {
            let check = |pp: &Parameters<Goldilocks, GoldilocksExtension6>| {
                matrix(pp, r, i < 2, i % 2 == 0)
            };
            assert!(check(p));
            for k in 0..15 {
                let mut pp = p.clone();
                let inner = match &mut pp.inner {
                    InnerParams::Plain(ip) => ip,
                    InnerParams::Lifted(lp) => &mut lp.inner,
                };
                match k {
                    0 => inner.num_vars += 1,
                    1 => inner.blowup += 1,
                    2 => inner.folding_factors[1] += 1,
                    3 => inner.domain_shifts[1] += 1,
                    4 => inner.queries[1] -= 1,
                    5 => inner.domain_root = Goldilocks::new(1),
                    6 => inner.pow_bits = 1,
                    7 => inner.beep_samples = 1,
                    8 => inner.final_vars += 1,
                    9 => pp.lane_vars += 1,
                    10 => pp.base_modulus.clear(),
                    11 => pp.basis_products[0] = Goldilocks::new(0),
                    12 => pp.extension_degree += 1,
                    13 => {
                        pp.batchfold = if pp.batchfold.is_some() {
                            None
                        } else {
                            Some(())
                        }
                    }
                    _ => pp.zk_blinding = true,
                }
                assert!(!check(&pp), "role {i}, mutation {k}");
            }
        }
    }
}
