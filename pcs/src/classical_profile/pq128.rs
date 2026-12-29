//! Check every descriptor field and all four immutable roles before
//! preprocessing a public evaluation key. The ordinary parameter factories
//! remain the only constructors.

use super::{Backend, ClassicalProfile, ProfileParameters, Role};
use crate::matrix_weighted::whir::{Parameters, pq128::matrix};
use algebra::{Goldilocks, GoldilocksExtension6};

#[derive(Clone, Copy)]
pub(crate) struct Rate {
    pub(crate) blowup: usize,
    pub(crate) beta: usize,
    pub(crate) queries: usize,
}

fn rate(blowup: usize) -> Option<Rate> {
    let (beta, queries) = match blowup {
        2 => (1, 576),
        4 => (2, 254),
        8 => (3, 168),
        _ => return None,
    };
    Some(Rate {
        blowup,
        beta,
        queries,
    })
}

// Coordinate k of x^i * x^j in the basis 1,x,...,x^5 modulo x^6 - 7.
pub(crate) fn basis_entry(n: usize) -> u64 {
    let degree = n / 36 + (n / 6) % 6;
    if degree % 6 != n % 6 {
        0
    } else if degree < 6 {
        1
    } else {
        7
    }
}

fn products(xs: &[u128]) -> bool {
    if xs.len() != 216 {
        return false;
    }
    let mut i = 0;
    while i < 216 {
        if xs[i] != basis_entry(i) as u128 {
            break;
        }
        i += 1;
    }
    i == 216
}

fn role(r: &Role, vars: usize, queries: usize) -> bool {
    r.num_vars == vars
        && r.width == 8
        && r.queries == queries
        && r.left_vars.is_none()
        && r.block_width.is_none()
}

pub(crate) fn modulus(s: &str) -> bool {
    s.eq("18446744069414584321")
}

fn whir_backend(b: &Backend) -> bool {
    matches!(b, Backend::Whir)
}

fn descriptor(p: &ClassicalProfile, r: Rate) -> bool {
    let sp = &p.specification;
    let roles = &sp.roles;
    p.version == 5
        && whir_backend(&sp.backend)
        && sp.blowup == r.blowup
        && sp.fragment_vars.is_none()
        && role(&roles[0], 18, r.queries)
        && role(&roles[1], 21, r.queries)
        && role(&roles[2], 8, r.queries)
        && role(&roles[3], 11, r.queries)
        && modulus(&p.prime)
        && p.extension_degree == 6
        && products(&p.basis_products)
        && p.merkle_suite.eq("shake256-512-v1")
        && p.transcript_suite
            .eq("framed-shake256-atomic-columns-v5-batchfold-unit-columns-1")
        && p.pow_bits == 0
        && !p.zk_blinding
}

impl ProfileParameters<Parameters<Goldilocks, GoldilocksExtension6>> {
    /// Validate the SHAKE256 PQ128 unit-column BatchFold parameter inventory.
    /// This check is independent of the proof and the evaluation key.
    pub fn is_pq128_whir(&self) -> bool {
        let Some(r) = rate(self.profile.specification.blowup) else {
            return false;
        };
        descriptor(&self.profile, r)
            && matrix(&self.roles[0], r, true, true)
            && matrix(&self.roles[1], r, true, false)
            && matrix(&self.roles[2], r, false, true)
            && matrix(&self.roles[3], r, false, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::classical_profile::{HashSuite, Specification};

    fn bundle(blowup: usize) -> ProfileParameters<Parameters<Goldilocks, GoldilocksExtension6>> {
        let queries = rate(blowup).unwrap().queries;
        let specification = Specification {
            backend: Backend::Whir,
            roles: [18, 21, 8, 11].map(|num_vars| Role {
                num_vars,
                width: 8,
                queries,
                left_vars: None,
                block_width: None,
            }),
            blowup,
            fragment_vars: None,
        };
        ClassicalProfile::new_atomic_columns::<Goldilocks, GoldilocksExtension6>(specification)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256)
            .whir_parameters::<Goldilocks, GoldilocksExtension6>()
            .unwrap()
    }

    #[test]
    fn native_roles_are_accepted_in_either_factory_order() {
        for b in [2, 4, 8] {
            let base = bundle(b);
            assert!(!base.is_pq128_whir());
            let sparse = base.with_batchfold().unwrap();
            assert!(!sparse.is_pq128_whir());
            let full = sparse.with_unit_columns().unwrap();
            assert!(full.is_pq128_whir());
            let reverse = bundle(b)
                .with_unit_columns()
                .unwrap()
                .with_batchfold()
                .unwrap();
            assert!(reverse.is_pq128_whir());
        }
        for b in [0, 1, 3, 5, 6, 7, 9, 16, usize::MAX] {
            assert!(rate(b).is_none());
        }
    }

    #[test]
    fn binds_descriptor_and_role_order() {
        let mut b = bundle(4)
            .with_batchfold()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let original = b.profile.clone();
        for mutate in [
            |p: &mut ClassicalProfile| p.version = 4,
            |p: &mut ClassicalProfile| p.specification.blowup = 8,
            |p: &mut ClassicalProfile| p.specification.roles[3].queries += 1,
            |p: &mut ClassicalProfile| p.specification.roles[2].block_width = Some(0),
            |p: &mut ClassicalProfile| p.merkle_suite = "shake256-256-v1",
            |p: &mut ClassicalProfile| p.transcript_suite = "",
            |p: &mut ClassicalProfile| p.basis_products[215] += 1,
            |p: &mut ClassicalProfile| p.prime.clear(),
            |p: &mut ClassicalProfile| p.zk_blinding = true,
            |p: &mut ClassicalProfile| p.pow_bits = 1,
        ] {
            b.profile = original.clone();
            mutate(&mut b.profile);
            assert!(!b.is_pq128_whir());
        }
        b.profile = original;
        b.roles.swap(0, 1);
        assert!(!b.is_pq128_whir());
        b.roles.swap(0, 1);
        assert!(b.is_pq128_whir());
        assert!(!b.with_beep(5).unwrap().is_pq128_whir());
    }
}
