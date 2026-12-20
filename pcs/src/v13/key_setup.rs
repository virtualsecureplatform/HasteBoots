//! Coefficient storage for the registered evaluation key. Validate both
//! matrices before touching the transform or launching any worker.

use super::product::{Plan, Word};

fn fits<T>(rows: &[[Vec<T>; 2]], count: usize) -> bool {
    if rows.len() != count {
        return false;
    }
    let mut i = 0;
    while i < count {
        if rows[i][0].len() != 1024 || rows[i][1].len() != 1024 {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn dimensions<T>(blind: &[[Vec<T>; 2]], switch: &[[Vec<T>; 2]]) -> bool {
    fits(blind, 11648) && fits(switch, 13)
}

/// Both transforms operate in place on the worker's own row. The
/// native table canonicalizes each input slice before applying its NTT.
#[inline]
pub(crate) fn prepare<T, P: Plan<T>>(plan: &P, row: &mut [Vec<T>; 2]) {
    plan.forward(&mut row[0]);
    plan.forward(&mut row[1]);
}

/// Word-level bit permutation used by the 1024-point transform.
pub(crate) trait Permutation {
    fn reverse10(index: usize) -> usize;
}

/// Check the points in odd-power order using a single running product.
fn agrees<T: Word, P: Permutation>(x: &[T]) -> bool {
    let zero = T::small(0);
    let psi = T::small(455906449640507599);
    let step = zero.plus_product(&psi, &psi);
    let mut expected = psi;
    let mut i = 0;
    while i < 1024 {
        if x[P::reverse10(i)].canonical() != expected.canonical() {
            return false;
        }
        expected = zero.plus_product(&expected, &step);
        i += 1;
    }
    true
}

pub(crate) fn probe<T: Word, P: super::pbs::Plan<T> + Permutation>(plan: &P) -> bool {
    let mut x = plan.zero_row();
    x[1] = T::small(1);
    plan.forward(&mut x);
    agrees::<T, P>(&x)
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Field, Goldilocks as F, NTTField, transformation::AbstractNTT};

    type Transform = <F as NTTField>::Table;

    #[test]
    fn probe_checks_every_point() {
        let table = F::get_ntt_table(10).unwrap();
        let mut x = vec![F::new(0); 1024];
        x[1] = F::new(1);
        table.transform_slice(&mut x);
        assert!(probe(&*table));
        assert!(agrees::<F, Transform>(&x));
        for j in 0..1024 {
            let original = x[j];
            x[j] = original + F::new(1);
            assert!(!agrees::<F, Transform>(&x));
            x[j] = original;
        }
    }

    #[test]
    fn key_rows_accept_lazy_residues() {
        let table = F::get_ntt_table(10).unwrap();
        let mut row = std::array::from_fn(|j| {
            (0..1024)
                .map(|i| {
                    let offset = (i * 2 + j) as u64;
                    F::new(if i % 2 == 0 {
                        F::MODULUS_VALUE + offset
                    } else {
                        u64::MAX - offset
                    })
                })
                .collect::<Vec<_>>()
        });
        let original = row.clone();
        let mut canonical = original.clone();
        for poly in &mut canonical {
            assert!(poly.iter().all(|x| !x.is_canonical()));
            for x in poly.iter_mut() {
                *x = F::new(x.value());
            }
            table.transform_slice(poly);
        }
        prepare(&*table, &mut row);
        assert_eq!(row, canonical);
        for poly in &mut row {
            table.inverse_transform_slice(poly);
        }
        assert_eq!(row, original);
    }
}
