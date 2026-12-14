use std::sync::{Arc, Mutex, OnceLock};

use arc_swap::ArcSwap;
use num_traits::{Zero, pow};

use crate::{
    Field, NTTField,
    transformation::{AbstractNTT, prime64::ConcreteTable},
};

use super::Goldilocks;

impl From<usize> for Goldilocks {
    #[inline]
    fn from(value: usize) -> Self {
        let modulus = Goldilocks::MODULUS_VALUE as usize;
        if value < modulus {
            Self(value as u64)
        } else {
            Self((value - modulus) as u64)
        }
    }
}

type Table = <Goldilocks as NTTField>::Table;
#[allow(clippy::type_complexity)]
static NTT_TABLE: OnceLock<ArcSwap<Vec<(u32, Arc<Table>)>>> = OnceLock::new();

static NTT_ROOTS: OnceLock<Mutex<Vec<(u32, Goldilocks)>>> = OnceLock::new();

impl NTTField for Goldilocks {
    type Table = ConcreteTable<Self>;

    type Root = Self;

    type Degree = u64;

    #[inline]
    fn from_root(root: Self::Root) -> Self {
        root
    }

    #[inline]
    fn to_root(self) -> Self::Root {
        self
    }

    #[inline]
    fn mul_root(self, root: Self::Root) -> Self {
        self * root
    }

    #[inline]
    fn mul_root_assign(&mut self, root: Self::Root) {
        *self *= root
    }

    #[inline]
    fn is_primitive_root(root: Self, degree: Self::Degree) -> bool {
        debug_assert!(
            degree > 1 && degree.is_power_of_two(),
            "degree must be a power of two and bigger than 1"
        );

        if root == Self::zero() {
            return false;
        }

        pow(root, (degree >> 1) as usize) == Self::neg_one()
    }

    fn try_primitive_root(degree: Self::Degree) -> Result<Self, crate::AlgebraError> {
        let modulus_sub_one = Goldilocks::MODULUS_VALUE - 1;
        let quotient = modulus_sub_one / degree;
        if modulus_sub_one != quotient * degree {
            return Err(crate::AlgebraError::NoPrimitiveRoot {
                degree: degree.to_string(),
                modulus: Goldilocks::MODULUS_VALUE.to_string(),
            });
        }

        let mut rng = rand::rng();
        let distr = rand::distr::Uniform::new_inclusive(2, modulus_sub_one).unwrap();

        let mut w = Self::zero();

        if (0..100).any(|_| {
            w = pow(
                Self::new(rand::Rng::sample(&mut rng, distr)),
                quotient as usize,
            );
            Self::is_primitive_root(w, degree)
        }) {
            Ok(w)
        } else {
            Err(crate::AlgebraError::NoPrimitiveRoot {
                degree: degree.to_string(),
                modulus: Goldilocks::MODULUS_VALUE.to_string(),
            })
        }
    }

    fn try_minimal_primitive_root(degree: Self::Degree) -> Result<Self, crate::AlgebraError> {
        let mut root = Self::try_primitive_root(degree)?;

        let generator_sq = (root * root).to_root();
        let mut current_generator = root;

        for _ in 0..degree {
            if current_generator < root {
                root = current_generator;
            }
            current_generator.mul_root_assign(generator_sq);
        }

        Ok(root)
    }

    #[inline]
    fn generate_ntt_table(log_n: u32) -> Result<Self::Table, crate::AlgebraError> {
        Self::Table::new(log_n)
    }

    fn get_ntt_root(log_n: u32) -> Result<Self, crate::AlgebraError> {
        let mut roots = NTT_ROOTS
            .get_or_init(|| Mutex::new(Vec::new()))
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some((_, root)) = roots.iter().find(|(bits, _)| *bits == log_n) {
            return Ok(*root);
        }
        // Reuse a retained transform plan when available. Otherwise generate
        // the exact native root once and drop the temporary plan.
        let root = if let Some(table) = NTT_TABLE.get().and_then(|tables| {
            tables
                .load()
                .iter()
                .find(|(bits, _)| *bits == log_n)
                .map(|(_, table)| Arc::clone(table))
        }) {
            table.root()
        } else {
            Self::generate_ntt_table(log_n)?.root()
        };
        roots.push((log_n, root));
        Ok(root)
    }

    fn init_ntt_table(log_n: u32) -> Result<(), crate::AlgebraError> {
        let ntt_tables = NTT_TABLE.get_or_init(|| ArcSwap::from_pointee(Vec::with_capacity(2)));

        if !ntt_tables.load().iter().any(|(key, _)| *key == log_n) {
            ntt_tables.rcu(|inner| {
                let mut tables = inner.as_ref().clone();
                if !tables.iter().any(|(key, _)| *key == log_n) {
                    let temp_table = Self::generate_ntt_table(log_n).unwrap();
                    tables.push((log_n, Arc::new(temp_table)));
                }
                tables
            });
        }

        Ok(())
    }

    fn get_ntt_table(log_n: u32) -> Result<Arc<Self::Table>, crate::AlgebraError> {
        let ntt_tables = NTT_TABLE.get_or_init(|| ArcSwap::from_pointee(Vec::with_capacity(2)));

        if let Some(table) = ntt_tables
            .load()
            .iter()
            .find(|(key, _)| *key == log_n)
            .map(|(_, v)| Arc::clone(v))
        {
            Ok(table)
        } else {
            Self::init_ntt_table(log_n)?;

            let ntt_tables = NTT_TABLE.get().unwrap();

            let table = ntt_tables
                .load()
                .iter()
                .find(|(key, _)| *key == log_n)
                .map(|(_, v)| Arc::clone(v))
                .unwrap();

            Ok(table)
        }
    }

    fn dot_product(a: impl AsRef<[Self]>, b: impl AsRef<[Self]>) -> Self {
        let a = a.as_ref();
        let b = b.as_ref();
        debug_assert_eq!(a.len(), b.len());
        a.iter()
            .zip(b)
            .fold(Goldilocks::zero(), |acc: Self, (&x, &y)| x * y + acc)
    }
}

#[test]
fn forward_words_match_odd_root_evaluation() {
    use bytemuck::TransparentWrapper;

    // Independent u128 Horner evaluation checks the actual stored words.
    // Exercise both sides of the 1024-element recursion cutoff.
    let p = Goldilocks::MODULUS_VALUE;
    let modulus = u128::from(p);
    for log_n in [4, 5, 9, 10, 11, 12] {
        let table = Goldilocks::get_ntt_table(log_n).unwrap();
        let root = u128::from(table.root().value());
        let mut seed = 0xd1b5_4a32_d192_ed03u64;
        let mut data: Vec<u64> = (0..1usize << log_n)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            })
            .collect();
        data[..8].copy_from_slice(&[0, 1, p - 1, p, p + 1, u64::MAX, 1 << 32, (1 << 32) - 1]);
        let coefficients = data.clone();
        table.transform_slice(Goldilocks::wrap_slice_mut(&mut data));
        let step = root * root % modulus;
        let mut point = root;
        for i in 0..data.len() {
            let index = i.reverse_bits() >> (usize::BITS - log_n);
            let expected = coefficients
                .iter()
                .rev()
                .fold(0u128, |acc, &c| (acc * point + u128::from(c)) % modulus);
            assert_eq!(
                u128::from(data[index]),
                expected,
                "log {log_n}, slot {index}"
            );
            point = point * step % modulus;
        }
    }
}

#[test]
fn inverse_words_match_odd_root_interpolation() {
    use bytemuck::TransparentWrapper;

    let p = Goldilocks::MODULUS_VALUE;
    let modulus = u128::from(p);
    for log_n in [4, 5, 9, 10, 11, 12] {
        let n = 1usize << log_n;
        let table = Goldilocks::get_ntt_table(log_n).unwrap();
        let root = u128::from(table.root().value());
        let inverse_root = (0..2 * n - 1).fold(1u128, |x, _| x * root % modulus);
        let inverse_n = modulus - (modulus - 1) / n as u128;
        assert_eq!(inverse_root * root % modulus, 1);
        assert_eq!(inverse_n * n as u128 % modulus, 1);

        // Start from arbitrary evaluation words, including lazy residues.
        let mut seed = 0x243f_6a88_85a3_08d3u64;
        let mut data: Vec<u64> = (0..n)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            })
            .collect();
        data[..8].copy_from_slice(&[p, u64::MAX, p - 1, 1, 0, p + 1, 1 << 32, (1 << 32) - 1]);
        let evaluations: Vec<_> = (0..n)
            .map(|i| u128::from(data[i.reverse_bits() >> (usize::BITS - log_n)]))
            .collect();
        table.inverse_transform_slice(Goldilocks::wrap_slice_mut(&mut data));

        // Coefficient j is root^(-j) / n times the evaluation polynomial
        // at root^(-2j). This uses no plan twiddles or forward transform.
        let mut factor = 1u128;
        for (j, &word) in data.iter().enumerate() {
            let point = factor * factor % modulus;
            let sum = evaluations
                .iter()
                .rev()
                .fold(0u128, |acc, &y| (acc * point + y) % modulus);
            let expected = sum * factor % modulus * inverse_n % modulus;
            assert_eq!(u128::from(word), expected, "log {log_n}, coefficient {j}");
            factor = factor * inverse_root % modulus;
        }
    }
}

#[test]
fn lazy_ntt_words_match_canonical_in_place() {
    use crate::transformation::AbstractNTT;
    use bytemuck::TransparentWrapper;

    let p = Goldilocks::MODULUS_VALUE;
    let words = [p, p + 1, u64::MAX, p - 1, 0, 1, 2, u64::MAX - 1];
    for log_n in [5, 10, 12] {
        let table = Goldilocks::generate_ntt_table(log_n).unwrap();
        for inverse in [false, true] {
            let mut raw: Vec<_> = words.iter().copied().cycle().take(1 << log_n).collect();
            let mut expected: Vec<_> = raw.iter().map(|v| Goldilocks::new(*v % p)).collect();
            let ptr = raw.as_mut_ptr();
            let lane = Goldilocks::wrap_slice_mut(&mut raw);
            assert_eq!(Goldilocks::peel_slice_mut(lane).as_mut_ptr(), ptr);
            if inverse {
                table.inverse_transform_slice(lane);
                table.inverse_transform_slice(&mut expected);
            } else {
                table.transform_slice(lane);
                table.transform_slice(&mut expected);
            }
            assert_eq!(raw.as_slice(), Goldilocks::peel_slice(&expected));
        }
    }
}

#[test]
fn monomial_word_views_match_full_transform() {
    use crate::transformation::{AbstractNTT, MonomialNTT};
    let table = Goldilocks::generate_ntt_table(5).unwrap();
    for degree in [0, 1, 15, 31] {
        for coeff in [Goldilocks::new(7), Goldilocks::new(1), Goldilocks::neg_one()] {
            let mut expected = [Goldilocks::zero(); 32];
            expected[degree] = coeff;
            table.transform_slice(&mut expected);
            let mut actual = [Goldilocks::new(u64::MAX); 32];
            if coeff == Goldilocks::new(1) {
                table.transform_coeff_one_monomial(degree, &mut actual);
            } else if coeff == Goldilocks::neg_one() {
                table.transform_coeff_neg_one_monomial(degree, &mut actual);
            } else {
                table.transform_monomial(coeff, degree, &mut actual);
            }
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn ntt_test() {
    use crate::{NTTPolynomial, Polynomial};
    let n = 1 << 10;
    let mut rng = rand::rng();
    let poly = Polynomial::<Goldilocks>::random(n, &mut rng);

    let ntt_poly: NTTPolynomial<Goldilocks> = poly.clone().into();

    let expect_poly: Polynomial<Goldilocks> = ntt_poly.into();
    assert_eq!(poly, expect_poly);
}
