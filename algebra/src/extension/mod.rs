mod binomial_extension;
mod helper;
mod packed;

pub use binomial_extension::*;
pub use helper::*;
pub use packed::*;

use crate::Field;
use core::iter;
use std::ops::{Add, AddAssign, Mul, MulAssign, Sub, SubAssign};

/// Abstract Extension Field
pub trait AbstractExtensionField<Base: Field>:
    Field
    + From<Base>
    + Add<Base, Output = Self>
    + AddAssign<Base>
    + Sub<Base, Output = Self>
    + SubAssign<Base>
    + Mul<Base, Output = Self>
    + MulAssign<Base>
{
    /// Extension degree
    const D: usize;

    /// Convert from base field
    fn from_base(b: Base) -> Self;

    /// Suppose this field extension is represented by the quotient
    /// ring B[X]/(f(X)) where B is `Base` and f is an irreducible
    /// polynomial of degree `D`. This function takes a slice `bs` of
    /// length at most D, and constructs the field element
    /// \sum_i bs[i] * X^i.
    ///
    /// NB: The value produced by this function fundamentally depends
    /// on the choice of irreducible polynomial f. Care must be taken
    /// to ensure portability if these values might ever be passed to
    /// (or rederived within) another compilation environment where a
    /// different f might have been used.
    fn from_base_slice(bs: &[Base]) -> Self;

    /// Similar to `core:array::from_fn`, with the same caveats as
    /// `from_base_slice`.
    fn from_base_fn<F: FnMut(usize) -> Base>(f: F) -> Self;

    /// Suppose this field extension is represented by the quotient
    /// ring B[X]/(f(X)) where B is `Base` and f is an irreducible
    /// polynomial of degree `D`. This function takes a field element
    /// \sum_i bs[i] * X^i and returns the coefficients as a slice
    /// `bs` of length at most D containing, from lowest degree to
    /// highest.
    ///
    /// NB: The value produced by this function fundamentally depends
    /// on the choice of irreducible polynomial f. Care must be taken
    /// to ensure portability if these values might ever be passed to
    /// (or rederived within) another compilation environment where a
    /// different f might have been used.
    fn as_base_slice(&self) -> &[Base];

    /// Replace one coefficient in the same order as `as_base_slice`.
    #[inline]
    fn with_base_component(self, d: usize, value: Base) -> Self {
        Self::from_base_fn(|i| if i == d { value } else { self.as_base_slice()[i] })
    }

    /// Suppose this field extension is represented by the quotient
    /// ring B[X]/(f(X)) where B is `Base` and f is an irreducible
    /// polynomial of degree `D`. This function returns the field
    /// element `X^exponent` if `exponent < D` and panics otherwise.
    /// (The fact that f is not known at the point that this function
    /// is defined prevents implementing exponentiation of higher
    /// powers since the reduction cannot be performed.)
    ///
    /// NB: The value produced by this function fundamentally depends
    /// on the choice of irreducible polynomial f. Care must be taken
    /// to ensure portability if these values might ever be passed to
    /// (or rederived within) another compilation environment where a
    /// different f might have been used.
    fn monomial(exponent: usize) -> Self {
        assert!(exponent < Self::D, "requested monomial of too high degree");
        let mut vec = vec![Base::zero(); Self::D];
        vec[exponent] = Base::one();
        Self::from_base_slice(&vec)
    }

    /// Inner product `sum_i ws[i] * xs[i]` between extension weights and base-field values.
    #[inline]
    fn dot_base(ws: &[Self], xs: &[Base]) -> Self {
        let mut acc = Self::zero();
        for (&w, &x) in ws.iter().zip(xs.iter()) {
            acc += w * x;
        }
        acc
    }

    /// Multi-vector inner products `[sum_i ws_list[m][i] * xs[i]]_m`, reading `xs` once in L1 tiles.
    #[inline]
    fn dot_base_multi(ws_list: &[&[Self]], xs: &[Base]) -> Vec<Self> {
        let m = ws_list.len();
        let mut accs = vec![Self::zero(); m];
        let tile = 256usize.min(xs.len()).max(1);
        let mut j0 = 0usize;
        while j0 < xs.len() {
            let j1 = (j0 + tile).min(xs.len());
            let x_tile = &xs[j0..j1];
            for (k, ws) in ws_list.iter().enumerate() {
                let mut acc = accs[k];
                for (&w, &x) in ws[j0..j1].iter().zip(x_tile.iter()) {
                    acc += w * x;
                }
                accs[k] = acc;
            }
            j0 = j1;
        }
        accs
    }

    /// Accumulate `out[j] += sum_r coeffs[r] * rows[r][j]` for a slice of base-field rows.
    #[inline]
    fn combine_base_rows(out: &mut [Self], coeffs: &[Self], rows: &[&[Base]]) {
        debug_assert_eq!(coeffs.len(), rows.len());
        for (&c, &row) in coeffs.iter().zip(rows.iter()) {
            for (dst, &x) in out.iter_mut().zip(row.iter()) {
                *dst += c * x;
            }
        }
    }
}

/// Extension field trait
pub trait ExtensionField<Base: Field + PackedField<Scalar = Base>>:
    Field + AbstractExtensionField<Base>
{
    /// ExtensionPacking type
    type ExtensionPacking: AbstractExtensionField<Base> + 'static + Copy + Send + Sync;

    /// Check is in base field or not
    fn is_in_basefield(&self) -> bool {
        self.as_base_slice()[1..].iter().all(Base::is_zero)
    }

    /// Convert into base field
    fn as_base(&self) -> Option<Base> {
        if self.is_in_basefield() {
            Some(self.as_base_slice()[0])
        } else {
            None
        }
    }

    /// Power packed
    // fn ext_powers_packed(&self) -> impl Iterator<Item = Self::ExtensionPacking> {
    fn ext_powers_packed(&self) -> Vec<Self::ExtensionPacking> {
        let powers: Vec<_> = powers(self).take(Base::WIDTH + 1).collect();
        // Transpose first WIDTH powers
        let current = Self::ExtensionPacking::from_base_fn(|i| {
            Base::from_fn(|j| powers[j].as_base_slice()[i])
        });
        // Broadcast self^WIDTH
        let multiplier =
            Self::ExtensionPacking::from_base_fn(|i| powers[Base::WIDTH].as_base_slice()[i]);

        core::iter::successors(Some(current), move |&current| Some(current * multiplier)).collect()
    }
}

/// Binomial extension field trait.
/// A extension field with a irreducible polynomial X^d-W
/// such that the extension is `F[X]/(X^d-W)`.
pub trait BinomiallyExtendable<const D: usize>: Field {
    /// W
    fn w() -> Self;

    /// DTH_ROOT = W^((n - 1)/D).
    /// n is the order of base field.
    /// Only works when exists k such that n = kD + 1.
    fn dth_root() -> Self;

    /// ext generator
    fn ext_generator() -> [Self; D];
}

/// Arithmetic parameters for a binomial extension F[X]/(X^D-W).
/// Implementors must provide an irreducible polynomial, D>0 dividing |F|-1,
/// and W^((|F|-1)/D) for the coefficient-wise Frobenius implementation.
/// This capability does not require a primitive multiplicative generator.
/// Existing BinomiallyExtendable implementations retain compatibility through
/// the blanket implementation below.
pub trait BinomialExtensionParameters<const D: usize>: Field {
    /// Constant W in the defining polynomial X^D-W.
    fn binomial_w() -> Self;
    /// W^((|F|-1)/D), used to apply the base-field Frobenius.
    fn binomial_dth_root() -> Self;
    /// Optional specialized multiplication in `F[X]/(X^D - W)`.
    #[inline(always)]
    fn specialized_mul(_a: &[Self; D], _b: &[Self; D]) -> Option<[Self; D]> {
        None
    }
    /// Optional specialized base-extension inner product `sum_i ws[i] * xs[i]`.
    #[inline]
    fn specialized_dot_base(_ws: &[[Self; D]], _xs: &[Self]) -> Option<[Self; D]> {
        None
    }
    /// Optional specialized multi-vector base-extension inner product.
    #[inline]
    fn specialized_dot_base_multi(
        _ws_list: &[&[[Self; D]]],
        _xs: &[Self],
    ) -> Option<Vec<[Self; D]>> {
        None
    }
    /// Optional specialized `out[j] += sum_r coeffs[r] * rows[r][j]`.
    #[inline]
    fn specialized_combine_base_rows(
        _out: &mut [[Self; D]],
        _coeffs: &[[Self; D]],
        _rows: &[&[Self]],
    ) -> bool {
        false
    }
}
impl<F: BinomiallyExtendable<D>, const D: usize> BinomialExtensionParameters<D> for F {
    fn binomial_w() -> Self {
        <Self as BinomiallyExtendable<D>>::w()
    }
    fn binomial_dth_root() -> Self {
        <Self as BinomiallyExtendable<D>>::dth_root()
    }
}

///  Has Frobenius trait
pub trait HasFrobenius<F: Field + Packable>: ExtensionField<F> {
    /// frobenius
    fn frobenius(&self) -> Self;

    /// repeated_frobenius
    fn repeated_frobenius(&self, count: usize) -> Self;

    /// frobenius_inv
    fn frobenius_inv(&self) -> Self;

    /// minimal_poly
    fn minimal_poly(mut self) -> Vec<F> {
        let mut m = vec![Self::one()];
        for _ in 0..Self::D {
            m = naive_poly_mul(&m, &[-self, Self::one()]);
            self = self.frobenius();
        }
        let mut m_iter = m
            .into_iter()
            .map(|c| c.as_base().expect("Extension is not algebraic?"));
        let m: Vec<F> = m_iter.by_ref().take(Self::D + 1).collect();
        debug_assert_eq!(m.len(), Self::D + 1);
        debug_assert_eq!(m.last(), Some(&F::one()));
        debug_assert!(m_iter.all(|c| c.is_zero()));
        m
    }

    /// galois_group
    fn galois_group(self) -> Vec<Self> {
        iter::successors(Some(self), |x| Some(x.frobenius()))
            .take(Self::D)
            .collect()
    }
}

/// A field which supplies information like the two-adicity of its multiplicative group, and methods
/// for obtaining two-adic generators.
pub trait TwoAdicField: Field {
    /// The number of factors of two in this field's multiplicative group.
    const TWO_ADICITY: usize;

    /// Returns a generator of the multiplicative group of order `2^bits`.
    /// Assumes `bits < TWO_ADICITY`, otherwise the result is undefined.
    #[must_use]
    fn two_adic_generator(bits: usize) -> Self;
}

/// Optional trait for implementing Two Adic Binomial Extension Field.
pub trait HasTwoAdicBionmialExtension<const D: usize>: BinomiallyExtendable<D> {
    /// EXT_TWO_ADICITY
    const EXT_TWO_ADICITY: usize;

    /// ext_two_adic_generator
    fn ext_two_adic_generator(bits: usize) -> [Self; D];
}
