use crate::{
    BinomialExtensionField, BinomiallyExtendable, Goldilocks, HasTwoAdicBionmialExtension,
    extension::TwoAdicField, field::Field,
};

use num_traits::Zero;

impl BinomiallyExtendable<2> for Goldilocks {
    // Verifiable in Sage with
    // `R.<x> = GF(p)[]; assert (x^2 - 7).is_irreducible()`.
    fn w() -> Self {
        Self::new(7)
    }

    // DTH_ROOT = W^((p - 1)/2).
    fn dth_root() -> Self {
        Self::new(18446744069414584320)
    }

    fn ext_generator() -> [Self; 2] {
        [
            Self::new(18081566051660590251),
            Self::new(16121475356294670766),
        ]
    }
}

impl HasTwoAdicBionmialExtension<2> for Goldilocks {
    const EXT_TWO_ADICITY: usize = 33;

    fn ext_two_adic_generator(bits: usize) -> [Self; 2] {
        assert!(bits <= 33);

        if bits == 33 {
            [Self::zero(), Self(15659105665374529263)]
        } else {
            [Self::two_adic_generator(bits), Self::zero()]
        }
    }
}

/// Extension of Goldilocks field.
pub type GoldilocksExtension = BinomialExtensionField<Goldilocks, 2>;

#[inline(always)]
fn add160(lo: u128, hi: u64, prod: u128) -> (u128, u64) {
    let (lo2, carry) = lo.overflowing_add(prod);
    (lo2, hi + u64::from(carry))
}

#[inline(always)]
fn mul7_160(lo: u128, hi: u64) -> (u128, u64) {
    let lo_lo = (lo as u64) as u128;
    let lo_hi = (lo >> 64) as u128;
    let t0 = lo_lo * 7;
    let t1 = lo_hi * 7 + (t0 >> 64);
    let new_lo = (t0 as u64 as u128) | ((t1 as u64 as u128) << 64);
    let new_hi = hi * 7 + (t1 >> 64) as u64;
    (new_lo, new_hi)
}

/// Fast `GoldilocksExtension4` multiplication (`F[X]/(X^4 - 7)`) using lazy 160-bit
/// accumulation and only 4 Goldilocks reductions (down from 22 modular muls).
#[inline(always)]
fn goldilocks_ext4_mul(a: &[Goldilocks; 4], b: &[Goldilocks; 4]) -> [Goldilocks; 4] {
    use crate::modulus::reduce160;
    let a0 = a[0].0 as u128;
    let a1 = a[1].0 as u128;
    let a2 = a[2].0 as u128;
    let a3 = a[3].0 as u128;
    let b0 = b[0].0 as u128;
    let b1 = b[1].0 as u128;
    let b2 = b[2].0 as u128;
    let b3 = b[3].0 as u128;

    // c0 = a0*b0 + 7*(a1*b3 + a2*b2 + a3*b1)
    let (lo, hi) = add160(a1 * b3, 0, a2 * b2);
    let (lo, hi) = add160(lo, hi, a3 * b1);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b0);
    let c0 = Goldilocks::new(reduce160(lo, hi));

    // c1 = a0*b1 + a1*b0 + 7*(a2*b3 + a3*b2)
    let (lo, hi) = add160(a2 * b3, 0, a3 * b2);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b1);
    let (lo, hi) = add160(lo, hi, a1 * b0);
    let c1 = Goldilocks::new(reduce160(lo, hi));

    // c2 = a0*b2 + a1*b1 + a2*b0 + 7*(a3*b3)
    let (lo, hi) = mul7_160(a3 * b3, 0);
    let (lo, hi) = add160(lo, hi, a0 * b2);
    let (lo, hi) = add160(lo, hi, a1 * b1);
    let (lo, hi) = add160(lo, hi, a2 * b0);
    let c2 = Goldilocks::new(reduce160(lo, hi));

    // c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0
    let (lo, hi) = add160(a0 * b3, 0, a1 * b2);
    let (lo, hi) = add160(lo, hi, a2 * b1);
    let (lo, hi) = add160(lo, hi, a3 * b0);
    let c3 = Goldilocks::new(reduce160(lo, hi));

    [c0, c1, c2, c3]
}

// Each defining polynomial is checked by an independent Rabin test in
// tests/extension_parameters.rs. No primitive-generator capability is claimed.
impl crate::BinomialExtensionParameters<4> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(7)
    }
    fn binomial_dth_root() -> Self {
        Self::new(281474976710656)
    }
    #[inline(always)]
    fn specialized_mul(a: &[Self; 4], b: &[Self; 4]) -> Option<[Self; 4]> {
        Some(goldilocks_ext4_mul(a, b))
    }
}
/// Degree-4 polynomial-basis extension defined by X^4-7.
/// Field size alone is not a composed proof security certificate.
pub type GoldilocksExtension4 = BinomialExtensionField<Goldilocks, 4>;
impl crate::BinomialExtensionParameters<5> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(3)
    }
    fn binomial_dth_root() -> Self {
        Self::new(1041288259238279555)
    }
}
/// Degree-5 polynomial-basis extension defined by X^5-3.
/// Field size alone is not a composed proof security certificate.
pub type GoldilocksExtension5 = BinomialExtensionField<Goldilocks, 5>;

impl crate::BinomialExtensionParameters<3> for Goldilocks {
    fn binomial_w() -> Self {
        Self::new(7)
    }
    fn binomial_dth_root() -> Self {
        Self::new(18446744065119617025)
    }
}
/// Degree-3 polynomial-basis extension defined by X^3-7.
/// No primitive-generator capability or composed security level is asserted.
pub type GoldilocksExtension3 = BinomialExtensionField<Goldilocks, 3>;

/// Fast `GoldilocksExtension6` multiplication (`F[X]/(X^6 - 7)`) using lazy 160-bit
/// accumulation and only 6 Goldilocks reductions (down from 18+ modular muls and ~30 modular adds).
/// Maximum accumulator carry `hi <= 36 < 2^32`, unconditionally safe for `reduce160`.
#[inline(always)]
fn goldilocks_ext6_mul(a: &[Goldilocks; 6], b: &[Goldilocks; 6]) -> [Goldilocks; 6] {
    use crate::modulus::reduce160;
    let a0 = a[0].0 as u128;
    let a1 = a[1].0 as u128;
    let a2 = a[2].0 as u128;
    let a3 = a[3].0 as u128;
    let a4 = a[4].0 as u128;
    let a5 = a[5].0 as u128;
    let b0 = b[0].0 as u128;
    let b1 = b[1].0 as u128;
    let b2 = b[2].0 as u128;
    let b3 = b[3].0 as u128;
    let b4 = b[4].0 as u128;
    let b5 = b[5].0 as u128;

    // c0 = a0*b0 + 7*(a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1)
    let (lo, hi) = add160(a1 * b5, 0, a2 * b4);
    let (lo, hi) = add160(lo, hi, a3 * b3);
    let (lo, hi) = add160(lo, hi, a4 * b2);
    let (lo, hi) = add160(lo, hi, a5 * b1);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b0);
    let c0 = Goldilocks::new(reduce160(lo, hi));

    // c1 = a0*b1 + a1*b0 + 7*(a2*b5 + a3*b4 + a4*b3 + a5*b2)
    let (lo, hi) = add160(a2 * b5, 0, a3 * b4);
    let (lo, hi) = add160(lo, hi, a4 * b3);
    let (lo, hi) = add160(lo, hi, a5 * b2);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b1);
    let (lo, hi) = add160(lo, hi, a1 * b0);
    let c1 = Goldilocks::new(reduce160(lo, hi));

    // c2 = a0*b2 + a1*b1 + a2*b0 + 7*(a3*b5 + a4*b4 + a5*b3)
    let (lo, hi) = add160(a3 * b5, 0, a4 * b4);
    let (lo, hi) = add160(lo, hi, a5 * b3);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b2);
    let (lo, hi) = add160(lo, hi, a1 * b1);
    let (lo, hi) = add160(lo, hi, a2 * b0);
    let c2 = Goldilocks::new(reduce160(lo, hi));

    // c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0 + 7*(a4*b5 + a5*b4)
    let (lo, hi) = add160(a4 * b5, 0, a5 * b4);
    let (lo, hi) = mul7_160(lo, hi);
    let (lo, hi) = add160(lo, hi, a0 * b3);
    let (lo, hi) = add160(lo, hi, a1 * b2);
    let (lo, hi) = add160(lo, hi, a2 * b1);
    let (lo, hi) = add160(lo, hi, a3 * b0);
    let c3 = Goldilocks::new(reduce160(lo, hi));

    // c4 = a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 + 7*(a5*b5)
    let (lo, hi) = mul7_160(a5 * b5, 0);
    let (lo, hi) = add160(lo, hi, a0 * b4);
    let (lo, hi) = add160(lo, hi, a1 * b3);
    let (lo, hi) = add160(lo, hi, a2 * b2);
    let (lo, hi) = add160(lo, hi, a3 * b1);
    let (lo, hi) = add160(lo, hi, a4 * b0);
    let c4 = Goldilocks::new(reduce160(lo, hi));

    // c5 = a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0
    let (lo, hi) = add160(a0 * b5, 0, a1 * b4);
    let (lo, hi) = add160(lo, hi, a2 * b3);
    let (lo, hi) = add160(lo, hi, a3 * b2);
    let (lo, hi) = add160(lo, hi, a4 * b1);
    let (lo, hi) = add160(lo, hi, a5 * b0);
    let c5 = Goldilocks::new(reduce160(lo, hi));

    [c0, c1, c2, c3, c4, c5]
}

impl crate::BinomialExtensionParameters<6> for Goldilocks {
    // Verified: 7^((p-1)/2) != 1 and 7^((p-1)/3) != 1 mod p, so X^6 - 7 is irreducible over GF(p).
    fn binomial_w() -> Self {
        Self::new(7)
    }
    // 7^((p - 1) / 6) mod p (primitive 6th root of unity in Goldilocks).
    fn binomial_dth_root() -> Self {
        Self::new(18446744065119617026)
    }
    #[inline(always)]
    fn specialized_mul(a: &[Self; 6], b: &[Self; 6]) -> Option<[Self; 6]> {
        Some(goldilocks_ext6_mul(a, b))
    }
}
/// Degree-6 polynomial-basis extension defined by X^6-7 (`|E| = p^6 ≈ 2^384`),
/// enabling full 128-bit adaptive post-quantum QROM security under `refs/2025-2166.pdf`.
pub type GoldilocksExtension6 = BinomialExtensionField<Goldilocks, 6>;
