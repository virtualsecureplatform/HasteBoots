use algebra::{BabyBear, Field, FieldUniformSampler, Goldilocks};
use rand::{CryptoRng, RngCore, SeedableRng, distr::Distribution, rngs::StdRng};

fn compare<F: Field>() {
    let mut actual = StdRng::seed_from_u64(472);
    let mut reference = actual.clone();
    let sampler = FieldUniformSampler::<F>::new();
    for _ in 0..65536 {
        assert_eq!(F::random(&mut actual), sampler.sample(&mut reference));
    }
    assert_eq!(actual.next_u64(), reference.next_u64());
}

#[test]
fn matches_locked_uniform_and_rng_position() {
    compare::<Goldilocks>();
    compare::<BabyBear>();
}

// Force rejections even for the nearly full-width Goldilocks modulus.
struct Words(Vec<u64>);

impl RngCore for Words {
    fn next_u32(&mut self) -> u32 {
        self.0.pop().unwrap() as u32
    }
    fn next_u64(&mut self) -> u64 {
        self.0.pop().unwrap()
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        panic!("unexpected byte request");
    }
}

impl CryptoRng for Words {}

#[test]
fn reject_just_below_and_accept_at_low_word_threshold() {
    // Words are popped from the end. The first low product is threshold - 1.
    let p = Goldilocks::MODULUS_VALUE;
    assert_eq!((p - 3).wrapping_mul(p), p.wrapping_neg() % p - 1);
    assert_eq!(u64::MAX.wrapping_mul(p), p.wrapping_neg() % p);
    let mut words = Words(vec![u64::MAX, p - 3]);
    assert_eq!(Goldilocks::random(&mut words).value(), p - 1);
    assert!(words.0.is_empty());

    let p = BabyBear::MODULUS_VALUE;
    assert_eq!((p - 4).wrapping_mul(p), p.wrapping_neg() % p - 1);
    assert_eq!((u32::MAX - 1).wrapping_mul(p), p.wrapping_neg() % p);
    let mut words = Words(vec![(u32::MAX - 1) as u64, (p - 4) as u64]);
    assert_eq!(BabyBear::random(&mut words).value(), p - 1);
    assert!(words.0.is_empty());
}

#[test]
fn reject_zero_words_and_return_last_residue() {
    let mut words = Words(vec![u64::MAX, 0, 0]);
    assert_eq!(
        Goldilocks::random(&mut words).value(),
        Goldilocks::MODULUS_VALUE - 1
    );
    assert!(words.0.is_empty());
    let mut words = Words(vec![u32::MAX as u64, 0, 0]);
    assert_eq!(
        BabyBear::random(&mut words).value(),
        BabyBear::MODULUS_VALUE - 1
    );
    assert!(words.0.is_empty());
}

#[test]
fn extension_coordinates_match_uniform_sampler_and_rng_position() {
    use algebra::AbstractExtensionField;

    macro_rules! compare_extension {
        ($base:ty, $extension:ty, $degree:expr) => {{
            let mut inherent = StdRng::seed_from_u64(789);
            let mut by_trait = inherent.clone();
            let mut reference = inherent.clone();
            let sampler = FieldUniformSampler::<$base>::new();
            for _ in 0..1024 {
                let expected: [$base; $degree] =
                    std::array::from_fn(|_| sampler.sample(&mut reference));
                let a = <$extension>::random(&mut inherent);
                let b = <$extension as Field>::random(&mut by_trait);
                assert_eq!(a.as_base_slice(), &expected);
                assert_eq!(b.as_base_slice(), &expected);
            }
            let next = reference.next_u64();
            assert_eq!(inherent.next_u64(), next);
            assert_eq!(by_trait.next_u64(), next);
        }};
    }

    compare_extension!(Goldilocks, algebra::GoldilocksExtension, 2);
    compare_extension!(Goldilocks, algebra::GoldilocksExtension3, 3);
    compare_extension!(Goldilocks, algebra::GoldilocksExtension4, 4);
    compare_extension!(Goldilocks, algebra::GoldilocksExtension5, 5);
    compare_extension!(Goldilocks, algebra::GoldilocksExtension6, 6);
    compare_extension!(BabyBear, algebra::BabyBearExetension, 4);
    compare_extension!(BabyBear, algebra::BabyBearExtension5, 5);
    compare_extension!(BabyBear, algebra::BabyBearExtension6, 6);
    compare_extension!(BabyBear, algebra::BabyBearExtension8, 8);
}
