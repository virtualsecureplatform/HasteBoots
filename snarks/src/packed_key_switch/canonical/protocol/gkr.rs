//! Complete final key-switch stage with zero-helper-commitment LogUp-GKR comparisons.
pub use super::Parameters;
use super::*;

pub type Proof<F, EF, O, S, B, M> =
    BackendProof<F, O, S, B, packed_decomposition::canonical::gkr::Proof<F, EF, O, M>>;

/// Prove original-key products, canonical negative-a digits via LogUp-GKR, and extraction.
pub fn prove<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_inner::<F, EF, H, P, R, comparison::Gkr>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify using only trusted key/parameters and the original public endpoints.
pub fn verify<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &Proof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_inner::<F, EF, H, P, comparison::Gkr>(trans, pp, key, acc, a, b, proof)
}

/// Final key-switch proof with TRUE inline HyperPlonk-masked LogUp-GKR comparisons.
pub type ZkProof<F, EF, O, S, B, M> =
    BackendProof<F, O, S, B, packed_decomposition::canonical::gkr::ZkProof<F, EF, O, M>>;

/// Prove key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn prove_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<ZkProof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_inner::<F, EF, H, P, R, comparison::GkrZk>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn verify_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &ZkProof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_inner::<F, EF, H, P, comparison::GkrZk>(trans, pp, key, acc, a, b, proof)
}

/// Batched final key-switch proof with multi-root NTT, product, and LogUp-GKR comparisons.
pub type BatchedProof<F, EF, O, S, M> =
    BatchedBackendProof<F, O, S, M, packed_decomposition::canonical::gkr::Proof<F, EF, O, M>>;

/// Prove batched final key-switch stage (collapsing ~96 small WHIR proofs into 7).
pub fn prove_batched<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<BatchedProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_batched_inner::<F, EF, H, P, R, comparison::Gkr>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify batched final key-switch stage.
pub fn verify_batched<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &BatchedProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_batched_inner::<F, EF, H, P, comparison::Gkr>(trans, pp, key, acc, a, b, proof)
}

/// Batched final key-switch proof with TRUE inline HyperPlonk-masked LogUp-GKR comparisons.
pub type BatchedZkProof<F, EF, O, S, M> =
    BatchedBackendProof<F, O, S, M, packed_decomposition::canonical::gkr::ZkProof<F, EF, O, M>>;

/// Prove batched final key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn prove_batched_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<BatchedZkProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_batched_inner::<F, EF, H, P, R, comparison::GkrZk>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify batched final key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn verify_batched_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &BatchedZkProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_batched_inner::<F, EF, H, P, comparison::GkrZk>(trans, pp, key, acc, a, b, proof)
}
