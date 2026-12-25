//! Experimental profile-bound complete PBS; versioning is not certification.
//! The complete wire version below is distinct from profile schedules 4/5.
//! Proof-review boundaries and source mapping: `docs/security-proof-guide.md`.
use super::*;
use pcs::{
    classical_profile::ProfileParameters,
    utils::hash::{Blake3Hash, Digest512, Hash, Shake256Hash},
};
use sha2::Sha512;

/// Dedicated complete wire/transcript version for classical-profile plumbing.
pub const PROTOCOL_VERSION: u32 = 12;

/// Complete proof carrying the independently expected profile identifier.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof<F: Field, EF: Field, S, B> {
    pub(super) profile_id: Digest512,
    pub(super) payload: shared::Proof<F, EF, Digest512, S, B>,
}

/// Retained public-key preprocessing, bound to its original trusted profile.
/// Defaults to `Sha512` for legacy Protocol-12; Protocol-13..16 default to `Shake256Hash`
/// and also support `Blake3Hash`, `Shake256_256Hash`, or `Blake3_256Hash` via `preprocess_gkr_with_hash`.
pub struct ProverSetup<F, P, H = Sha512>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    profile_id: Digest512,
    hash_suite: &'static str,
    pub(super) inner: canonical_setup::ProverSetup<F, H, P>,
}

/// Public setup only: no retained source state or private trace.
/// `O` defaults to `Digest512` for 512-bit post-quantum digests and also supports `Digest256` (`[u8; 32]`)
/// for classical-ROM shorter-digest deployments.
#[derive(Clone, Debug, Serialize)]
pub struct VerifierSetup<O = Digest512> {
    profile_id: Digest512,
    hash_suite: &'static str,
    inner: super::super::VerifierSetup<O>,
}

impl<F, P, H> ProverSetup<F, P, H>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    /// Obtain standalone verification material for this exact profile/key pair.
    pub fn verifier(&self) -> VerifierSetup<H::Output> {
        VerifierSetup {
            profile_id: self.profile_id,
            hash_suite: self.hash_suite,
            inner: self.inner.verifier(),
        }
    }
    pub(super) fn inner_ref(&self) -> &canonical_setup::ProverSetup<F, H, P> {
        &self.inner
    }
    pub(super) fn profile_id(&self) -> Digest512 {
        self.profile_id
    }
    pub(super) fn hash_suite(&self) -> &'static str {
        self.hash_suite
    }
}

impl<O> VerifierSetup<O> {
    pub(super) fn inner_ref(&self) -> &super::super::VerifierSetup<O> {
        &self.inner
    }
    pub(super) fn profile_id(&self) -> Digest512 {
        self.profile_id
    }
    pub(super) fn hash_suite(&self) -> &'static str {
        self.hash_suite
    }
}

pub(super) fn parameters<P>(bundle: &ProfileParameters<P>) -> Parameters<'_, P> {
    let p = bundle.roles();
    Parameters {
        coefficients: &p[0],
        evaluations: &p[0],
        key: &p[0],
        inputs: &p[0],
        borrows: &p[0],
        helper: &p[1],
        accumulators: [&p[0]; 4],
        monomial: &p[0],
        final_stage: final_stage::Parameters {
            coefficients: &p[2],
            evaluations: &p[2],
            key: &p[2],
            input: &p[2],
            borrows: &p[2],
            helper: &p[3],
        },
    }
}

/// Preprocess original public evaluation keys with profile-constructed oracles.
pub fn preprocess<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, P>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Sha512>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let roles = bundle.roles();
    let dimensions = config.variables(roles[0].width())?;
    if roles.iter().zip(dimensions).any(|(p, n)| p.num_vars() != n) {
        return Err(error("profile differs from native PBS dimensions"));
    }
    let inner = canonical_setup::preprocess::<F, Sha512, P, R>(
        &canonical_setup::Parameters {
            source: &roles[0],
            helper: &roles[1],
            final_source: &roles[2],
            final_helper: &roles[3],
        },
        config,
        br,
        ks,
        rng,
    )?;
    Ok(ProverSetup {
        profile_id: bundle.profile().id(),
        hash_suite: Sha512::SUITE_ID,
        inner,
    })
}

/// Preprocess evaluation keys with joint-tree LiftWHIR grouping using an explicit
/// hash backend `H` (`Shake256Hash`, `Blake3Hash`, `Shake256_256Hash`, `Blake3_256Hash`, or `Sha512`).
pub fn preprocess_gkr_with_hash<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, P, H>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let roles = bundle.roles();
    let dimensions = config.variables(roles[0].width())?;
    if roles.iter().zip(dimensions).any(|(p, n)| p.num_vars() != n) {
        return Err(error("profile differs from native PBS dimensions"));
    }
    let inner = canonical_setup::preprocess_grouped::<F, H, P, R>(
        &canonical_setup::Parameters {
            source: &roles[0],
            helper: &roles[1],
            final_source: &roles[2],
            final_helper: &roles[3],
        },
        config,
        br,
        ks,
        rng,
    )?;
    Ok(ProverSetup {
        profile_id: bundle.profile().id(),
        hash_suite: H::SUITE_ID,
        inner,
    })
}

/// Wave-10 Cross-Role Batched Static-Key preprocessing for Protocol-18/19 (`v18`):
/// embeds `ks_key` inside `br_key`'s joint LiftWHIR Merkle tree (`96 -> 97` physical rows)
/// so `v18` proves and verifies with **3 total WHIR openings** instead of 4 (eliminating
/// `ks_key_opening`: `-210 KiB` on `E_3 B=8`, `-550 KiB` on `E_5 B=8`, `-25%` verify time!).
pub fn preprocess_v18_with_hash<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, P, H>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let roles = bundle.roles();
    let dimensions = config.variables(roles[0].width())?;
    if roles.iter().zip(dimensions).any(|(p, n)| p.num_vars() != n) {
        return Err(error("profile differs from native PBS dimensions"));
    }
    let inner = canonical_setup::preprocess_grouped_batched_keys::<F, H, P, R>(
        &canonical_setup::Parameters {
            source: &roles[0],
            helper: &roles[1],
            final_source: &roles[2],
            final_helper: &roles[3],
        },
        config,
        br,
        ks,
        rng,
    )?;
    Ok(ProverSetup {
        profile_id: bundle.profile().id(),
        hash_suite: H::SUITE_ID,
        inner,
    })
}

/// Preprocess evaluation keys with joint-tree LiftWHIR grouping for Protocol-13/14
/// using the default post-quantum sponge hash **`SHAKE256-512`** (`refs/2026-128.pdf`).
pub fn preprocess_gkr<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, P, Shake256Hash>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Shake256Hash>,
    R: Rng + CryptoRng,
{
    preprocess_gkr_with_hash::<F, EF, Shake256Hash, P, R>(bundle, config, br, ks, rng)
}

/// Preprocess evaluation keys with joint-tree LiftWHIR grouping using **`BLAKE3-512`** XOF.
pub fn preprocess_gkr_blake3<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, P, Blake3Hash>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Blake3Hash>,
    R: Rng + CryptoRng,
{
    preprocess_gkr_with_hash::<F, EF, Blake3Hash, P, R>(bundle, config, br, ks, rng)
}

/// Prove every native PBS stage with an explicit profile and version-12 framing.
pub fn prove<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
) -> Result<Proof<F, EF, P::SingleProof, P::BatchProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Sha512>,
    R: Rng + CryptoRng,
{
    prove_with_statistics(
        bundle,
        setup,
        s,
        trace,
        rng,
        &mut ProverStatistics::default(),
    )
}

/// Prove every native PBS stage with an explicit profile and version-12 framing,
/// recording per-phase prover timings.
pub fn prove_with_statistics<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<Proof<F, EF, P::SingleProof, P::BatchProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Sha512>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id {
        return Err(error("classical prover profile mismatch"));
    }
    let transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    let payload = super::prove_inner::<F, EF, Sha512, P, R, stages::ClassicalShared>(
        &parameters(bundle),
        &setup.inner,
        s,
        trace,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(Proof {
        profile_id: id,
        payload,
    })
}

/// Verify from trusted profile parameters, public setup and ciphertexts only.
pub fn verify<F, EF, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &Proof<F, EF, P::SingleProof, P::BatchProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Sha512>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id {
        return Err(error("classical verifier profile mismatch"));
    }
    let transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    super::verify_inner::<F, EF, Sha512, P, stages::ClassicalShared>(
        &parameters(bundle),
        &setup.inner,
        s,
        &proof.payload,
        Some(transcript),
    )
}

/// Dedicated complete wire/transcript version for LogUp-GKR classical-profile plumbing.
pub const PROTOCOL_VERSION_GKR: u32 = 13;

/// Complete proof using zero-helper-commitment LogUp-GKR (`refs/2023-1284.pdf`)
/// and a single cross-stage deferred Role-0 LiftWHIR multi-root opening.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GkrProof<F: Field, EF: Field, S, B, M> {
    pub(super) profile_id: Digest512,
    pub(super) payload: DeferredGkrPayload<
        F,
        Digest512,
        crate::packed_decomposition::canonical::gkr::MultProof<F, EF, Digest512, ()>,
        crate::packed_key_switch::canonical::protocol::gkr::DeferredProof<F, EF, Digest512, M>,
        M,
    >,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

/// Prove every native PBS stage using zero-helper-commitment LogUp-GKR (`PROTOCOL_VERSION_GKR = 13`)
/// with an explicit 512-bit hash backend `H` (`Shake256Hash`, `Blake3Hash`, or `Sha512`).
pub fn prove_gkr_with_hash_statistics<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_deferred_gkr_inner::<F, EF, H, P, R, stages::ClassicalGkr>(
        &parameters(bundle),
        &setup.inner,
        s,
        trace,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(GkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Low-memory consuming variant of `prove_gkr_with_hash_statistics`: extracts witness tables and
/// immediately drops the `PBSTrace` (~1.02 GiB) before committing Role-0 codewords.
pub fn prove_gkr_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    s: &Statement<'_, F>,
    trace: PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let t_ext = std::time::Instant::now();
    let prepared = super::prepare_witness(&expected.config, pp.coefficients.width(), &trace)?;
    drop(trace);
    stats.preparation += t_ext.elapsed();
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_deferred_gkr_prepared::<F, EF, H, P, R, stages::ClassicalGkr>(
        &pp,
        &setup.inner,
        s,
        prepared,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(GkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Prove every native PBS stage using zero-helper-commitment LogUp-GKR (`PROTOCOL_VERSION_GKR = 13`)
/// with the default **`SHAKE256-512`** sponge hash (`refs/2026-128.pdf`).
pub fn prove_gkr_with_statistics<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, Shake256Hash>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Shake256Hash>,
    R: Rng + CryptoRng,
{
    prove_gkr_with_hash_statistics::<F, EF, Shake256Hash, P, R>(bundle, setup, s, trace, rng, stats)
}

/// Prove Protocol-13 using **`BLAKE3-512`** XOF.
pub fn prove_gkr_blake3_with_statistics<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, Blake3Hash>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Blake3Hash>,
    R: Rng + CryptoRng,
{
    prove_gkr_with_hash_statistics::<F, EF, Blake3Hash, P, R>(bundle, setup, s, trace, rng, stats)
}

/// Verify a LogUp-GKR complete PBS proof (`PROTOCOL_VERSION_GKR = 13`) with explicit hash `H`.
pub fn verify_gkr_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    super::verify_deferred_gkr_inner::<F, EF, H, P, stages::ClassicalGkr>(
        &parameters(bundle),
        &setup.inner,
        s,
        &proof.payload,
        Some(transcript),
    )
}

/// Verify a LogUp-GKR complete PBS proof (`PROTOCOL_VERSION_GKR = 13`) using default **`SHAKE256-512`**.
pub fn verify_gkr<F, EF, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Shake256Hash>,
{
    verify_gkr_with_hash::<F, EF, Shake256Hash, P>(bundle, setup, s, proof)
}

/// Verify a Protocol-13 proof using **`BLAKE3-512`** XOF.
pub fn verify_gkr_blake3<F, EF, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &GkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Blake3Hash>,
{
    verify_gkr_with_hash::<F, EF, Blake3Hash, P>(bundle, setup, s, proof)
}

/// Complete `K`-gate Shared-Key Batched TFHE PBS proof (`PROTOCOL_VERSION_GKR_BATCH = 15`):
/// authenticates `K` TFHE PBS evaluations in ONE Role-0 LiftWHIR opening and ONE Role-2 WHIR opening,
/// opening `br_key` and `ks_key` ONCE across the entire `K`-gate batch.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedGkrProof<F: Field, EF: Field, S, B, M> {
    pub(super) profile_id: Digest512,
    pub(super) payload: super::BatchedDeferredGkrPayload<F, EF, Digest512, M>,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

/// Low-memory consuming prover for `K` batched TFHE PBS gates sharing ONE preprocessed key setup.
pub fn prove_batch_gkr_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[Statement<'_, F>],
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<BatchedGkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use rayon::prelude::*;
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    if statements.is_empty() || statements.len() != traces.len() {
        return Err(error("batched PBS statement/trace count mismatch"));
    }
    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let width = pp.coefficients.width();
    let t_ext = std::time::Instant::now();
    let prepared_gates: Vec<_> = traces
        .into_par_iter()
        .map(|trace| super::prepare_witness(&expected.config, width, &trace))
        .collect::<Result<Vec<_>, _>>()?;
    stats.preparation += t_ext.elapsed();

    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_batch_deferred_gkr_prepared::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        statements,
        prepared_gates,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(BatchedGkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Verify a `K`-gate Shared-Key Batched TFHE PBS proof (`PROTOCOL_VERSION_GKR_BATCH = 15`).
pub fn verify_batch_gkr_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    statements: &[Statement<'_, F>],
    proof: &BatchedGkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    super::verify_batch_deferred_gkr_inner::<F, EF, H, P>(
        &parameters(bundle),
        &setup.inner,
        statements,
        &proof.payload,
        Some(transcript),
    )
}

/// Dedicated complete wire/transcript version for Witness-Hiding Protocol-14
/// (`VEIL LiftWHIR + inline HyperPlonk A.3 masked LogUp-GKR + single deferred Role-0 opening`).
pub const PROTOCOL_VERSION_GKR_ZK: u32 = 14;

/// Complete Protocol-14 proof:
/// - Fresh 256-bit blinding salt bound into the Fiat-Shamir transcript (`2025/536` Thm 7.1)
/// - VEIL full-extension LiftWHIR commitment/opening blinding with Shamir threshold `R >= t_0 * 2^{k_0} + 16`
/// - Hidden committed `final_accumulator` (ZERO plaintext `final_accumulator` on the wire)
/// - Inline HyperPlonk Appendix A.3 (`refs/2022-1355.pdf`) degree-3 sumcheck masking on
///   every emitted LogUp-GKR polynomial and ZeroCheck in BOTH main and key-switch stages,
///   authenticated by Shamir-safe ZK-WHIR (`pcs::whir::prove_zk`) with per-round PoW and Strong Fiat-Shamir.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GkrZkProof<F: Field, EF: Field, S, B, M> {
    /// Fresh 512-bit (`2 × 32 B`) blinding salt binding this ZK proof session
    /// (matches `SHAKE256-512` capacity `c = 512` for >=128-bit post-quantum QRPM adaptive ZK
    /// under `refs/2026-146.pdf` Theorems 11 & 15 while fitting in a single 1088-bit rate block).
    pub zk_salt: [[u8; 32]; 2],
    /// Expected profile identifier.
    pub(super) profile_id: Digest512,
    /// Protocol-14 Full-Transcript HVZK (`z_IP = 0`) payload:
    /// - Single deferred blinded Role-0 LiftWHIR opening (`lift_vars = 3`, 186 physical rows)
    /// - Hidden Role-2 ZK-WHIR commitment to `final_accumulator` (0 plaintext elements)
    /// - Single deferred blinded Role-2 WHIR opening in key-switch
    /// - OTP-blinded Committed-RHS LogUp-GKR & OTP-blinded ZeroChecks (ZERO plaintext evals!)
    /// - Single 4-root batched Aux ZK-WHIR proof authenticating all masks, mults, and terminal gates.
    pub(super) payload: DeferredGkrZkPayload<
        F,
        Digest512,
        crate::packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, Digest512>,
        crate::packed_key_switch::canonical::protocol::gkr::DeferredHiddenHvzkProof<F, EF, Digest512, M>,
        M,
        crate::packed_relation::HvzkDeferredRelationProof<F>,
        crate::packed_monomial::canonical::VirtualHvzkDeferredProof<F>,
        crate::zk_aux::AuxBatchProof<F, EF, Digest512>,
    >,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

/// Prove every native PBS stage in Protocol-14 ZK mode (`PROTOCOL_VERSION_GKR_ZK = 14`)
/// with an explicit 512-bit hash backend `H` (`Shake256Hash`, `Blake3Hash`, or `Sha512`).
pub fn prove_gkr_zk_with_hash_statistics<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let mut zk_salt = [[0u8; 32]; 2];
    rng.fill_bytes(&mut zk_salt[0]);
    rng.fill_bytes(&mut zk_salt[1]);

    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    transcript.append_message(b"HasteBoots Protocol-14 TrueZK salt v4", &zk_salt);
    let payload = super::prove_deferred_gkr_zk_hidden_inner::<F, EF, H, P, R>(
        &parameters(bundle),
        &setup.inner,
        s,
        trace,
        rng,
        stats,
        Some(transcript),
    )?;

    Ok(GkrZkProof {
        zk_salt,
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Low-memory consuming variant of `prove_gkr_zk_with_hash_statistics`: extracts witness tables
/// and immediately drops the `PBSTrace` (~1.02 GiB) before committing Role-0 codewords.
pub fn prove_gkr_zk_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    s: &Statement<'_, F>,
    trace: PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let mut zk_salt = [[0u8; 32]; 2];
    rng.fill_bytes(&mut zk_salt[0]);
    rng.fill_bytes(&mut zk_salt[1]);

    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let t_ext = std::time::Instant::now();
    let prepared = super::prepare_witness(&expected.config, pp.coefficients.width(), &trace)?;
    drop(trace);
    stats.preparation += t_ext.elapsed();

    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    transcript.append_message(b"HasteBoots Protocol-14 TrueZK salt v4", &zk_salt);
    let payload = super::prove_deferred_gkr_zk_hidden_prepared::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        s,
        prepared,
        rng,
        stats,
        Some(transcript),
    )?;

    Ok(GkrZkProof {
        zk_salt,
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Prove Protocol-14 ZK PBS using the default **`SHAKE256-512`** sponge hash (`refs/2026-128.pdf`).
pub fn prove_gkr_zk_with_statistics<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, Shake256Hash>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Shake256Hash>,
    R: Rng + CryptoRng,
{
    prove_gkr_zk_with_hash_statistics::<F, EF, Shake256Hash, P, R>(
        bundle, setup, s, trace, rng, stats,
    )
}

/// Prove Protocol-14 ZK PBS using **`BLAKE3-512`** XOF.
pub fn prove_gkr_zk_blake3_with_statistics<F, EF, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, Blake3Hash>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Blake3Hash>,
    R: Rng + CryptoRng,
{
    prove_gkr_zk_with_hash_statistics::<F, EF, Blake3Hash, P, R>(
        bundle, setup, s, trace, rng, stats,
    )
}

/// Verify a Protocol-14 ZK PBS proof (`PROTOCOL_VERSION_GKR_ZK = 14`) with explicit hash `H`.
pub fn verify_gkr_zk_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    transcript.append_message(b"HasteBoots Protocol-14 TrueZK salt v4", &proof.zk_salt);
    super::verify_deferred_gkr_zk_hidden_inner::<F, EF, H, P>(
        &parameters(bundle),
        &setup.inner,
        s,
        &proof.payload,
        Some(transcript),
    )
}

/// Verify a Protocol-14 ZK PBS proof using default **`SHAKE256-512`**.
pub fn verify_gkr_zk<F, EF, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Shake256Hash>,
{
    verify_gkr_zk_with_hash::<F, EF, Shake256Hash, P>(bundle, setup, s, proof)
}

/// Verify a Protocol-14 ZK PBS proof using **`BLAKE3-512`** XOF.
pub fn verify_gkr_zk_blake3<F, EF, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup,
    s: &Statement<'_, F>,
    proof: &GkrZkProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    P: CanonicalPcs<F, Blake3Hash>,
{
    verify_gkr_zk_with_hash::<F, EF, Blake3Hash, P>(bundle, setup, s, proof)
}

/// Complete Virtual-CMux + Virtual-Input PBS wire version (`Protocol-16`).
pub use super::PROTOCOL_VERSION_GKR_VIRTUAL;

/// Complete `Protocol-16` Virtual-CMux + Virtual-Input TFHE PBS proof:
/// - Eliminates 5 algebraically redundant Role-0 witness tables (`180 -> 132` committed physical rows)
/// - Eliminates Role-2's `input` commitment (`27 -> 26` Role-2 witness tables)
/// - Eliminates BOTH `packed_linear` subproofs and reuses Hadamard digit NTTs inside Monomial
/// - Generic over `O` (`Digest512` by default for PQ QROM, or `Digest256` for classical-ROM).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirtualGkrProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub(super) profile_id: Digest512,
    pub(super) payload: super::VirtualGkrPayload<F, EF, O, M>,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

/// Prove a single TFHE PBS gate using `Protocol-16` (`Virtual-CMux`) with any hash backend `H`.
pub fn prove_v16_with_hash_statistics<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    s: &Statement<'_, F>,
    trace: &PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<VirtualGkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof, H::Output>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let t_ext = std::time::Instant::now();
    let prepared =
        super::prepare_virtual_witness(&expected.config, pp.coefficients.width(), trace)?;
    stats.preparation += t_ext.elapsed();
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_virtual_gkr_prepared::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        s,
        prepared,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(VirtualGkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Low-memory consuming `Protocol-16` (`Virtual-CMux`) prover: extracts ONLY the independent
/// witness tables (`-80 MiB` extraction overhead) and immediately drops `PBSTrace` (~1.02 GiB)
/// before committing Role-0 codewords.
pub fn prove_v16_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    s: &Statement<'_, F>,
    trace: PBSTrace<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<VirtualGkrProof<F, EF, P::SingleProof, P::BatchProof, P::MultiRootProof, H::Output>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let t_ext = std::time::Instant::now();
    let prepared =
        super::prepare_virtual_witness(&expected.config, pp.coefficients.width(), &trace)?;
    drop(trace);
    stats.preparation += t_ext.elapsed();
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_virtual_gkr_prepared::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        s,
        prepared,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(VirtualGkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Verify a `Protocol-16` (`Virtual-CMux`) complete TFHE PBS proof with explicit hash `H`.
pub fn verify_v16_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    s: &Statement<'_, F>,
    proof: &VirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    super::verify_virtual_gkr_inner::<F, EF, H, P>(
        &parameters(bundle),
        &setup.inner,
        s,
        &proof.payload,
        Some(transcript),
    )
}

/// Complete Fused `K`-Gate Shared-Key `Protocol-16` TFHE PBS proof:
/// - Virtual-CMux + Virtual-Input (`20 * K` Role-0 witness tables = `132 * K` physical rows; `26 * K` Role-2 tables)
/// - Cross-Gate Fused Role-0 `(21 + ceil(log2(K)))`-layer & Role-2 `(11 + ceil(log2(K)))`-layer Multiplicative-GKR
/// - 3-Challenge Shared-Key Folded Hadamard & Role-2 Product (`<= 3` ZeroChecks instead of `K`)
/// - Generic over `O` (`Digest512` by default for PQ QROM, or `Digest256` for classical-ROM).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchedVirtualGkrProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub(super) profile_id: Digest512,
    pub(super) payload: super::BatchedVirtualGkrPayload<F, EF, O, M>,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

/// Low-memory consuming prover for `K` fused `Protocol-16` TFHE PBS gates sharing ONE preprocessed key setup.
pub fn prove_batch_v16_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[Statement<'_, F>],
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    BatchedVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use rayon::prelude::*;
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    if statements.is_empty() || statements.len() != traces.len() {
        return Err(error("batched v16 PBS statement/trace count mismatch"));
    }
    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let width = pp.coefficients.width();
    let t_ext = std::time::Instant::now();
    let prepared_gates: Vec<_> = traces
        .into_par_iter()
        .map(|trace| super::prepare_virtual_witness(&expected.config, width, &trace))
        .collect::<Result<Vec<_>, _>>()?;
    stats.preparation += t_ext.elapsed();

    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_batch_virtual_gkr_prepared::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        statements,
        prepared_gates,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(BatchedVirtualGkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Verify a `K`-gate Fused Shared-Key `Protocol-16` TFHE PBS proof with explicit hash `H`.
pub fn verify_batch_v16_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[Statement<'_, F>],
    proof: &BatchedVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    super::verify_batch_virtual_gkr_inner::<F, EF, H, P>(
        &parameters(bundle),
        &setup.inner,
        statements,
        &proof.payload,
        Some(transcript),
    )
}

/// Complete unified `K >= 1` gate `Protocol-17` TFHE PBS proof:
/// - Prefix-Sum Virtual Accumulator `gt(ι_s, i')` (Auditorus §5.3.2): ZERO `ac[0]` commitment
///   (`19 * K` Role-0 witness tables = `60 * K` physical rows at `lift_vars = 3`), ZERO `VirtualCmuxProof`
/// - Cross-Gate Fused Monomial ZeroCheck + Shared Final-Acc Sum Check: CONSTANT 7 Role-0 `BatchFold`
///   stages for ANY `K >= 1` (collapsing `82 -> 7` stages at `K = 16`!)
/// - Cross-Gate Fused Role-0/Role-2 Multiplicative-GKR + 3/6-Challenge Shared-Key Folding.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrefixVirtualGkrProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub(super) profile_id: Digest512,
    pub(super) payload: super::PrefixVirtualGkrPayload<F, EF, O, M>,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

/// Low-memory consuming prover for `K >= 1` fused `Protocol-17` TFHE PBS gates (handles both
/// Single-PBS `K = 1` and Fused Multi-PBS `K >= 2`).
pub fn prove_v17_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[Statement<'_, F>],
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrefixVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let cfg = &setup.inner.verifier().config;
    let gen_stmts: Vec<_> = statements
        .iter()
        .map(|s| super::GeneralPbsStatement::from_nand(cfg, s))
        .collect::<Result<Vec<_>, _>>()?;
    prove_v17_general_with_hash_consuming::<F, EF, H, P, R>(
        bundle, setup, &gen_stmts, traces, rng, stats,
    )
}

/// Prove `K >= 1` general-LUT TFHE PBS gates with **Protocol-17** and explicit hash `H`.
pub fn prove_v17_general_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[super::GeneralPbsStatement<F>],
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrefixVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    use rayon::prelude::*;
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    if statements.is_empty() || statements.len() != traces.len() {
        return Err(error("v17 PBS statement/trace count mismatch"));
    }
    let pp = parameters(bundle);
    let expected = setup.inner.verifier();
    let width = pp.coefficients.width();
    let t_ext = std::time::Instant::now();
    let prepared_gates: Vec<_> = traces
        .into_par_iter()
        .map(|trace| super::prepare_prefix_witness(&expected.config, width, &trace))
        .collect::<Result<Vec<_>, _>>()?;
    stats.preparation += t_ext.elapsed();

    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_prefix_virtual_gkr_prepared::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        statements,
        prepared_gates,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(PrefixVirtualGkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Verify a `K >= 1` gate general-LUT `Protocol-17` TFHE PBS proof with explicit hash `H`.
pub fn verify_v17_general_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[super::GeneralPbsStatement<F>],
    proof: &PrefixVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    super::verify_prefix_virtual_gkr_inner::<F, EF, H, P>(
        &parameters(bundle),
        &setup.inner,
        statements,
        &proof.payload,
        Some(transcript),
    )
}

/// Verify a `K >= 1` gate `Protocol-17` TFHE PBS proof with explicit hash `H`.
pub fn verify_v17_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[Statement<'_, F>],
    proof: &PrefixVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let cfg = &setup.inner.config;
    let gen_stmts: Vec<_> = statements
        .iter()
        .map(|s| super::GeneralPbsStatement::from_nand(cfg, s))
        .collect::<Result<Vec<_>, _>>()?;
    verify_v17_general_with_hash::<F, EF, H, P>(bundle, setup, &gen_stmts, proof)
}

/// Wire reference inside a dependent multi-gate TFHE NAND DAG (`WiredProgram`, inspired by
/// Auditorus §1.2/§5.2): either a public program input ciphertext or an earlier gate's output.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireRef {
    ProgramInput(usize),
    GateOutput(usize),
}

/// Public dependent TFHE NAND program specification: maps public program input ciphertexts
/// through `K` causally wired NAND gates (`prev < g`) to public program output ciphertexts.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WiredProgram<F> {
    pub inputs: Vec<(Vec<F>, F)>,
    pub gates: Vec<(WireRef, WireRef)>,
    pub output_gates: Vec<usize>,
    pub outputs: Vec<(Vec<F>, F)>,
}

/// Complete proof for a dependent `K`-gate `WiredProgram` under `Protocol-17`:
/// binds every intermediate gate's output ciphertext to all downstream gate inputs and authenticates
/// the entire DAG in ONE fused `Protocol-17` proof opening the evaluation key ONCE!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WiredPrefixVirtualGkrProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    /// Output ciphertexts `(a, b)` for all `K` gates in topological order (checked against
    /// `program.outputs` at `program.output_gates` and wired into downstream gate inputs).
    pub gate_outputs: Vec<(Vec<F>, F)>,
    /// Single fused `Protocol-17` proof over all `K` causally wired gates.
    pub v17_proof: PrefixVirtualGkrProof<F, EF, S, B, M, O>,
}

fn validate_and_resolve_wired_statements<'a, F: Field>(
    program: &'a WiredProgram<F>,
    gate_outputs: &'a [(Vec<F>, F)],
    lwe: usize,
) -> Result<Vec<Statement<'a, F>>, Error> {
    let k = program.gates.len();
    if k == 0
        || gate_outputs.len() != k
        || program.output_gates.len() != program.outputs.len()
        || program.inputs.iter().any(|(a, _)| a.len() != lwe)
        || gate_outputs.iter().any(|(a, _)| a.len() != lwe)
        || program.outputs.iter().any(|(a, _)| a.len() != lwe)
    {
        return Err(error("wired program or gate_outputs dimension mismatch"));
    }
    for (&og, expected_out) in program.output_gates.iter().zip(&program.outputs) {
        if og >= k || gate_outputs[og] != *expected_out {
            return Err(error("wired program public output mismatch"));
        }
    }
    let resolve = |w: WireRef, cur_g: usize| -> Result<&'a (Vec<F>, F), Error> {
        match w {
            WireRef::ProgramInput(i) => program
                .inputs
                .get(i)
                .ok_or_else(|| error("wired input index out of bounds")),
            WireRef::GateOutput(prev) => {
                if prev >= cur_g {
                    return Err(error("wired gate DAG cycle or forward reference"));
                }
                Ok(&gate_outputs[prev])
            }
        }
    };
    let mut stmts = Vec::with_capacity(k);
    for (g, &(wl, wr)) in program.gates.iter().enumerate() {
        let left = resolve(wl, g)?;
        let right = resolve(wr, g)?;
        let out = &gate_outputs[g];
        stmts.push(Statement {
            left_a: &left.0,
            left_b: left.1,
            right_a: &right.0,
            right_b: right.1,
            output_a: &out.0,
            output_b: out.1,
        });
    }
    Ok(stmts)
}

/// Prove a dependent `K`-gate TFHE NAND DAG (`WiredProgram`) with ONE fused `Protocol-17` proof.
pub fn prove_wired_v17_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    program: &WiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    WiredPrefixVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let lwe = setup.inner.verifier().config.lwe;
    let stmts = validate_and_resolve_wired_statements(program, &gate_outputs, lwe)?;
    let v17_proof = prove_v17_with_hash_consuming::<F, EF, H, P, R>(
        bundle, setup, &stmts, traces, rng, stats,
    )?;
    Ok(WiredPrefixVirtualGkrProof {
        gate_outputs,
        v17_proof,
    })
}

/// Verify a dependent `K`-gate TFHE NAND DAG (`WiredProgram`) proof under `Protocol-17`.
pub fn verify_wired_v17_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    program: &WiredProgram<F>,
    proof: &WiredPrefixVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let lwe = setup.inner.config.lwe;
    let stmts = validate_and_resolve_wired_statements(program, &proof.gate_outputs, lwe)?;
    verify_v17_with_hash::<F, EF, H, P>(bundle, setup, &stmts, &proof.v17_proof)
}

/// Complete **Protocol-18 Hypercube-Stacked** proof (`CONSTANT` 19 Role-0 witness tables / 60 rows,
/// general-LUT support, optional `--zk` VEIL + HyperPlonk masking).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HypercubeVirtualGkrProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub profile_id: Digest512,
    pub payload: super::HypercubeVirtualGkrPayload<F, EF, O, M>,
    #[serde(skip)]
    _marker: std::marker::PhantomData<(S, B)>,
}

pub use super::StreamingV18Witness;

/// Construct a zero-copy streaming witness builder for **Protocol-18** (`K >= 1` gates).
/// Calling `.push_trace(trace)` immediately writes each gate into the `2*d + 1` stacked buffers
/// and drops `PBSTrace`, keeping peak RAM independent of `K` traces!
pub fn new_v18_streaming_builder<F, P, H>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    num_gates: usize,
) -> Result<StreamingV18Witness<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    let pp = parameters(bundle);
    let cfg = setup.inner.verifier().config.clone();
    StreamingV18Witness::new(cfg, pp.coefficients.num_vars(), pp.coefficients.width(), num_gates)
}

/// Prove `K >= 1` general-LUT TFHE PBS gates from a pre-populated `StreamingV18Witness`.
pub fn prove_v18_general_from_streamed<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[super::GeneralPbsStatement<F>],
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    HypercubeVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical prover profile or hash suite mismatch"));
    }
    let pp = parameters(bundle);
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    let payload = super::prove_hypercube_v18_streamed::<F, EF, H, P, R>(
        &pp,
        &setup.inner,
        statements,
        streamed,
        rng,
        stats,
        Some(transcript),
    )?;
    Ok(HypercubeVirtualGkrProof {
        profile_id: id,
        payload,
        _marker: std::marker::PhantomData,
    })
}

/// Prove `K >= 1` standard NAND TFHE PBS gates from a pre-populated `StreamingV18Witness`.
pub fn prove_v18_from_streamed<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[Statement<'_, F>],
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    HypercubeVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let cfg = &setup.inner.verifier().config;
    let gen_stmts: Vec<_> = statements
        .iter()
        .map(|s| super::GeneralPbsStatement::from_nand(cfg, s))
        .collect::<Result<Vec<_>, _>>()?;
    prove_v18_general_from_streamed::<F, EF, H, P, R>(
        bundle, setup, &gen_stmts, streamed, rng, stats,
    )
}

/// Prove `K >= 1` general-LUT TFHE PBS gates with **Protocol-18** and explicit hash `H`.
pub fn prove_v18_general_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[super::GeneralPbsStatement<F>],
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    HypercubeVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let mut builder = new_v18_streaming_builder(bundle, setup, traces.len())?;
    for tr in traces {
        builder.push_trace(tr)?;
    }
    prove_v18_general_from_streamed::<F, EF, H, P, R>(
        bundle, setup, statements, builder, rng, stats,
    )
}

/// Verify `K >= 1` general-LUT TFHE PBS gates under **Protocol-18** with explicit hash `H`.
pub fn verify_v18_general_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[super::GeneralPbsStatement<F>],
    proof: &HypercubeVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id || id != proof.profile_id || setup.hash_suite != H::SUITE_ID {
        return Err(error("classical verifier profile or hash suite mismatch"));
    }
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    super::verify_hypercube_v18_inner::<F, EF, H, P>(
        &parameters(bundle),
        &setup.inner,
        statements,
        &proof.payload,
        Some(transcript),
    )
}

/// Prove `K >= 1` standard NAND TFHE PBS gates with **Protocol-18** (`--v18`).
pub fn prove_v18_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    statements: &[Statement<'_, F>],
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    HypercubeVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let cfg = &setup.inner.verifier().config;
    let gen_stmts: Vec<_> = statements
        .iter()
        .map(|s| super::GeneralPbsStatement::from_nand(cfg, s))
        .collect::<Result<Vec<_>, _>>()?;
    prove_v18_general_with_hash_consuming::<F, EF, H, P, R>(
        bundle, setup, &gen_stmts, traces, rng, stats,
    )
}

/// Verify `K >= 1` standard NAND TFHE PBS gates under **Protocol-18** (`--v18`).
pub fn verify_v18_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    statements: &[Statement<'_, F>],
    proof: &HypercubeVirtualGkrProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    let cfg = &setup.inner.config;
    let gen_stmts: Vec<_> = statements
        .iter()
        .map(|s| super::GeneralPbsStatement::from_nand(cfg, s))
        .collect::<Result<Vec<_>, _>>()?;
    verify_v18_general_with_hash::<F, EF, H, P>(bundle, setup, &gen_stmts, proof)
}

/// One affine-combined general-LUT gate inside a `GeneralWiredProgram` DAG:
/// `ct_in = (0, offset_b) + sum_{(coeff, wire)} coeff * wire`, followed by PBS with public `lut`.
/// Supports NAND, AND, OR, NOR, XOR, XNOR, NOT, MAJORITY, and arbitrary custom TFHE LUTs!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GeneralWiredGate<F> {
    pub linear_inputs: Vec<(F, WireRef)>,
    pub offset_b: F,
    pub lut: Vec<F>,
}

/// General dependent multi-gate TFHE PBS circuit DAG with arbitrary public LUTs & affine wiring.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GeneralWiredProgram<F> {
    pub inputs: Vec<(Vec<F>, F)>,
    pub gates: Vec<GeneralWiredGate<F>>,
    pub output_gates: Vec<usize>,
    pub outputs: Vec<(Vec<F>, F)>,
}

/// Complete **Protocol-17** proof for a `GeneralWiredProgram` (arbitrary public LUTs + affine DAG).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GeneralWiredPrefixProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub gate_outputs: Vec<(Vec<F>, F)>,
    pub v17_proof: PrefixVirtualGkrProof<F, EF, S, B, M, O>,
}

/// Prove a dependent `GeneralWiredProgram` (arbitrary public LUTs + affine DAG) under **Protocol-17**.
pub fn prove_general_wired_v17_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    program: &GeneralWiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    GeneralWiredPrefixProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let cfg = &setup.inner.verifier().config;
    let stmts =
        validate_and_resolve_general_wired_statements(program, &gate_outputs, cfg.lwe, cfg.n)?;
    let v17_proof = prove_v17_general_with_hash_consuming::<F, EF, H, P, R>(
        bundle, setup, &stmts, traces, rng, stats,
    )?;
    Ok(GeneralWiredPrefixProof {
        gate_outputs,
        v17_proof,
    })
}

/// Verify a dependent `GeneralWiredProgram` proof under **Protocol-17**.
pub fn verify_general_wired_v17_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    program: &GeneralWiredProgram<F>,
    proof: &GeneralWiredPrefixProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let cfg = &setup.inner.config;
    let stmts =
        validate_and_resolve_general_wired_statements(program, &proof.gate_outputs, cfg.lwe, cfg.n)?;
    verify_v17_general_with_hash::<F, EF, H, P>(bundle, setup, &stmts, &proof.v17_proof)
}

/// Complete **Protocol-18** proof for a `GeneralWiredProgram` (arbitrary public LUTs + affine DAG).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GeneralWiredHypercubeProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub gate_outputs: Vec<(Vec<F>, F)>,
    pub v18_proof: HypercubeVirtualGkrProof<F, EF, S, B, M, O>,
}

fn validate_and_resolve_general_wired_statements<F: Field>(
    program: &GeneralWiredProgram<F>,
    gate_outputs: &[(Vec<F>, F)],
    lwe: usize,
    n: usize,
) -> Result<Vec<super::GeneralPbsStatement<F>>, Error> {
    let k = program.gates.len();
    if k == 0
        || gate_outputs.len() != k
        || program.output_gates.len() != program.outputs.len()
        || program.inputs.iter().any(|(a, _)| a.len() != lwe)
        || gate_outputs.iter().any(|(a, _)| a.len() != lwe)
        || program.outputs.iter().any(|(a, _)| a.len() != lwe)
    {
        return Err(error("general wired program dimension mismatch"));
    }
    for (&og, expected_out) in program.output_gates.iter().zip(&program.outputs) {
        if og >= k || gate_outputs[og] != *expected_out {
            return Err(error("general wired program public output mismatch"));
        }
    }
    let resolve = |w: WireRef, cur_g: usize| -> Result<&(Vec<F>, F), Error> {
        match w {
            WireRef::ProgramInput(i) => program
                .inputs
                .get(i)
                .ok_or_else(|| error("general wired input index out of bounds")),
            WireRef::GateOutput(prev) => {
                if prev >= cur_g {
                    return Err(error("general wired gate DAG cycle or forward reference"));
                }
                Ok(&gate_outputs[prev])
            }
        }
    };
    let mut stmts = Vec::with_capacity(k);
    for (g, gate) in program.gates.iter().enumerate() {
        if gate.lut.len() != n {
            return Err(error("general wired gate LUT length mismatch"));
        }
        let mut input_a = vec![F::zero(); lwe];
        let mut input_b = gate.offset_b;
        for &(coeff, wref) in &gate.linear_inputs {
            let wire = resolve(wref, g)?;
            for (dst, &src) in input_a.iter_mut().zip(&wire.0) {
                *dst += coeff * src;
            }
            input_b += coeff * wire.1;
        }
        stmts.push(super::GeneralPbsStatement {
            input_a,
            input_b,
            lut: gate.lut.clone(),
            output_a: gate_outputs[g].0.clone(),
            output_b: gate_outputs[g].1,
        });
    }
    Ok(stmts)
}

/// Compact **Protocol-18** proof for a `GeneralWiredProgram` (arbitrary public LUTs + affine DAG):
/// omits `program.output_gates` from `internal_gate_outputs` (saving `5.7 KiB` per public output
/// gate) and supports zero-copy `StreamingV18Witness` proving for `K = 64..256` DAGs!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompactWiredHypercubeProof<F: Field, EF: Field, S, B, M, O = Digest512> {
    /// Intermediate gate output ciphertexts for non-output gates `g ∉ program.output_gates`,
    /// in ascending topological gate order.
    pub internal_gate_outputs: Vec<(Vec<F>, F)>,
    pub v18_proof: HypercubeVirtualGkrProof<F, EF, S, B, M, O>,
}

fn reconstruct_full_gate_outputs<F: Field>(
    program: &GeneralWiredProgram<F>,
    internal_gate_outputs: &[(Vec<F>, F)],
) -> Result<Vec<(Vec<F>, F)>, Error> {
    let k = program.gates.len();
    if k == 0 || program.output_gates.len() != program.outputs.len() {
        return Err(error("compact wired program dimension mismatch"));
    }
    let mut output_slot: Vec<Option<usize>> = vec![None; k];
    for (idx, &og) in program.output_gates.iter().enumerate() {
        if og >= k {
            return Err(error("compact wired output gate index out of bounds"));
        }
        if let Some(prev_idx) = output_slot[og] {
            if program.outputs[prev_idx] != program.outputs[idx] {
                return Err(error("compact wired duplicate output gate mismatch"));
            }
        } else {
            output_slot[og] = Some(idx);
        }
    }
    let expected_internal = output_slot.iter().filter(|s| s.is_none()).count();
    if internal_gate_outputs.len() != expected_internal {
        return Err(error("compact wired internal_gate_outputs length mismatch"));
    }
    let mut full = Vec::with_capacity(k);
    let mut int_iter = internal_gate_outputs.iter();
    for slot in output_slot {
        match slot {
            Some(out_idx) => full.push(program.outputs[out_idx].clone()),
            None => full.push(int_iter.next().unwrap().clone()),
        }
    }
    Ok(full)
}

/// Prove a dependent `GeneralWiredProgram` from a zero-copy `StreamingV18Witness`, avoiding
/// materializing all `K` `PBSTrace`s in RAM (`K = 64..256` wired DAGs inside 62 GiB RAM!).
pub fn prove_general_wired_v18_from_streamed<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    program: &GeneralWiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    GeneralWiredHypercubeProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let cfg = &setup.inner.verifier().config;
    let stmts =
        validate_and_resolve_general_wired_statements(program, &gate_outputs, cfg.lwe, cfg.n)?;
    let v18_proof = prove_v18_general_from_streamed::<F, EF, H, P, R>(
        bundle, setup, &stmts, streamed, rng, stats,
    )?;
    Ok(GeneralWiredHypercubeProof {
        gate_outputs,
        v18_proof,
    })
}

/// Prove a dependent `GeneralWiredProgram` from a zero-copy `StreamingV18Witness` into a
/// `CompactWiredHypercubeProof` (deduplicating public `program.outputs` from `gate_outputs`).
pub fn prove_general_wired_v18_compact_from_streamed<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    program: &GeneralWiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    CompactWiredHypercubeProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let cfg = &setup.inner.verifier().config;
    let stmts =
        validate_and_resolve_general_wired_statements(program, &gate_outputs, cfg.lwe, cfg.n)?;
    let mut is_public_output = vec![false; program.gates.len()];
    for &og in &program.output_gates {
        is_public_output[og] = true;
    }
    let internal_gate_outputs: Vec<(Vec<F>, F)> = gate_outputs
        .into_iter()
        .enumerate()
        .filter_map(|(g, ct)| (!is_public_output[g]).then_some(ct))
        .collect();
    let v18_proof = prove_v18_general_from_streamed::<F, EF, H, P, R>(
        bundle, setup, &stmts, streamed, rng, stats,
    )?;
    Ok(CompactWiredHypercubeProof {
        internal_gate_outputs,
        v18_proof,
    })
}

/// Verify a compact `GeneralWiredProgram` proof under **Protocol-18**.
pub fn verify_general_wired_v18_compact_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    program: &GeneralWiredProgram<F>,
    proof: &CompactWiredHypercubeProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    let cfg = &setup.inner.config;
    let full_outputs = reconstruct_full_gate_outputs(program, &proof.internal_gate_outputs)?;
    let stmts =
        validate_and_resolve_general_wired_statements(program, &full_outputs, cfg.lwe, cfg.n)?;
    verify_v18_general_with_hash::<F, EF, H, P>(bundle, setup, &stmts, &proof.v18_proof)
}

/// Prove a dependent `GeneralWiredProgram` (arbitrary public LUTs + affine DAG) under **Protocol-18**.
pub fn prove_general_wired_v18_with_hash_consuming<F, EF, H, P, R>(
    bundle: &ProfileParameters<P>,
    setup: &ProverSetup<F, P, H>,
    program: &GeneralWiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    GeneralWiredHypercubeProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
    R: Rng + CryptoRng,
{
    let mut builder = new_v18_streaming_builder(bundle, setup, traces.len())?;
    for tr in traces {
        builder.push_trace(tr)?;
    }
    prove_general_wired_v18_from_streamed::<F, EF, H, P, R>(
        bundle, setup, program, gate_outputs, builder, rng, stats,
    )
}

/// Verify a dependent `GeneralWiredProgram` proof under **Protocol-18**.
pub fn verify_general_wired_v18_with_hash<F, EF, H, P>(
    bundle: &ProfileParameters<P>,
    setup: &VerifierSetup<H::Output>,
    program: &GeneralWiredProgram<F>,
    proof: &GeneralWiredHypercubeProof<
        F,
        EF,
        P::SingleProof,
        P::BatchProof,
        P::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H> + Sized,
{
    let cfg = &setup.inner.config;
    let stmts =
        validate_and_resolve_general_wired_statements(program, &proof.gate_outputs, cfg.lwe, cfg.n)?;
    verify_v18_general_with_hash::<F, EF, H, P>(bundle, setup, &stmts, &proof.v18_proof)
}

/// Wave-11 Server-Private Plaintext-Input ZKP exports.
pub use super::private_plaintext::{
    PrivatePlaintextGate, PrivatePlaintextSelectorProof, PrivatePlaintextV18Proof,
    ServerPlaintextCommitment, preprocess_server_plaintexts,
    prove_v18_private_plaintext_zk_consuming, prove_v18_private_plaintext_zk_from_streamed,
    verify_v18_private_plaintext_zk,
};

/// Wave-11 True Zero-Wire `--wired` DAG exports (`0` internal gate outputs!).
pub use super::zero_wire::{
    ZeroWireWiredV18Proof, ZeroWireZkMaskProof, prove_general_wired_v18_zero_wire_consuming,
    prove_general_wired_v18_zero_wire_from_streamed, verify_general_wired_v18_zero_wire_with_hash,
};

/// Wave-12 Composed Zero-Wire DAG with Server-Private Primary Inputs & Private Gate Kinds (LUTs).
pub use super::private_circuit::{
    GateLutSpec, PrivateCircuitGate, PrivateCircuitZeroWireProgram, PrivateCircuitZeroWireV18Proof,
    ServerPrivateCircuitCommitment, ServerPrivateCircuitWitness,
    preprocess_server_private_circuit_inputs, prove_private_circuit_v18_zero_wire_consuming,
    prove_private_circuit_v18_zero_wire_from_streamed, verify_private_circuit_v18_zero_wire_with_hash,
};

/// Wave-13 Zero-Wire DAG with Arbitrary Server-Private LUT Polynomial Entries.
pub use super::private_lut::{
    PrivateLutBilinearProof, PrivateLutGate, PrivateLutZeroWireProgram, PrivateLutZeroWireV18Proof,
    ServerPrivateLutCommitment, ServerPrivateLutWitness, preprocess_server_private_luts,
    prove_private_lut_v18_zero_wire_consuming, prove_private_lut_v18_zero_wire_from_streamed,
    verify_private_lut_v18_zero_wire_with_hash,
};

/// Wave-13 Self-Describing Versioned Proof Envelope & Chunked Streaming Trace Helper.
pub use super::envelope::{
    PROOF_ENVELOPE_MAGIC, PROOF_ENVELOPE_VERSION, ProofEnvelopeHeader, ProofMode,
    SecurityProfileTag, VersionedProofEnvelope, inspect_envelope_v18, stream_chunked_pbs_traces,
    verify_envelope_v18_with_hash,
};

impl<F: Field, EF: Field, S, B, M, O> HypercubeVirtualGkrProof<F, EF, S, B, M, O> {
    pub(super) fn from_parts(
        profile_id: Digest512,
        payload: super::HypercubeVirtualGkrPayload<F, EF, O, M>,
    ) -> Self {
        Self {
            profile_id,
            payload,
            _marker: std::marker::PhantomData,
        }
    }
    pub(super) fn inner_ref(&self) -> &super::HypercubeVirtualGkrPayload<F, EF, O, M> {
        &self.payload
    }
    pub(super) fn profile_id(&self) -> Digest512 {
        self.profile_id
    }
}

/// Optional measured verifier oracle interfaces; excluded from default builds.
#[cfg(feature = "transcript-audit")]
pub mod oracle_audit;
