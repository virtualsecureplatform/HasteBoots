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
/// Defaults to `Sha512` for legacy Protocol-12; Protocol-13/14 default to `Shake256Hash`
/// and also support `Blake3Hash` via `preprocess_gkr_with_hash`.
pub struct ProverSetup<F, P, H = Sha512>
where
    F: NTTField,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    profile_id: Digest512,
    hash_suite: &'static str,
    pub(super) inner: canonical_setup::ProverSetup<F, H, P>,
}

/// Public setup only: no retained source state or private trace.
#[derive(Clone, Debug, Serialize)]
pub struct VerifierSetup {
    profile_id: Digest512,
    hash_suite: &'static str,
    inner: super::super::VerifierSetup<Digest512>,
}

impl<F, P, H> ProverSetup<F, P, H>
where
    F: NTTField + Serialize,
    H: Hash<Output = Digest512> + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    /// Obtain standalone verification material for this exact profile/key pair.
    pub fn verifier(&self) -> VerifierSetup {
        VerifierSetup {
            profile_id: self.profile_id,
            hash_suite: self.hash_suite,
            inner: self.inner.verifier(),
        }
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
/// 512-bit hash backend `H` (`Shake256Hash`, `Blake3Hash`, or `Sha512`).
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
    H: Hash<Output = Digest512> + Send + Sync,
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

/// Optional measured verifier oracle interfaces; excluded from default builds.
#[cfg(feature = "transcript-audit")]
pub mod oracle_audit;
