//! Wave-13 Self-Describing Versioned Proof Envelope (`VersionedProofEnvelope`) and
//! Chunked Streaming `PBSTrace` Ingest Helper (`stream_chunked_pbs_traces`):
//!
//! Packages any Protocol-18/19 proof (`BatchV18`, `ZeroWireDag`, `PrivatePlaintextZk`,
//! `PrivateCircuitZeroWire`, `PrivateLutZeroWire`) with its explicit security metadata
//! (`E_3`/`E_5`, hash suite, `B`, `t0`, `beep_samples`, `zk`, `batchfold`, and strict
//! `pow_bits == 0` enforcement!) while keeping trusted `VerifierSetup` strictly out-of-band
//! (never deserialized from untrusted proof bytes!).
use super::*;
use algebra::{
    AbstractExtensionField, Goldilocks, GoldilocksExtension3 as E3, GoldilocksExtension5 as E5,
    NTTField,
};
use pcs::{
    classical_profile::{Backend, ClassicalProfile, HashSuite, ProfileParameters, Role, Specification},
    matrix_weighted::whir::Parameters as MwWhirParams,
    utils::hash::{Blake3_256Hash, Blake3Hash, Hash, Shake256_256Hash, Shake256Hash},
};
use serde::{Deserialize, Serialize};
use trace::pbs_trace::PBSTrace;

pub const PROOF_ENVELOPE_MAGIC: [u8; 8] = *b"HBV18ENV";
pub const PROOF_ENVELOPE_VERSION: u32 = 13;

/// Supported Protocol-18/19 proof modes inside a self-describing envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofMode {
    BatchV18,
    ZeroWireDag,
    PrivatePlaintextZk,
    PrivateCircuitZeroWire,
    PrivateLutZeroWire,
}

/// Supported Goldilocks extension + hash suite security profiles (`pow_bits = 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityProfileTag {
    ClassicalE3Blake3_256,
    ClassicalE3Shake256_256,
    PostQuantumE5Blake3_512,
    PostQuantumE5Shake256_512,
}

impl SecurityProfileTag {
    pub fn width(self) -> usize {
        match self {
            Self::ClassicalE3Blake3_256 | Self::ClassicalE3Shake256_256 => 4,
            Self::PostQuantumE5Blake3_512 | Self::PostQuantumE5Shake256_512 => 8,
        }
    }

    pub fn hash_suite(self) -> HashSuite {
        match self {
            Self::ClassicalE3Blake3_256 => HashSuite::Blake3_256,
            Self::ClassicalE3Shake256_256 => HashSuite::Shake256_256,
            Self::PostQuantumE5Blake3_512 => HashSuite::Blake3,
            Self::PostQuantumE5Shake256_512 => HashSuite::Shake256,
        }
    }

    pub fn suite_id(self) -> &'static str {
        match self {
            Self::ClassicalE3Blake3_256 => Blake3_256Hash::SUITE_ID,
            Self::ClassicalE3Shake256_256 => Shake256_256Hash::SUITE_ID,
            Self::PostQuantumE5Blake3_512 => Blake3Hash::SUITE_ID,
            Self::PostQuantumE5Shake256_512 => Shake256Hash::SUITE_ID,
        }
    }
}

/// Self-describing header enforcing `pow_bits == 0` and exact protocol parameters.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofEnvelopeHeader {
    pub magic: [u8; 8],
    pub version: u32,
    pub mode: ProofMode,
    pub security: SecurityProfileTag,
    pub n: u32,
    pub lwe: u32,
    pub br_bits: u8,
    pub ks_bits: u8,
    pub num_gates: u32,
    pub blowup: u16,
    pub queries: u16,
    pub beep_samples: u8,
    pub pow_bits: u8,
    pub zk_mode: bool,
    pub batchfold: bool,
}

impl ProofEnvelopeHeader {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        mode: ProofMode,
        security: SecurityProfileTag,
        cfg: &Config,
        num_gates: usize,
        blowup: usize,
        queries: usize,
        beep_samples: usize,
        zk_mode: bool,
        batchfold: bool,
    ) -> Self {
        Self {
            magic: PROOF_ENVELOPE_MAGIC,
            version: PROOF_ENVELOPE_VERSION,
            mode,
            security,
            n: cfg.n as u32,
            lwe: cfg.lwe as u32,
            br_bits: cfg.br_bits as u8,
            ks_bits: cfg.ks_bits as u8,
            num_gates: num_gates as u32,
            blowup: blowup as u16,
            queries: queries as u16,
            beep_samples: beep_samples as u8,
            pow_bits: 0,
            zk_mode,
            batchfold,
        }
    }

    pub fn validate(&self) -> Result<(), Error> {
        if self.magic != PROOF_ENVELOPE_MAGIC {
            return Err(error("invalid HasteBoots proof envelope magic"));
        }
        if self.version != PROOF_ENVELOPE_VERSION {
            return Err(error("unsupported HasteBoots proof envelope version"));
        }
        if self.pow_bits != 0 {
            return Err(error("Protocol-19 strictly enforces pow_bits == 0"));
        }
        if self.num_gates == 0 || !self.n.is_power_of_two() || self.lwe == 0 {
            return Err(error("invalid TFHE PBS parameters in envelope header"));
        }
        if !matches!(self.blowup, 2 | 4 | 8 | 16 | 32) || self.queries == 0 {
            return Err(error("invalid WHIR blowup or query count in envelope header"));
        }
        Ok(())
    }
}

/// Complete self-describing binary proof envelope (trusted `VerifierSetup` stays strictly out-of-band!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VersionedProofEnvelope {
    pub header: ProofEnvelopeHeader,
    pub statement_bytes: Vec<u8>,
    pub proof_bytes: Vec<u8>,
}

impl VersionedProofEnvelope {
    pub fn pack<Stmt: Serialize, P: Serialize>(
        header: ProofEnvelopeHeader,
        statement: &Stmt,
        proof: &P,
    ) -> Result<Self, Error> {
        header.validate()?;
        let cfg = bincode::config::standard();
        Ok(Self {
            header,
            statement_bytes: bincode::serde::encode_to_vec(statement, cfg).map_err(convert)?,
            proof_bytes: bincode::serde::encode_to_vec(proof, cfg).map_err(convert)?,
        })
    }

    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        self.header.validate()?;
        bincode::serde::encode_to_vec(self, bincode::config::standard()).map_err(convert)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let (env, used): (Self, usize) =
            bincode::serde::decode_from_slice(bytes, bincode::config::standard())
                .map_err(convert)?;
        if used != bytes.len() {
            return Err(error("trailing bytes in VersionedProofEnvelope"));
        }
        env.header.validate()?;
        Ok(env)
    }
}

fn rebuild_bundle_from_header<EF>(
    header: &ProofEnvelopeHeader,
) -> Result<ProfileParameters<MwWhirParams<Goldilocks, EF>>, Error>
where
    EF: AbstractExtensionField<Goldilocks> + Serialize,
{
    let cfg = Config::new::<Goldilocks>(
        header.n as usize,
        header.lwe as usize,
        header.br_bits as u32,
        header.ks_bits as u32,
        1,
        1,
    )?;
    let width = header.security.width();
    let dims = cfg.variables(width)?;
    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries: header.queries as usize,
        left_vars: None,
        block_width: None,
    });
    let spec = Specification {
        backend: Backend::Whir,
        roles,
        blowup: header.blowup as usize,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<Goldilocks, EF>(spec)
        .map_err(convert)?
        .with_hash_suite(header.security.hash_suite());
    let mut bundle = if header.zk_mode {
        profile
            .whir_parameters_zk::<Goldilocks, EF>(0)
            .map_err(convert)?
    } else {
        profile
            .whir_parameters::<Goldilocks, EF>()
            .map_err(convert)?
            .with_unit_columns()
            .map_err(convert)?
    };
    if header.batchfold {
        bundle = bundle.with_batchfold().map_err(convert)?;
    }
    if header.beep_samples > 0 {
        bundle = bundle.with_beep(header.beep_samples as usize).map_err(convert)?;
    }
    Ok(bundle)
}

/// Cryptographically verify a self-describing `VersionedProofEnvelope` against a trusted
/// `VerifierSetup<H::Output>` (strictly enforcing `pow_bits == 0` and profile match!).
pub fn verify_envelope_v18_with_hash<EF, H>(
    bytes: &[u8],
    setup: &classical::VerifierSetup<H::Output>,
) -> Result<ProofEnvelopeHeader, Error>
where
    EF: AbstractExtensionField<Goldilocks> + Serialize + for<'de> Deserialize<'de>,
    H: Hash + Send + Sync,
    H::Output: Serialize + for<'de> Deserialize<'de>,
{
    let env = VersionedProofEnvelope::decode(bytes)?;
    if env.header.security.suite_id() != H::SUITE_ID {
        return Err(error("envelope security hash suite mismatch with verifier"));
    }
    let bundle = rebuild_bundle_from_header::<EF>(&env.header)?;
    let bcfg = bincode::config::standard();
    match env.header.mode {
        ProofMode::BatchV18 => {
            let (stmts, used_st): (Vec<GeneralPbsStatement<Goldilocks>>, usize) =
                bincode::serde::decode_from_slice(&env.statement_bytes, bcfg).map_err(convert)?;
            if used_st != env.statement_bytes.len() {
                return Err(error("trailing bytes in envelope statement_bytes"));
            }
            let (proof, used_p): (
                classical::HypercubeVirtualGkrProof<
                    Goldilocks,
                    EF,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<Goldilocks, EF, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&env.proof_bytes, bcfg).map_err(convert)?;
            if used_p != env.proof_bytes.len() {
                return Err(error("trailing bytes in envelope proof_bytes"));
            }
            classical::verify_v18_general_with_hash::<Goldilocks, EF, H, _>(
                &bundle, setup, &stmts, &proof,
            )?;
        }
        ProofMode::ZeroWireDag => {
            let (program, used_st): (classical::GeneralWiredProgram<Goldilocks>, usize) =
                bincode::serde::decode_from_slice(&env.statement_bytes, bcfg).map_err(convert)?;
            if used_st != env.statement_bytes.len() {
                return Err(error("trailing bytes in envelope statement_bytes"));
            }
            let (proof, used_p): (
                classical::ZeroWireWiredV18Proof<
                    Goldilocks,
                    EF,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<Goldilocks, EF, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&env.proof_bytes, bcfg).map_err(convert)?;
            if used_p != env.proof_bytes.len() {
                return Err(error("trailing bytes in envelope proof_bytes"));
            }
            classical::verify_general_wired_v18_zero_wire_with_hash::<Goldilocks, EF, H>(
                &bundle, setup, &program, &proof,
            )?;
        }
        ProofMode::PrivatePlaintextZk => {
            let ((gates, expected_root), used_st): (
                (Vec<classical::PrivatePlaintextGate<Goldilocks>>, Option<H::Output>),
                usize,
            ) = bincode::serde::decode_from_slice(&env.statement_bytes, bcfg).map_err(convert)?;
            if used_st != env.statement_bytes.len() {
                return Err(error("trailing bytes in envelope statement_bytes"));
            }
            let (proof, used_p): (
                classical::PrivatePlaintextV18Proof<
                    Goldilocks,
                    EF,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<Goldilocks, EF, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&env.proof_bytes, bcfg).map_err(convert)?;
            if used_p != env.proof_bytes.len() {
                return Err(error("trailing bytes in envelope proof_bytes"));
            }
            classical::verify_v18_private_plaintext_zk::<Goldilocks, EF, H>(
                &bundle,
                setup,
                &gates,
                expected_root,
                &proof,
            )?;
        }
        ProofMode::PrivateCircuitZeroWire => {
            let ((program, expected_root), used_st): (
                (classical::PrivateCircuitZeroWireProgram<Goldilocks>, Option<H::Output>),
                usize,
            ) = bincode::serde::decode_from_slice(&env.statement_bytes, bcfg).map_err(convert)?;
            if used_st != env.statement_bytes.len() {
                return Err(error("trailing bytes in envelope statement_bytes"));
            }
            let (proof, used_p): (
                classical::PrivateCircuitZeroWireV18Proof<
                    Goldilocks,
                    EF,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<Goldilocks, EF, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&env.proof_bytes, bcfg).map_err(convert)?;
            if used_p != env.proof_bytes.len() {
                return Err(error("trailing bytes in envelope proof_bytes"));
            }
            classical::verify_private_circuit_v18_zero_wire_with_hash::<Goldilocks, EF, H>(
                &bundle,
                setup,
                &program,
                expected_root.as_ref(),
                &proof,
            )?;
        }
        ProofMode::PrivateLutZeroWire => {
            let ((program, exp_prim, exp_lut), used_st): (
                (
                    classical::PrivateLutZeroWireProgram<Goldilocks>,
                    Option<H::Output>,
                    Option<H::Output>,
                ),
                usize,
            ) = bincode::serde::decode_from_slice(&env.statement_bytes, bcfg).map_err(convert)?;
            if used_st != env.statement_bytes.len() {
                return Err(error("trailing bytes in envelope statement_bytes"));
            }
            let (proof, used_p): (
                classical::PrivateLutZeroWireV18Proof<
                    Goldilocks,
                    EF,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::Proof<Goldilocks, EF, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<Goldilocks, EF, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&env.proof_bytes, bcfg).map_err(convert)?;
            if used_p != env.proof_bytes.len() {
                return Err(error("trailing bytes in envelope proof_bytes"));
            }
            classical::verify_private_lut_v18_zero_wire_with_hash::<Goldilocks, EF, H>(
                &bundle,
                setup,
                &program,
                exp_prim.as_ref(),
                exp_lut.as_ref(),
                &proof,
            )?;
        }
    }
    Ok(env.header)
}

/// Inspect and structurally validate a `.hbv18` proof envelope (magic, version, `pow_bits == 0`,
/// valid parameter geometry, and clean payload framing) without requiring a setup key.
pub fn inspect_envelope_v18(bytes: &[u8]) -> Result<ProofEnvelopeHeader, Error> {
    let env = VersionedProofEnvelope::decode(bytes)?;
    match env.header.security {
        SecurityProfileTag::ClassicalE3Blake3_256 | SecurityProfileTag::ClassicalE3Shake256_256 => {
            let _ = rebuild_bundle_from_header::<E3>(&env.header)?;
        }
        SecurityProfileTag::PostQuantumE5Blake3_512 | SecurityProfileTag::PostQuantumE5Shake256_512 => {
            let _ = rebuild_bundle_from_header::<E5>(&env.header)?;
        }
    }
    Ok(env.header)
}

/// Chunked streaming `PBSTrace` ingest helper: generates `num_gates` traces in chunks of
/// `chunk_size` (e.g., `32` or `64`), pushing each chunk directly into `StreamingV18Witness`
/// and immediately freeing the raw `PBSTrace`s so live trace memory stays `O(chunk_size)`!
pub fn stream_chunked_pbs_traces<F, G>(
    builder: &mut StreamingV18Witness<F>,
    num_gates: usize,
    chunk_size: usize,
    mut make_trace: G,
) -> Result<(), Error>
where
    F: NTTField,
    G: FnMut(usize) -> Result<PBSTrace<F>, Error>,
{
    let step = chunk_size.max(1);
    let mut start = 0usize;
    while start < num_gates {
        let end = (start + step).min(num_gates);
        let mut chunk = Vec::with_capacity(end - start);
        for g in start..end {
            chunk.push(make_trace(g)?);
        }
        for tr in chunk {
            builder.push_trace(tr)?;
        }
        start = end;
    }
    Ok(())
}
