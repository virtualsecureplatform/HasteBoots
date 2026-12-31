//! Immutable trusted descriptors, never security assertions supplied by a proof.
use crate::utils::hash::{Blake3Hash, Digest512, Hash, Shake256Hash};
use algebra::{AbstractExtensionField, AsInto, NTTField, PrimeField};
use serde::Serialize;
use sha2::{Digest, Sha512};

/// Merkle / commitment hash suite bound into a trusted profile (`refs/2026-128.pdf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum HashSuite {
    /// Post-quantum indifferentiable sponge FIPS 202 SHAKE256-512 (default 512-bit QROM suite).
    Shake256,
    /// Post-quantum domain-separated tree-hash BLAKE3-512 XOF (opt-in 512-bit high-speed suite).
    Blake3,
    /// Classical-ROM 32-byte FIPS 202 SHAKE256-256 (`c = 512`, `256`-bit output: 50% smaller paths, 2x faster internal nodes).
    Shake256_256,
    /// Classical-ROM 32-byte BLAKE3-256 (`256`-bit output: 50% smaller paths).
    Blake3_256,
    /// Legacy Merkle–Damgård SHA-512 (retained for v10/v11/v12 backwards compatibility).
    Sha512,
}

impl HashSuite {
    /// Stable suite identifier string bound into `ClassicalProfile`.
    pub const fn merkle_suite_id(self) -> &'static str {
        match self {
            Self::Shake256 => "shake256-512-v1",
            Self::Blake3 => "blake3-512-v1",
            Self::Shake256_256 => "shake256-256-v1",
            Self::Blake3_256 => "blake3-256-v1",
            Self::Sha512 => "sha512-v1",
        }
    }
}

/// Canonical PCS family selected by the caller, not by a proof packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Backend {
    /// Matrix-weighted row-code commitment.
    Brakedown,
    /// Ordered-matrix PolyFRIM.
    Polyfrim,
    /// Ordered-matrix bridge to fragmented scalar PipFRI.
    FragmentedPipfri,
    /// The same ordered-matrix PolyFRIM family with canonical hash dictionaries.
    /// Kept distinct so the trusted profile binds the proof encoding.
    PolyfrimDictionary,
    /// Fragmented PipFRI with an unmasked virtual initial word and shared queries.
    FragmentedPipfriVirtual,
    /// Matrix-weighted WHIR PCS (refs/2024-1586.pdf, Construction 5.1 + 5.5).
    Whir,
}

/// One trusted source/helper geometry, in the canonical four-role order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Role {
    /// Logical Boolean cell variables.
    pub num_vars: usize,
    /// Consecutive base-field lanes.
    pub width: usize,
    /// Number of independent sampled positions.
    pub queries: usize,
    /// Brakedown's row split; absent in direct/fragmented protocols.
    pub left_vars: Option<usize>,
    /// Whole-symbol row-code width; absent outside Brakedown.
    pub block_width: Option<usize>,
}

/// Checked inputs to the version-one SHA-512 / framed-SHAKE256 profile.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Specification {
    /// Trusted PCS family.
    pub backend: Backend,
    /// Main source, main helper, final source, final helper.
    pub roles: [Role; 4],
    /// Power-of-two RS domain expansion, at least two.
    pub blowup: usize,
    /// Fragment-variable cap, required only for fragmented PipFRI.
    pub fragment_vars: Option<usize>,
}

/// Validated immutable descriptor. Construction does not qualify 128-bit security.
#[derive(Clone, Debug, Serialize)]
pub struct ClassicalProfile {
    version: u32,
    specification: Specification,
    prime: String,
    extension_degree: usize,
    basis_products: Vec<u128>,
    merkle_suite: &'static str,
    transcript_suite: &'static str,
    pow_bits: usize,
    zk_blinding: bool,
    // The base specification selects the matrix geometry. This extension
    // replaces both WHIR openings and binds the new key and witness codes.
    #[cfg(feature = "projected-pbs")]
    #[serde(skip_serializing_if = "Option::is_none")]
    projection: Option<[Digest512; 2]>,
}

/// Backend parameters constructed from—and kept with—their trusted descriptor.
/// Roles are exposed immutably, preventing accidental descriptor/parameter drift.
pub struct ProfileParameters<P> {
    profile: ClassicalProfile,
    roles: [P; 4],
}
impl<P> ProfileParameters<P> {
    /// Independently expected descriptor for proof framing and setup.
    pub fn profile(&self) -> &ClassicalProfile {
        &self.profile
    }
    /// Main source/helper and final source/helper, in that order.
    pub fn roles(&self) -> &[P; 4] {
        &self.roles
    }
}

const BATCHFOLD_SUITE: &str = "framed-shake256-atomic-columns-v5-experimental-batchfold-1";
const UNIT_COLUMNS_SUITE: &str = "framed-shake256-atomic-columns-v5-unit-columns-1";
const BATCHFOLD_UNIT_COLUMNS_SUITE: &str =
    "framed-shake256-atomic-columns-v5-batchfold-unit-columns-1";
const BEEP_SUITE: &str = "framed-shake256-atomic-columns-v5-beep5-1";
const BEEP_BATCHFOLD_SUITE: &str = "framed-shake256-atomic-columns-v5-beep5-batchfold-1";
const BEEP_UNIT_COLUMNS_SUITE: &str = "framed-shake256-atomic-columns-v5-beep5-unit-columns-1";
const BEEP_BATCHFOLD_UNIT_COLUMNS_SUITE: &str =
    "framed-shake256-atomic-columns-v5-beep5-batchfold-unit-columns-1";

fn combine_v5_suite(has_batchfold: bool, has_unit_cols: bool, has_beep: bool) -> &'static str {
    match (has_beep, has_batchfold, has_unit_cols) {
        (false, false, false) => "framed-shake256-atomic-columns-v5",
        (false, true, false) => BATCHFOLD_SUITE,
        (false, false, true) => UNIT_COLUMNS_SUITE,
        (false, true, true) => BATCHFOLD_UNIT_COLUMNS_SUITE,
        (true, false, false) => BEEP_SUITE,
        (true, true, false) => BEEP_BATCHFOLD_SUITE,
        (true, false, true) => BEEP_UNIT_COLUMNS_SUITE,
        (true, true, true) => BEEP_BATCHFOLD_UNIT_COLUMNS_SUITE,
    }
}

fn parse_v5_suite(suite: &str) -> (bool, bool, bool) {
    match suite {
        BATCHFOLD_SUITE => (true, false, false),
        UNIT_COLUMNS_SUITE => (false, true, false),
        BATCHFOLD_UNIT_COLUMNS_SUITE => (true, true, false),
        BEEP_SUITE => (false, false, true),
        BEEP_BATCHFOLD_SUITE => (true, false, true),
        BEEP_UNIT_COLUMNS_SUITE => (false, true, true),
        BEEP_BATCHFOLD_UNIT_COLUMNS_SUITE => (true, true, true),
        _ => (false, false, false),
    }
}

impl<F, E> ProfileParameters<crate::matrix_weighted::whir::Parameters<F, E>>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
{
    /// Enable sparse degree-2 sumcheck Single-Point Claim Aggregation (`BatchFold`) on BOTH
    /// Role-0 (`LiftWHIR`) and Role-2 (`Plain` WHIR), eliminating all missing `(table, stage)`
    /// cross-evaluations across single-PBS and `K`-gate multi-PBS proofs.
    pub fn with_batchfold(mut self) -> Result<Self, &'static str> {
        if self.profile.version != 5 {
            return Err("BatchFold requires the atomic column profile");
        }
        self.roles[0]
            .enable_batchfold()
            .map_err(|_| "BatchFold requires LiftWHIR")?;
        self.roles[2]
            .enable_any_batchfold()
            .map_err(|_| "Role-2 BatchFold setup failed")?;
        let (_, has_unit_cols, has_beep) = parse_v5_suite(self.profile.transcript_suite);
        self.profile.transcript_suite = combine_v5_suite(true, has_unit_cols, has_beep);
        Ok(self)
    }

    /// Enable width-1 (`k_0 = 0`, `block_size = 1`) Round-0 base-field openings on BOTH
    /// Role-0 (`LiftWHIR`: `[0, 4, 4, 4]`, halving `column_values`) and Role-2 (`Plain` WHIR:
    /// `[0, 3, 2]`, cutting `base_blocks` by 4x). Commutes with `.with_batchfold()` and `.with_beep()`.
    pub fn with_unit_columns(mut self) -> Result<Self, &'static str> {
        if self.profile.version != 5 || self.profile.zk_blinding {
            return Err("unit-column WHIR requires the non-hiding atomic column profile");
        }
        self.roles[0]
            .enable_unit_columns()
            .map_err(|_| "Role-0 unit-column LiftWHIR setup failed")?;
        self.roles[2]
            .enable_unit_columns()
            .map_err(|_| "Role-2 unit-column WHIR setup failed")?;
        let (has_batchfold, _, has_beep) = parse_v5_suite(self.profile.transcript_suite);
        self.profile.transcript_suite = combine_v5_suite(has_batchfold, true, has_beep);
        Ok(self)
    }

    /// Enable BEEP (`refs/2026-2930.pdf`) `m`-sample unbatched DEEP folding across all WHIR /
    /// LiftWHIR roles (`m = 5` enables zero-MCA `GoldilocksExtension3` Classical-128 and
    /// `GoldilocksExtension5` PQ-128 QROM!). Commutes with `.with_batchfold()`, `.with_unit_columns()`,
    /// and VEIL/CFW26 ZK blinding (`whir_parameters_zk`).
    pub fn with_beep(mut self, beep_samples: usize) -> Result<Self, &'static str> {
        if self.profile.version != 5 {
            return Err("BEEP WHIR requires the atomic column v5 profile");
        }
        for role in &mut self.roles {
            role.enable_beep_samples(beep_samples)
                .map_err(|_| "BEEP WHIR role setup failed")?;
        }
        let (has_batchfold, has_unit_cols, _) = parse_v5_suite(self.profile.transcript_suite);
        self.profile.transcript_suite =
            combine_v5_suite(has_batchfold, has_unit_cols, beep_samples >= 2);
        Ok(self)
    }

    /// Backwards-compatible Role-0-only `experimental_batchfold`.
    pub fn experimental_batchfold(mut self) -> Result<Self, &'static str> {
        if self.profile.version != 5 || self.profile.zk_blinding {
            return Err("BatchFold requires the non-hiding atomic column profile");
        }
        self.roles[0]
            .enable_batchfold()
            .map_err(|_| "BatchFold requires LiftWHIR")?;
        self.profile.transcript_suite = BATCHFOLD_SUITE;
        Ok(self)
    }
}

fn basis<F: PrimeField, E: AbstractExtensionField<F>>() -> Result<Vec<u128>, &'static str> {
    if E::D == 0 {
        return Err("zero extension degree");
    }
    let capacity = E::D
        .checked_mul(E::D)
        .and_then(|v| v.checked_mul(E::D))
        .ok_or("basis size overflow")?;
    let mut products = Vec::with_capacity(capacity);
    for i in 0..E::D {
        for j in 0..E::D {
            let value = E::monomial(i) * E::monomial(j);
            if value.as_base_slice().len() > E::D {
                return Err("invalid extension basis");
            }
            for k in 0..E::D {
                products.push(
                    value
                        .as_base_slice()
                        .get(k)
                        .copied()
                        .unwrap_or_else(F::zero)
                        .value()
                        .as_into(),
                );
            }
        }
    }
    Ok(products)
}

impl ClassicalProfile {
    /// Construct all four row-code parameter sets, checking native NTT support.
    pub fn brakedown_parameters<F, E>(
        &self,
    ) -> Result<
        ProfileParameters<
            crate::matrix_weighted::Parameters<crate::utils::code::BlockReedSolomonCode<F>>,
        >,
        &'static str,
    >
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F>,
    {
        self.validate_field::<F, E>()?;
        if self.specification.backend != Backend::Brakedown {
            return Err("profile backend mismatch");
        }
        let mut roles = Vec::with_capacity(4);
        for role in &self.specification.roles {
            let left = role.left_vars.ok_or("missing row split")?;
            let code = crate::utils::code::BlockReedSolomonCode::<F>::new(
                1usize << (role.num_vars - left),
                role.block_width.ok_or("missing block width")?,
                self.specification.blowup,
            )
            .map_err(|_| "unsupported row-code domain")?;
            roles.push(
                crate::matrix_weighted::Parameters::new_encoded::<F>(
                    role.num_vars,
                    role.width,
                    left,
                    role.queries,
                    code,
                )
                .map_err(|_| "invalid row-code parameter geometry")?,
            );
        }
        Ok(ProfileParameters {
            profile: self.clone(),
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }

    /// Construct all four direct PolyFRIM parameter sets with the bound basis.
    pub fn polyfrim_parameters<F, E>(
        &self,
    ) -> Result<ProfileParameters<crate::matrix_weighted::polyfrim::Parameters<F, E>>, &'static str>
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize,
    {
        self.validate_field::<F, E>()?;
        if self.specification.backend != Backend::Polyfrim {
            return Err("profile backend mismatch");
        }
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::polyfrim::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                )
                .map_err(|_| "unsupported PolyFRIM geometry or domain")
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ProfileParameters {
            profile: self.clone(),
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }
    /// Construct the PolyFRIM family's dictionary-encoded parameter sets.
    pub fn polyfrim_dictionary_parameters<F, E>(
        &self,
    ) -> Result<
        ProfileParameters<crate::matrix_weighted::polyfrim::compact::Parameters<F, E>>,
        &'static str,
    >
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize,
    {
        self.validate_field::<F, E>()?;
        if self.specification.backend != Backend::PolyfrimDictionary {
            return Err("profile backend mismatch");
        }
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::polyfrim::compact::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                )
                .map_err(|_| "unsupported dictionary PolyFRIM geometry or domain")
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ProfileParameters {
            profile: self.clone(),
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }
    /// Construct all four unmasked fragmented PipFRI parameter sets.
    pub fn fragmented_parameters<F, E>(
        &self,
    ) -> Result<
        ProfileParameters<crate::matrix_weighted::fragmented_pipfri::Parameters<F, E>>,
        &'static str,
    >
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize + serde::de::DeserializeOwned,
    {
        self.validate_field::<F, E>()?;
        if self.specification.backend != Backend::FragmentedPipfri {
            return Err("profile backend mismatch");
        }
        let fragment_vars = self
            .specification
            .fragment_vars
            .ok_or("missing fragment cap")?;
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::fragmented_pipfri::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                    fragment_vars,
                )
                .map_err(|_| "unsupported fragmented PipFRI geometry or domain")
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ProfileParameters {
            profile: self.clone(),
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }
    /// Construct the explicitly versioned shared-query fragmented variant.
    pub fn fragmented_virtual_parameters<F, E>(
        &self,
    ) -> Result<
        ProfileParameters<
            crate::matrix_weighted::fragmented_pipfri::virtual_source::Parameters<F, E>,
        >,
        &'static str,
    >
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize + serde::de::DeserializeOwned,
    {
        self.validate_field::<F, E>()?;
        if self.specification.backend != Backend::FragmentedPipfriVirtual {
            return Err("profile backend mismatch");
        }
        let cap = self
            .specification
            .fragment_vars
            .ok_or("missing fragment cap")?;
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::fragmented_pipfri::virtual_source::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                    cap,
                )
                .map_err(|_| "unsupported virtual fragmented geometry or domain")
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ProfileParameters {
            profile: self.clone(),
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }
    /// Construct all four WHIR canonical PCS parameter sets with the bound basis.
    pub fn whir_parameters<F, E>(
        &self,
    ) -> Result<ProfileParameters<crate::matrix_weighted::whir::Parameters<F, E>>, &'static str>
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize,
    {
        self.validate_field::<F, E>()?;
        #[cfg(feature = "projected-pbs")]
        if self.projection.is_some() {
            return Err("projected authentication requires its public setup");
        }
        if self.specification.backend != Backend::Whir {
            return Err("profile backend mismatch");
        }
        if matches!(
            self.transcript_suite,
            BATCHFOLD_SUITE
                | UNIT_COLUMNS_SUITE
                | BATCHFOLD_UNIT_COLUMNS_SUITE
                | BEEP_SUITE
                | BEEP_BATCHFOLD_SUITE
                | BEEP_UNIT_COLUMNS_SUITE
                | BEEP_BATCHFOLD_UNIT_COLUMNS_SUITE
        ) {
            return self.whir_parameters_with_pow_bits(self.pow_bits);
        }
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::whir::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                )
                .map_err(|_| "unsupported WHIR geometry or domain")
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ProfileParameters {
            profile: self.clone(),
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }
    /// Construct all four WHIR canonical PCS parameter sets with per-round Fiat-Shamir PoW grinding
    /// (`pow_bits` leading zero bits on SHA-512; `refs/2024-1586.pdf` Sec. 5.1.3).
    pub fn whir_parameters_with_pow_bits<F, E>(
        &self,
        pow_bits: usize,
    ) -> Result<ProfileParameters<crate::matrix_weighted::whir::Parameters<F, E>>, &'static str>
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize,
    {
        self.validate_field::<F, E>()?;
        #[cfg(feature = "projected-pbs")]
        if self.projection.is_some() {
            return Err("projected authentication requires its public setup");
        }
        if self.specification.backend != Backend::Whir {
            return Err("profile backend mismatch");
        }
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::whir::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                )
                .and_then(|p| p.with_pow_bits(pow_bits))
                .map_err(|_| "unsupported WHIR geometry, domain, or pow_bits")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut profile = self.clone();
        profile.pow_bits = pow_bits;
        let mut bundle = ProfileParameters {
            profile,
            roles: roles.try_into().map_err(|_| "role count")?,
        };
        let (has_batchfold, has_unit_cols, has_beep) = parse_v5_suite(self.transcript_suite);
        if has_batchfold {
            bundle = if !has_unit_cols && !has_beep {
                bundle.experimental_batchfold()?
            } else {
                bundle.with_batchfold()?
            };
        }
        if has_unit_cols {
            bundle = bundle.with_unit_columns()?;
        }
        if has_beep {
            bundle = bundle.with_beep(5)?;
        }
        Ok(bundle)
    }
    /// Construct all four WHIR canonical PCS parameter sets with BOTH per-round SHA-512 PoW grinding
    /// and per-row Shamir-degree half-space zero-knowledge blinding (`row || rand_row`).
    pub fn whir_parameters_zk<F, E>(
        &self,
        pow_bits: usize,
    ) -> Result<ProfileParameters<crate::matrix_weighted::whir::Parameters<F, E>>, &'static str>
    where
        F: NTTField + Serialize,
        E: AbstractExtensionField<F> + Serialize,
    {
        self.validate_field::<F, E>()?;
        #[cfg(feature = "projected-pbs")]
        if self.projection.is_some() {
            return Err("projected authentication requires its public setup");
        }
        if self.specification.backend != Backend::Whir {
            return Err("profile backend mismatch");
        }
        if matches!(
            self.transcript_suite,
            BATCHFOLD_SUITE
                | UNIT_COLUMNS_SUITE
                | BATCHFOLD_UNIT_COLUMNS_SUITE
                | BEEP_SUITE
                | BEEP_BATCHFOLD_SUITE
                | BEEP_UNIT_COLUMNS_SUITE
                | BEEP_BATCHFOLD_UNIT_COLUMNS_SUITE
        ) {
            return Err("BatchFold / unit-column / BEEP WHIR has no hiding profile");
        }
        let roles = self
            .specification
            .roles
            .iter()
            .map(|role| {
                crate::matrix_weighted::whir::Parameters::<F, E>::new(
                    role.num_vars,
                    role.width,
                    self.specification.blowup,
                    role.queries,
                )
                .and_then(|p| p.with_pow_bits(pow_bits))
                .and_then(|p| p.with_zk_blinding(true))
                .map_err(|_| "unsupported ZK WHIR geometry, domain, or pow_bits")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut profile = self.clone();
        profile.pow_bits = pow_bits;
        profile.zk_blinding = true;
        Ok(ProfileParameters {
            profile,
            roles: roles.try_into().map_err(|_| "role count")?,
        })
    }
    /// Validate descriptor structure and bind the trusted field representation.
    /// Native-domain availability and actual PCS-context equality are checked
    /// by backend setup; this descriptor cannot stand in for those checks.
    pub fn new<F: PrimeField, E: AbstractExtensionField<F>>(
        specification: Specification,
    ) -> Result<Self, &'static str> {
        let k = specification.roles[0].width;
        if !k.is_power_of_two()
            || E::D == 0
            || k < E::D
            || specification.blowup < 2
            || !specification.blowup.is_power_of_two()
        {
            return Err("invalid packing, extension or blowup");
        }
        for (index, role) in specification.roles.iter().enumerate() {
            if role.width == 0
                || role.queries == 0
                || (index % 2 == 0 && role.width != k)
                || (index % 2 == 1 && role.width != k && role.width != E::D)
            {
                return Err("invalid canonical role geometry");
            }
            let cells = 1usize
                .checked_shl(role.num_vars.try_into().map_err(|_| "dimension overflow")?)
                .ok_or("dimension overflow")?;
            cells
                .checked_mul(role.width)
                .and_then(|v| v.checked_mul(specification.blowup))
                .ok_or("oracle size overflow")?;
            match specification.backend {
                Backend::Brakedown => {
                    if !matches!(role.left_vars,Some(v) if v<=role.num_vars)
                        || !matches!(role.block_width,Some(v) if v>0)
                    {
                        return Err("missing row-code geometry");
                    }
                }
                _ => {
                    if role.left_vars.is_some() || role.block_width.is_some() {
                        return Err("unexpected row-code geometry");
                    }
                }
            }
            if matches!(
                specification.backend,
                Backend::FragmentedPipfri | Backend::FragmentedPipfriVirtual
            ) && role.width != k
            {
                return Err("fragmented bridge requires power-of-two helper packing");
            }
        }
        match (specification.backend, specification.fragment_vars) {
            (Backend::FragmentedPipfri | Backend::FragmentedPipfriVirtual, Some(v))
                if v > 0 && v < (usize::BITS as usize) =>
            {
                ()
            }
            (Backend::FragmentedPipfri | Backend::FragmentedPipfriVirtual, _) => {
                return Err("invalid fragment cap");
            }
            (_, Some(_)) => return Err("unexpected fragment cap"),
            _ => (),
        }
        Ok(Self {
            version: 1,
            specification,
            prime: F::MODULUS_VALUE.to_string(),
            extension_degree: E::D,
            basis_products: basis::<F, E>()?,
            merkle_suite: "sha512-v1",
            transcript_suite: helper::transcript::CLASSICAL_TRANSCRIPT_ID,
            pow_bits: 0,
            zk_blinding: false,
            #[cfg(feature = "projected-pbs")]
            projection: None,
        })
    }

    /// Opt-in version-two challenge schedule; retains the version-one constructor.
    pub fn new_atomic_ntt<F: PrimeField, E: AbstractExtensionField<F>>(
        specification: Specification,
    ) -> Result<Self, &'static str> {
        let mut profile = Self::new::<F, E>(specification)?;
        profile.version = 2;
        profile.transcript_suite = "framed-shake256-canonical-rejection-atomic-ntt-v2";
        Ok(profile)
    }

    /// Opt-in version-three schedule: atomic NTT rows and joint projection weights.
    pub fn new_atomic_phases<F: PrimeField, E: AbstractExtensionField<F>>(
        specification: Specification,
    ) -> Result<Self, &'static str> {
        let mut profile = Self::new::<F, E>(specification)?;
        profile.version = 3;
        profile.transcript_suite = "framed-shake256-canonical-rejection-atomic-phases-v3";
        Ok(profile)
    }

    /// Version four additionally groups packed ZeroCheck equality/first-round coins.
    pub fn new_atomic_zerocheck<F: PrimeField, E: AbstractExtensionField<F>>(
        specification: Specification,
    ) -> Result<Self, &'static str> {
        let mut profile = Self::new::<F, E>(specification)?;
        profile.version = 4;
        profile.transcript_suite = "framed-shake256-canonical-rejection-atomic-zerocheck-v4";
        Ok(profile)
    }

    /// Version five also groups all Brakedown column draws in one byte phase.
    pub fn new_atomic_columns<F: PrimeField, E: AbstractExtensionField<F>>(
        specification: Specification,
    ) -> Result<Self, &'static str> {
        if specification.roles.iter().any(|role| {
            role.queries
                .checked_mul(8)
                .is_none_or(|bytes| bytes > isize::MAX as usize)
        }) {
            return Err("atomic column byte count overflow");
        }
        let mut profile = Self::new::<F, E>(specification)?;
        profile.version = 5;
        profile.transcript_suite = "framed-shake256-canonical-rejection-atomic-columns-v5";
        Ok(profile)
    }

    /// Borrow validated inputs without permitting mutation of the descriptor.
    pub fn specification(&self) -> &Specification {
        &self.specification
    }

    /// Public projected-code setup digests in rotation and switching order.
    /// The underlying specification still identifies the matrix geometry.
    #[cfg(feature = "projected-pbs")]
    pub fn projection_digests(&self) -> Option<[Digest512; 2]> {
        self.projection
    }

    /// Immutable descriptor/schedule version, for trusted setup inventories.
    pub fn version(&self) -> u32 {
        self.version
    }

    /// Start a profile-bound parent transcript after checking its prime field.
    /// This selects the specified byte protocol, not a security qualification.
    pub fn parent_transcript<F: PrimeField>(&self) -> Result<helper::Transcript<F>, &'static str> {
        if self.prime != F::MODULUS_VALUE.to_string() {
            return Err("profile prime field mismatch");
        }
        let mut transcript = if self.version == 5 {
            helper::Transcript::new_classical_atomic_columns(&self.id().0)
        } else if self.version == 4 {
            helper::Transcript::new_classical_atomic_zerocheck(&self.id().0)
        } else if self.version == 3 {
            helper::Transcript::new_classical_atomic_phases(&self.id().0)
        } else if self.version == 2 {
            helper::Transcript::new_classical_atomic_ntt(&self.id().0)
        } else {
            helper::Transcript::new_classical(&self.id().0)
        };
        helper::FiatShamirTranscript::append_message(
            &mut transcript,
            b"classical trusted profile",
            self,
        );
        Ok(transcript)
    }

    /// Bind an explicit Merkle hash suite (`Shake256`, `Blake3`, or legacy `Sha512`).
    pub fn with_hash_suite(mut self, suite: HashSuite) -> Self {
        self.merkle_suite = suite.merkle_suite_id();
        self
    }

    /// Return the bound Merkle hash suite for this descriptor.
    pub fn hash_suite(&self) -> HashSuite {
        match self.merkle_suite {
            "shake256-512-v1" => HashSuite::Shake256,
            "blake3-512-v1" => HashSuite::Blake3,
            "shake256-256-v1" => HashSuite::Shake256_256,
            "blake3-256-v1" => HashSuite::Blake3_256,
            _ => HashSuite::Sha512,
        }
    }

    /// Stable identifier of the complete canonical descriptor and suite version.
    pub fn id(&self) -> Digest512 {
        let bytes = bincode::serde::encode_to_vec(
            (b"HasteBoots classical profile v1", self),
            bincode::config::standard(),
        )
        .expect("serializable profile");
        match self.hash_suite() {
            HashSuite::Shake256 | HashSuite::Shake256_256 => {
                let mut h = <Shake256Hash as Hash>::new();
                h.update_hash_value(&bytes);
                h.output_reset()
            }
            HashSuite::Blake3 | HashSuite::Blake3_256 => {
                let mut h = <Blake3Hash as Hash>::new();
                h.update_hash_value(&bytes);
                h.output_reset()
            }
            HashSuite::Sha512 => Digest512(Sha512::digest(bytes).into()),
        }
    }

    /// Reject attempts to reuse a descriptor with another field representation.
    pub fn validate_field<F: PrimeField, E: AbstractExtensionField<F>>(
        &self,
    ) -> Result<(), &'static str> {
        if self.prime != F::MODULUS_VALUE.to_string()
            || self.extension_degree != E::D
            || self.basis_products != basis::<F, E>()?
        {
            return Err("profile field mismatch");
        }
        Ok(())
    }
}

#[cfg(feature = "projected-pbs")]
impl
    ProfileParameters<
        crate::matrix_weighted::whir::Parameters<
            algebra::Goldilocks,
            algebra::GoldilocksExtension6,
        >,
    >
{
    /// Retain the PBS and BatchFold geometry and replace both opening roles.
    /// The input file is independent public setup for both code schedules.
    /// Only the two-gate paper profile's field and matrix geometry are supported.
    pub fn into_projected(
        self,
        path: &std::path::Path,
    ) -> Result<ProfileParameters<crate::matrix_weighted::whir::projected::Parameters>, &'static str>
    {
        use crate::{matrix_weighted::whir::projected::Parameters, projected::joint::Code};
        use std::sync::Arc;
        // Check the incoming geometry and both schedules with the existing
        // inventory validator. The new descriptor carries no PQ128 claim.
        if self.profile.specification.blowup != 4 || !self.is_pq128_whir() {
            return Err("unsupported projected PBS geometry");
        }
        let Self { mut profile, roles } = self;
        let [switching, rotation] = Code::load_pair(path)
            .map_err(|_| "invalid projected PBS weights")?
            .map(Arc::new);
        profile.projection = Some([rotation.tag(), switching.tag()]);
        profile.transcript_suite = "hayate-prs-batchfold-v1";
        // Only the source roles open. The helper dimensions are still bound.
        let draws = [rotation.base_draws(), 0, switching.base_draws(), 0];
        for (role, count) in profile.specification.roles.iter_mut().zip(draws) {
            role.queries = count;
        }
        let profile_id = profile.id();
        let [main, helper, key, last] = roles;
        Ok(ProfileParameters {
            profile,
            roles: [
                Parameters::new(main, rotation.clone(), profile_id, 0)?,
                Parameters::new(helper, rotation, profile_id, 1)?,
                Parameters::new(key, switching.clone(), profile_id, 2)?,
                Parameters::new(last, switching, profile_id, 3)?,
            ],
        })
    }
}

#[cfg(all(test, feature = "projected-pbs"))]
mod projected_profile_tests {
    use super::*;
    use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
    use std::{
        fs::File,
        io::{Seek, SeekFrom, Write},
    };

    #[test]
    fn both_public_arrays_bind_the_descriptor_and_block_whir_reconstruction() {
        let make = || {
            let profile = ClassicalProfile::new_atomic_columns::<F, E>(Specification {
                backend: Backend::Whir,
                roles: [18, 21, 8, 11].map(|num_vars| Role {
                    num_vars,
                    width: 8,
                    queries: 254,
                    left_vars: None,
                    block_width: None,
                }),
                blowup: 4,
                fragment_vars: None,
            })
            .unwrap()
            .with_hash_suite(HashSuite::Shake256);
            profile
                .whir_parameters::<F, E>()
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_unit_columns()
                .unwrap()
        };

        // Deliberately nonrandom fixtures for binding and parsing only.
        let path = std::env::temp_dir().join(format!(
            "projected-pbs-{}-{}.bin",
            std::process::id(),
            rand::random::<u64>()
        ));
        let mut file = File::create_new(&path).unwrap();
        let original = make();
        let baseline = original.profile().id();
        assert!(original.profile().projection_digests().is_none());
        assert!(original.into_projected(&path).is_err());
        file.set_len(67_960_832).unwrap();
        let load = || {
            let params = make().into_projected(&path).unwrap();
            let p = params.profile();
            assert_ne!(p.id(), baseline);
            assert_eq!(
                p.specification().roles.each_ref().map(|r| r.queries),
                [210, 0, 210, 0]
            );
            assert!(p.whir_parameters::<F, E>().is_err());
            assert!(p.whir_parameters_with_pow_bits::<F, E>(1).is_err());
            assert!(p.whir_parameters_zk::<F, E>(1).is_err());
            (p.id(), p.projection_digests().unwrap())
        };
        let (a, [r, k]) = load();
        file.write_all(&1u64.to_le_bytes()).unwrap();
        let (b, [r1, k1]) = load();
        assert_eq!(r, r1);
        assert_ne!(k, k1);
        assert_ne!(a, b);
        file.seek(SeekFrom::End(-8)).unwrap();
        file.write_all(&2u64.to_le_bytes()).unwrap();
        let (c, [r2, k2]) = load();
        assert_ne!(r1, r2);
        assert_eq!(k1, k2);
        assert_ne!(b, c);
        file.seek(SeekFrom::End(-8)).unwrap();
        file.write_all(&u64::MAX.to_le_bytes()).unwrap();
        assert!(make().into_projected(&path).is_err());
        drop(file);
        std::fs::remove_file(path).unwrap();
    }
}

pub(crate) mod pq128;

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn batchfold_is_bound_to_the_expected_profile_and_role() {
        use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
        let mut spec = specification(Backend::Whir);
        for (role, n) in spec.roles.iter_mut().zip([19, 21, 9, 11]) {
            role.width = 4;
            role.num_vars = n;
            role.queries = 106;
        }
        spec.blowup = 4;
        let profile = ClassicalProfile::new_atomic_columns::<F, E>(spec).unwrap();
        let ordinary = profile.whir_parameters_with_pow_bits::<F, E>(18).unwrap();
        let batch = profile.whir_parameters_with_pow_bits::<F, E>(18).unwrap().experimental_batchfold().unwrap();
        assert_ne!(batch.profile().id(), ordinary.profile().id());
        let rebuilt = batch.profile().whir_parameters::<F, E>().unwrap();
        assert_eq!(batch.profile().id(), rebuilt.profile().id());
        for i in 0..4 {
            let digest = |b: &ProfileParameters<crate::matrix_weighted::whir::Parameters<F, E>>| {
                b.roles()[i].context_digest::<Shake256Hash>()
            };
            assert_eq!(digest(&batch), digest(&rebuilt));
            assert_eq!(digest(&batch) != digest(&ordinary), i == 0);
        }
        assert!(batch.profile().whir_parameters_zk::<F, E>(18).is_err());
        assert!(profile.whir_parameters_zk::<F, E>(18).unwrap().experimental_batchfold().is_err());
    }

    #[test]
    fn atomic_column_profile_binds_new_suite_and_keeps_version_four() {
        let spec = specification(Backend::Brakedown);
        let old =
            ClassicalProfile::new_atomic_zerocheck::<BabyBear, BabyBearExtension6>(spec.clone())
                .unwrap();
        let new =
            ClassicalProfile::new_atomic_columns::<BabyBear, BabyBearExtension6>(spec).unwrap();
        assert_eq!(new.version(), 5);
        assert_ne!(new.id(), old.id());
        assert!(
            new.parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_brakedown_columns()
        );
        assert!(
            !old.parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_brakedown_columns()
        );
        let mut oversized = specification(Backend::Brakedown);
        oversized.roles[0].queries = usize::MAX;
        assert!(
            ClassicalProfile::new_atomic_columns::<BabyBear, BabyBearExtension6>(oversized)
                .is_err()
        );
    }

    #[test]
    fn atomic_zerocheck_profile_has_distinct_id_and_all_atomic_flags() {
        let spec = specification(Backend::Polyfrim);
        let old = ClassicalProfile::new_atomic_phases::<BabyBear, BabyBearExtension6>(spec.clone())
            .unwrap();
        let new =
            ClassicalProfile::new_atomic_zerocheck::<BabyBear, BabyBearExtension6>(spec).unwrap();
        assert_eq!(new.version(), 4);
        assert_ne!(new.id(), old.id());
        let t = new.parent_transcript::<BabyBear>().unwrap();
        assert!(
            t.uses_atomic_ntt_rows()
                && t.uses_atomic_joint_projections()
                && t.uses_atomic_zerocheck()
        );
        assert!(
            !old.parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_zerocheck()
        );
        new.polyfrim_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
    }
    #[test]
    fn atomic_phase_profile_has_separate_id_and_parameters() {
        let spec = specification(Backend::Polyfrim);
        let v1 = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(spec.clone()).unwrap();
        let v2 =
            ClassicalProfile::new_atomic_ntt::<BabyBear, BabyBearExtension6>(spec.clone()).unwrap();
        let v3 = ClassicalProfile::new_atomic_phases::<BabyBear, BabyBearExtension6>(spec).unwrap();
        assert_eq!(v3.version(), 3);
        assert_ne!(v3.id(), v1.id());
        assert_ne!(v3.id(), v2.id());
        assert!(
            v3.parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_joint_projections()
        );
        assert!(
            !v2.parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_joint_projections()
        );
        v3.polyfrim_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
    }
    #[test]
    fn atomic_ntt_profile_binds_schedule_and_preserves_v1_selection() {
        let spec = specification(Backend::Polyfrim);
        let legacy = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(spec.clone()).unwrap();
        let atomic =
            ClassicalProfile::new_atomic_ntt::<BabyBear, BabyBearExtension6>(spec).unwrap();
        assert_ne!(legacy.id(), atomic.id());
        assert!(
            !legacy
                .parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_ntt_rows()
        );
        assert!(
            atomic
                .parent_transcript::<BabyBear>()
                .unwrap()
                .uses_atomic_ntt_rows()
        );
        atomic
            .polyfrim_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
    }
    use algebra::{
        BabyBear, BabyBearExtension6, BabyBearExtension8, Goldilocks, GoldilocksExtension3,
    };
    fn specification(backend: Backend) -> Specification {
        Specification {
            backend,
            roles: [5, 8, 4, 7].map(|num_vars| Role {
                num_vars,
                width: 8,
                queries: 128,
                left_vars: if backend == Backend::Brakedown {
                    Some(num_vars / 2)
                } else {
                    None
                },
                block_width: if backend == Backend::Brakedown {
                    Some(8)
                } else {
                    None
                },
            }),
            blowup: 2,
            fragment_vars: if matches!(
                backend,
                Backend::FragmentedPipfri | Backend::FragmentedPipfriVirtual
            ) {
                Some(8)
            } else {
                None
            },
        }
    }
    #[test]
    fn identities_bind_backend_role_parameters_and_basis() {
        let input = specification(Backend::Polyfrim);
        let profile = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(input.clone()).unwrap();
        assert_eq!(
            profile.id(),
            ClassicalProfile::new::<BabyBear, BabyBearExtension6>(input.clone())
                .unwrap()
                .id()
        );
        let mut changed = input.clone();
        changed.roles[1].queries += 1;
        assert_ne!(
            profile.id(),
            ClassicalProfile::new::<BabyBear, BabyBearExtension6>(changed)
                .unwrap()
                .id()
        );
        assert_ne!(
            profile.id(),
            ClassicalProfile::new::<BabyBear, BabyBearExtension8>(input)
                .unwrap()
                .id()
        );
        for backend in [Backend::Brakedown, Backend::FragmentedPipfri] {
            assert_ne!(
                profile.id(),
                ClassicalProfile::new::<BabyBear, BabyBearExtension6>(specification(backend))
                    .unwrap()
                    .id()
            );
        }
        assert!(
            profile
                .validate_field::<BabyBear, BabyBearExtension6>()
                .is_ok()
        );
        assert!(
            profile
                .validate_field::<BabyBear, BabyBearExtension8>()
                .is_err()
        );
        assert!(
            profile
                .validate_field::<Goldilocks, GoldilocksExtension3>()
                .is_err()
        );
    }
    #[test]
    fn incompatible_geometries_reject() {
        for mutation in 0..5 {
            let mut input = specification(Backend::Polyfrim);
            match mutation {
                0 => input.roles[0].queries = 0,
                1 => input.roles[0].num_vars = usize::BITS as usize,
                2 => input.roles[1].width = 7,
                3 => input.roles[0].left_vars = Some(1),
                _ => input.fragment_vars = Some(8),
            }
            assert!(ClassicalProfile::new::<BabyBear, BabyBearExtension6>(input).is_err());
        }
        let mut input = specification(Backend::FragmentedPipfri);
        input.roles[1].width = 6;
        assert!(ClassicalProfile::new::<BabyBear, BabyBearExtension6>(input).is_err());
        let mut input = specification(Backend::Brakedown);
        input.roles[0].left_vars = None;
        assert!(ClassicalProfile::new::<BabyBear, BabyBearExtension6>(input).is_err());
    }

    #[test]
    fn factories_preserve_roles_and_reject_foreign_backends() {
        let profile = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(specification(
            Backend::Brakedown,
        ))
        .unwrap();
        let built = profile
            .brakedown_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
        assert_eq!(built.profile().id(), profile.id());
        for (actual, expected) in built.roles().iter().zip(&profile.specification().roles) {
            assert_eq!(actual.num_vars(), expected.num_vars);
            assert_eq!(actual.width(), expected.width);
            assert_eq!(actual.left_vars(), expected.left_vars.unwrap());
        }
        assert!(
            profile
                .polyfrim_parameters::<BabyBear, BabyBearExtension6>()
                .is_err()
        );
        let profile =
            ClassicalProfile::new::<BabyBear, BabyBearExtension6>(specification(Backend::Polyfrim))
                .unwrap();
        let built = profile
            .polyfrim_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
        assert_eq!(built.profile().id(), profile.id());
        assert!(
            profile
                .brakedown_parameters::<BabyBear, BabyBearExtension6>()
                .is_err()
        );
        assert!(
            profile
                .polyfrim_parameters::<Goldilocks, GoldilocksExtension3>()
                .is_err()
        );
        assert!(profile.parent_transcript::<Goldilocks>().is_err());
        let mut a = profile.parent_transcript::<BabyBear>().unwrap();
        let mut b = profile.parent_transcript::<BabyBear>().unwrap();
        use helper::FiatShamirTranscript;
        assert_eq!(a.get_challenge(b"point"), b.get_challenge(b"point"));
        let dictionary = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(specification(
            Backend::PolyfrimDictionary,
        ))
        .unwrap();
        assert_ne!(profile.id(), dictionary.id());
        assert!(
            profile
                .polyfrim_dictionary_parameters::<BabyBear, BabyBearExtension6>()
                .is_err()
        );
        assert!(
            dictionary
                .polyfrim_parameters::<BabyBear, BabyBearExtension6>()
                .is_err()
        );
        let built = dictionary
            .polyfrim_dictionary_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
        assert_eq!(built.profile().id(), dictionary.id());
        for (actual, expected) in built.roles().iter().zip(&dictionary.specification().roles) {
            assert_eq!(actual.num_vars(), expected.num_vars);
            assert_eq!(actual.width(), expected.width);
        }
        let ordinary = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(specification(
            Backend::FragmentedPipfri,
        ))
        .unwrap();
        let virtual_profile = ClassicalProfile::new::<BabyBear, BabyBearExtension6>(specification(
            Backend::FragmentedPipfriVirtual,
        ))
        .unwrap();
        assert_ne!(ordinary.id(), virtual_profile.id());
        assert!(
            ordinary
                .fragmented_virtual_parameters::<BabyBear, BabyBearExtension6>()
                .is_err()
        );
        assert!(
            virtual_profile
                .fragmented_parameters::<BabyBear, BabyBearExtension6>()
                .is_err()
        );
        let built = virtual_profile
            .fragmented_virtual_parameters::<BabyBear, BabyBearExtension6>()
            .unwrap();
        assert_eq!(built.profile().id(), virtual_profile.id());
        for (actual, expected) in built
            .roles()
            .iter()
            .zip(&virtual_profile.specification().roles)
        {
            use crate::matrix_weighted::backend::CanonicalPcs;
            assert_eq!(
                CanonicalPcs::<BabyBear, sha2::Sha512>::num_vars(actual),
                expected.num_vars
            );
            assert_eq!(
                CanonicalPcs::<BabyBear, sha2::Sha512>::width(actual),
                expected.width
            );
        }
    }
}
