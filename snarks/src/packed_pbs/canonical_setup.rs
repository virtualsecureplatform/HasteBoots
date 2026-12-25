//! Trusted complete-PBS key ownership for statically selected PCS backends.
//! This setup is not a masked complete-PBS proof format or verifier.
use super::*;
use crate::packed_oracle::{CanonicalProverOracle, CanonicalVerifierOracle};
use pcs::matrix_weighted::backend::CanonicalPcs;
use rand::{CryptoRng, Rng};

/// Trusted logical source/helper geometries, never read from proof metadata.
pub struct Parameters<'a, P> {
    pub source: &'a P,
    pub helper: &'a P,
    pub final_source: &'a P,
    pub final_helper: &'a P,
}
impl<P> Parameters<'_, P> {
    fn validate<F, H>(&self, cfg: &Config) -> Result<(), Error>
    where
        F: NTTField + Serialize,
        H: Hash + Send + Sync,
        P: CanonicalPcs<F, H>,
    {
        let width = self.source.width();
        let dims = cfg.variables(width)?;
        for (role, (pp, n)) in [
            self.source,
            self.helper,
            self.final_source,
            self.final_helper,
        ]
        .into_iter()
        .zip(dims)
        .enumerate()
        {
            let valid_width = if role % 2 == 0 {
                pp.width() == width
            } else {
                pp.width() > 0 && pp.width() <= width
            };
            if !valid_width || pp.num_vars() != n {
                return Err(error("incompatible trusted PCS geometry"));
            }
            pp.context().map_err(convert)?;
        }
        Ok(())
    }
}
/// Retained original key sessions. This cannot clone, serialize or refresh masks.
pub struct ProverSetup<F, H, P>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    verifier: VerifierSetup<H::Output>,
    br: bk::canonical::ProverKey<F, H, P>,
    ks: ks::canonical::ProverKey<F, H, P>,
    ks_embedded_state: Option<P::State>,
}
impl<F, H, P> ProverSetup<F, H, P>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    /// Borrow the original switching-key owner for canonical final-stage proving.
    pub fn switching_key(&self) -> &ks::canonical::ProverKey<F, H, P> {
        &self.ks
    }
    /// Public trusted roots/configuration only; no retained source state escapes.
    pub fn verifier(&self) -> VerifierSetup<H::Output> {
        self.verifier.clone()
    }
    /// Borrow the embedded packed `ks_key` oracle (inside `br`'s joint tree) if preprocessed
    /// with Wave-10 cross-role static-key batching.
    pub fn ks_embedded_oracle<'a>(
        &'a self,
        pp: &'a P,
    ) -> Option<CanonicalProverOracle<'a, F, H, P>> {
        let commitment = self.verifier.ks_embedded_in_br.as_ref()?;
        let state = self.ks_embedded_state.as_ref()?;
        Some(CanonicalProverOracle {
            parameters: pp,
            commitment,
            state,
        })
    }
    pub fn br_oracles<'a>(
        &'a self,
        pp: &'a P,
    ) -> Result<Vec<CanonicalProverOracle<'a, F, H, P>>, Error> {
        self.br.oracles(pp).map_err(convert)
    }
    pub fn ks_oracles<'a>(
        &'a self,
        pp: &'a P,
    ) -> Result<Vec<CanonicalProverOracle<'a, F, H, P>>, Error> {
        self.ks.oracles(pp).map_err(convert)
    }
}
/// Public preprocessing uses authenticated native keys, with no trace input.
/// The caller provisions each root's lifetime budget across all future uses.
pub fn preprocess<F, H, P, R>(
    pp: &Parameters<'_, P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    pp.validate::<F, H>(&config)?;
    // Check the native bootstrapping key configuration before any commitments.
    if br.len() != config.lwe
        || br
            .first()
            .is_none_or(|r| r.c_neg_s_m().basis().bits() != config.br_bits)
    {
        return Err(error(
            "bootstrapping key does not match trusted configuration",
        ));
    }
    let br = bk::canonical::prepare::<F, H, P, R>(pp.source, config.n, br, rng).map_err(convert)?;
    let ks = ks::canonical::preprocess::<F, H, P, R>(
        pp.final_source,
        ks::Config::new::<F>(config.n, config.lwe, config.ks_bits, config.repetitions)
            .map_err(convert)?,
        ks,
        rng,
    )
    .map_err(convert)?;
    let verifier = VerifierSetup {
        config,
        br: br.expected().clone(),
        ks: ks.expected().clone(),
        ks_embedded_in_br: None,
    };
    Ok(ProverSetup {
        verifier,
        br,
        ks,
        ks_embedded_state: None,
    })
}
/// Joint-tree grouped preprocessing for Protocol-13 (`ClassicalGkr`): commits all
/// bootstrapping-key tables into ONE shared LiftWHIR SHA-512 Merkle tree.
pub fn preprocess_grouped<F, H, P, R>(
    pp: &Parameters<'_, P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    pp.validate::<F, H>(&config)?;
    if br.len() != config.lwe
        || br
            .first()
            .is_none_or(|r| r.c_neg_s_m().basis().bits() != config.br_bits)
    {
        return Err(error(
            "bootstrapping key does not match trusted configuration",
        ));
    }
    let br = bk::canonical::prepare_grouped::<F, H, P, R>(pp.source, config.n, br, rng)
        .map_err(convert)?;
    let ks = ks::canonical::preprocess_grouped::<F, H, P, R>(
        pp.final_source,
        ks::Config::new::<F>(config.n, config.lwe, config.ks_bits, config.repetitions)
            .map_err(convert)?,
        ks,
        rng,
    )
    .map_err(convert)?;
    let verifier = VerifierSetup {
        config,
        br: br.expected().clone(),
        ks: ks.expected().clone(),
        ks_embedded_in_br: None,
    };
    Ok(ProverSetup {
        verifier,
        br,
        ks,
        ks_embedded_state: None,
    })
}

/// Wave-10 Cross-Role Batched Static-Key Preprocessing for Protocol-18/19:
/// embeds all `d_ks` (`13`) key-switching key tables (`26,624` elements total) into ONE extra
/// physical row (`96 -> 97` rows, `+1%`) of `br_key`'s joint LiftWHIR Merkle tree so `v18`
/// opens BOTH `br_key` AND `ks_key` in ONE SINGLE static-key WHIR opening (eliminating the
/// entire `ks_key_opening` proof: `-210 KiB` on `E_3 B=8`, `-550 KiB` on `E_5 B=8`, 3 total
/// WHIR openings!).
pub fn preprocess_grouped_batched_keys<F, H, P, R>(
    pp: &Parameters<'_, P>,
    config: Config,
    br: &[NTTRGSW<F>],
    ks: &[NTTGadgetRLWE<F>],
    rng: &mut R,
) -> Result<ProverSetup<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    pp.validate::<F, H>(&config)?;
    if br.len() != config.lwe
        || br
            .first()
            .is_none_or(|r| r.c_neg_s_m().basis().bits() != config.br_bits)
    {
        return Err(error(
            "bootstrapping key does not match trusted configuration",
        ));
    }
    let ks_cfg = ks::Config::new::<F>(config.n, config.lwe, config.ks_bits, config.repetitions)
        .map_err(convert)?;
    let ks_tables = ks::key_tables::<F>(
        pp.final_source.num_vars(),
        pp.final_source.width(),
        &ks_cfg,
        ks,
    )
    .map_err(convert)?;
    let d_ks = ks_tables.len();
    let d_ks_pad = d_ks.next_power_of_two();
    let ks_idx_bits = d_ks_pad.ilog2() as usize;
    let fits_in_br = pp.final_source.num_vars() + ks_idx_bits <= pp.source.num_vars()
        && pp
            .source
            .lift_row_len()
            .is_none_or(|row_len| d_ks_pad * (2 * config.n) <= row_len);

    if !fits_in_br {
        return preprocess_grouped::<F, H, P, R>(pp, config, br, ks, rng);
    }

    let br_total_elems = (1usize << pp.source.num_vars()) * pp.source.width();
    let ks_table_elems = 2 * config.n;
    let mut ks_packed_vals = vec![F::zero(); br_total_elems];
    for (j, tbl) in ks_tables.iter().enumerate() {
        ks_packed_vals[j * ks_table_elems..(j + 1) * ks_table_elems]
            .copy_from_slice(tbl.values());
    }
    let ks_packed = PackedTable::new(pp.source.num_vars(), pp.source.width(), ks_packed_vals)
        .map_err(convert)?;
    let extra_layout = pp.source.lift_logical_rows().map(|num_rows| {
        let mut row_map = vec![None; num_rows];
        row_map[0] = Some(0);
        pcs::matrix_weighted::backend::LiftRowLayout {
            phys_rows: 1,
            row_map,
        }
    });
    let (br, ks_emb_root, ks_emb_state) = bk::canonical::prepare_grouped_with_extra_table::<
        F,
        H,
        P,
        R,
    >(pp.source, config.n, br, ks_packed, extra_layout, rng)
    .map_err(convert)?;
    let ks = ks::canonical::preprocess_grouped::<F, H, P, R>(pp.final_source, ks_cfg, ks, rng)
        .map_err(convert)?;
    let verifier = VerifierSetup {
        config,
        br: br.expected().clone(),
        ks: ks.expected().clone(),
        ks_embedded_in_br: Some(ks_emb_root),
    };
    Ok(ProverSetup {
        verifier,
        br,
        ks,
        ks_embedded_state: Some(ks_emb_state),
    })
}
/// Validate all logical dimensions and key contexts against trusted public setup.
pub fn validate<F, H, P>(
    pp: &Parameters<'_, P>,
    setup: &VerifierSetup<H::Output>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    pp.validate::<F, H>(&setup.config)?;
    br_oracles::<F, H, P>(pp.source, setup)?;
    ks_oracles::<F, H, P>(pp.final_source, setup)?;
    Ok(())
}
/// Borrow independently expected bootstrapping-key roots for public verification.
pub fn br_oracles<'a, F, H, P>(
    pp: &'a P,
    setup: &'a VerifierSetup<H::Output>,
) -> Result<Vec<CanonicalVerifierOracle<'a, H::Output, P>>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    bk::canonical::public_oracles::<F, H, P>(pp, &setup.br).map_err(convert)
}
/// Borrow independently expected switching-key roots for public verification.
pub fn ks_oracles<'a, F, H, P>(
    pp: &'a P,
    setup: &'a VerifierSetup<H::Output>,
) -> Result<Vec<CanonicalVerifierOracle<'a, H::Output, P>>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    ks::canonical::public_oracles::<F, H, P>(pp, &setup.ks).map_err(convert)
}

/// Trusted switching-key descriptor for canonical final-stage verification.
pub fn switching_key<O>(setup: &VerifierSetup<O>) -> &ks::ExpectedKey<O> {
    &setup.ks
}
