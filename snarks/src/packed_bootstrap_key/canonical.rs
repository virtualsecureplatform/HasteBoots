//! Canonical backend ownership of trusted native bootstrapping-key sources.
use super::*;
use crate::packed_oracle::{CanonicalProverOracle, CanonicalVerifierOracle};
use pcs::matrix_weighted::backend::CanonicalPcs;
use rand::{CryptoRng, Rng};

/// Retained source states. Neither cloneable nor serializable; public roots are
/// obtained separately and never reconstruct private masked sessions.
pub struct ProverKey<F, H, P>
where
    F: NTTField,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    expected: PublicKey<H::Output>,
    states: Vec<P::State>,
    marker: std::marker::PhantomData<F>,
}
impl<F, H, P> ProverKey<F, H, P>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    pub fn expected(&self) -> &PublicKey<H::Output> {
        &self.expected
    }
    /// Borrow the same retained source state on every invocation.
    pub fn oracles<'a>(
        &'a self,
        pp: &'a P,
    ) -> Result<Vec<CanonicalProverOracle<'a, F, H, P>>, Error> {
        public_oracles::<F, H, P>(pp, &self.expected)?;
        Ok(self
            .expected
            .roots
            .iter()
            .zip(&self.states)
            .map(|(commitment, state)| CanonicalProverOracle {
                parameters: pp,
                commitment,
                state,
            })
            .collect())
    }
}
/// Construct trusted public descriptors without private PCS state.
pub fn public_oracles<'a, F, H, P>(
    pp: &'a P,
    key: &'a PublicKey<H::Output>,
) -> Result<Vec<CanonicalVerifierOracle<'a, H::Output, P>>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if pp.context().map_err(convert)? != key.context {
        return Err(Error("public key context mismatch".into()));
    }
    Ok(key
        .roots
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: pp,
            commitment,
        })
        .collect())
}
/// Commit authenticated native evaluation-key tables once, with private RNG.
/// No execution-trace key columns are accepted by this setup function.
pub fn prepare<F, H, P, R>(
    pp: &P,
    n: usize,
    key: &[NTTRGSW<F>],
    rng: &mut R,
) -> Result<ProverKey<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let tables = tables(pp.width(), n, key)?;
    if tables[0].num_vars() != pp.num_vars() {
        return Err(Error("public key PCS dimensions".into()));
    }
    let context = pp.context().map_err(convert)?;
    let (roots, states) = tables
        .iter()
        .map(|t| pp.commit(t, rng).map_err(convert))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip();
    Ok(ProverKey {
        expected: PublicKey {
            roots,
            context,
            polynomial_size: n,
            rounds: key.len(),
            basis_bits: key[0].c_neg_s_m().basis().bits(),
        },
        states,
        marker: std::marker::PhantomData,
    })
}

/// Commit all authenticated native evaluation-key tables into ONE joint Merkle tree group
/// (for Protocol-13 multi-root batched LiftWHIR).
pub fn prepare_grouped<F, H, P, R>(
    pp: &P,
    n: usize,
    key: &[NTTRGSW<F>],
    rng: &mut R,
) -> Result<ProverKey<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let tables = tables(pp.width(), n, key)?;
    if tables[0].num_vars() != pp.num_vars() {
        return Err(Error("public key PCS dimensions".into()));
    }
    let context = pp.context().map_err(convert)?;
    let (roots, states) = if let Some(num_rows) = pp.lift_logical_rows() {
        let (full_padded, _) =
            pcs::matrix_weighted::backend::LiftRowLayout::pbs_padded_pair(key.len(), num_rows);
        let layouts = vec![full_padded; tables.len()];
        pp.commit_group_with_layouts_owned(tables, &layouts, rng)
            .map_err(convert)?
    } else {
        pp.commit_group(&tables, rng).map_err(convert)?
    };
    Ok(ProverKey {
        expected: PublicKey {
            roots,
            context,
            polynomial_size: n,
            rounds: key.len(),
            basis_bits: key[0].c_neg_s_m().basis().bits(),
        },
        states,
        marker: std::marker::PhantomData,
    })
}

/// Commit all authenticated native bootstrapping-key tables TOGETHER with one extra static
/// table (e.g., packed `ks_key` tables for cross-role batched static-key WHIR opening in
/// Protocol-18/19!) into ONE shared LiftWHIR Merkle tree!
pub fn prepare_grouped_with_extra_table<F, H, P, R>(
    pp: &P,
    n: usize,
    key: &[NTTRGSW<F>],
    extra_table: PackedTable<F>,
    extra_layout: Option<pcs::matrix_weighted::backend::LiftRowLayout>,
    rng: &mut R,
) -> Result<(ProverKey<F, H, P>, Commitment<H::Output>, P::State), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let mut tables = tables(pp.width(), n, key)?;
    if tables[0].num_vars() != pp.num_vars()
        || extra_table.num_vars() != pp.num_vars()
        || extra_table.width() != pp.width()
    {
        return Err(Error("public key PCS dimensions".into()));
    }
    let br_len = tables.len();
    tables.push(extra_table);
    let context = pp.context().map_err(convert)?;
    let (mut roots, mut states) = if let Some(num_rows) = pp.lift_logical_rows() {
        let (full_padded, _) =
            pcs::matrix_weighted::backend::LiftRowLayout::pbs_padded_pair(key.len(), num_rows);
        let extra = extra_layout.ok_or_else(|| Error("missing LiftRowLayout for extra table".into()))?;
        let mut layouts = vec![full_padded; br_len];
        layouts.push(extra);
        pp.commit_group_with_layouts_owned(tables, &layouts, rng)
            .map_err(convert)?
    } else {
        pp.commit_group(&tables, rng).map_err(convert)?
    };
    let extra_root = roots.pop().ok_or_else(|| Error("missing extra key root".into()))?;
    let extra_state = states.pop().ok_or_else(|| Error("missing extra key state".into()))?;
    Ok((
        ProverKey {
            expected: PublicKey {
                roots,
                context,
                polynomial_size: n,
                rounds: key.len(),
                basis_bits: key[0].c_neg_s_m().basis().bits(),
            },
            states,
            marker: std::marker::PhantomData,
        },
        extra_root,
        extra_state,
    ))
}
