use super::*;
use crate::packed_decomposition::canonical as per_limb;
use crate::packed_decomposition::canonical::gkr as gkr_radix;
use crate::packed_decomposition::canonical::shared as shared_radix;
use crate::packed_key_switch::canonical::protocol as per_limb_key;
use crate::packed_key_switch::canonical::protocol::gkr as gkr_key;
use crate::packed_key_switch::canonical::protocol::shared as shared_key;
pub(super) trait Mode {
    const VERSION: u32;
    const DOMAIN: &'static [u8];
    const USE_JOINT_GROUPS: bool = false;
}
pub(super) trait Stages<F, EF, H, P>: Mode
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type Hadamard;
    type Ntt;
    type Decomposition;
    type Accumulator;
    type Monomial;
    type KeySwitch;
    fn hadamard(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[&CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Hadamard, Error>;
    fn verify_hadamard(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Hadamard,
    ) -> Result<(), Error>;
    fn ntt(
        trans: &mut Transcript<F>,
        shape: &ntt::Shape,
        co: &[CanonicalProverOracle<'_, F, H, P>],
        ev: &[CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Ntt, Error>;
    fn verify_ntt(
        trans: &mut Transcript<F>,
        shape: &ntt::Shape,
        co: &[CanonicalVerifierOracle<'_, H::Output, P>],
        ev: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Ntt,
    ) -> Result<(), Error>;
    fn decompose<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        source: &CanonicalProverOracle<'_, F, H, P>,
        borrow: &P,
        helper: &P,
        digits: &[&CanonicalProverOracle<'_, F, H, P>],
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<Self::Decomposition, Error>;
    fn verify_decomposition(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        source: &CanonicalVerifierOracle<'_, H::Output, P>,
        borrow: &P,
        helper: &P,
        digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Decomposition,
    ) -> Result<(), Error>;
    fn decompose_pair<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<Vec<Self::Decomposition>, Error> {
        Ok(vec![
            Self::decompose(trans, cfg, sources[0], borrow, helper, digits[0], statistics, rng)?,
            Self::decompose(trans, cfg, sources[1], borrow, helper, digits[1], statistics, rng)?,
        ])
    }
    fn verify_decomposition_pair(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
        proofs: &[Self::Decomposition],
    ) -> Result<(), Error> {
        if proofs.len() != 2 {
            return Err(error("child proof counts"));
        }
        Self::verify_decomposition(trans, cfg, sources[0], borrow, helper, digits[0], &proofs[0])?;
        Self::verify_decomposition(trans, cfg, sources[1], borrow, helper, digits[1], &proofs[1])
    }
    fn accumulator(
        trans: &mut Transcript<F>,
        shape: &acc::Shape,
        initial: &[F],
        final_acc: &[F],
        sources: &[&CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Accumulator, Error>;
    fn verify_accumulator(
        trans: &mut Transcript<F>,
        shape: &acc::Shape,
        initial: &[F],
        final_acc: &[F],
        sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Accumulator,
    ) -> Result<(), Error>;
    fn monomial<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
        rng: &mut R,
    ) -> Result<Self::Monomial, Error>;
    fn verify_monomial(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Monomial,
    ) -> Result<(), Error>;
    fn key_switch<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::canonical::ProverKey<F, H, P>,
        acc: &[F],
        a: &[F],
        b: F,
        coefficients: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<Self::KeySwitch, Error>;
    fn verify_key_switch(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::ExpectedKey<H::Output>,
        acc: &[F],
        a: &[F],
        b: F,
        proof: &Self::KeySwitch,
    ) -> Result<(), Error>;
}
macro_rules! backend {
    ($name:ident,$radix:ident,$key:ident,$version:expr,$domain:expr) => {
        pub(super) struct $name;
        impl Mode for $name {
            const VERSION: u32 = $version;
            const DOMAIN: &'static [u8] = $domain;
        }
        impl<F, EF, H, P> Stages<F, EF, H, P> for $name
        where
            F: NTTField + Serialize,
            EF: AbstractExtensionField<F> + Serialize,
            H: Hash + Send + Sync,
            P: CanonicalPcs<F, H>,
        {
            type Hadamard = relation::CanonicalRelationProof<F, P::SingleProof>;
            type Ntt = Vec<ntt::CanonicalProof<F, P::BatchProof>>;
            type Decomposition = $radix::Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>;
            type Accumulator = acc::CanonicalProof<F, P::BatchProof>;
            type Monomial = mono::canonical::Proof<F, H::Output, P::BatchProof, P::SingleProof>;
            type KeySwitch = $key::Proof<F, EF, H::Output, P::SingleProof, P::BatchProof>;
            fn hadamard(
                trans: &mut Transcript<F>,
                shape: &sumcheck::packed::PackedShape<F>,
                factors: &[&CanonicalProverOracle<'_, F, H, P>],
            ) -> Result<Self::Hadamard, Error> {
                relation::prove_canonical::<F, H, P>(
                    trans,
                    shape,
                    factors,
                    &mut relation::ProverStatistics::default(),
                )
                .map_err(convert)
            }
            fn verify_hadamard(
                trans: &mut Transcript<F>,
                shape: &sumcheck::packed::PackedShape<F>,
                factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
                proof: &Self::Hadamard,
            ) -> Result<(), Error> {
                relation::verify_canonical::<F, H, P>(trans, shape, factors, proof)
                    .map_err(convert)
            }
            fn ntt(
                trans: &mut Transcript<F>,
                shape: &ntt::Shape,
                co: &[CanonicalProverOracle<'_, F, H, P>],
                ev: &[CanonicalProverOracle<'_, F, H, P>],
            ) -> Result<Self::Ntt, Error> {
                co.iter()
                    .zip(ev)
                    .map(|(c, e)| {
                        ntt::prove_canonical::<F, H, P>(trans, shape, c, e).map_err(convert)
                    })
                    .collect()
            }
            fn verify_ntt(
                trans: &mut Transcript<F>,
                shape: &ntt::Shape,
                co: &[CanonicalVerifierOracle<'_, H::Output, P>],
                ev: &[CanonicalVerifierOracle<'_, H::Output, P>],
                proof: &Self::Ntt,
            ) -> Result<(), Error> {
                if proof.len() != co.len() || co.len() != ev.len() {
                    return Err(error("child proof counts"));
                }
                for i in 0..co.len() {
                    ntt::verify_canonical::<F, H, P>(trans, shape, &co[i], &ev[i], &proof[i])
                        .map_err(convert)?;
                }
                Ok(())
            }
            fn decompose<R: Rng + CryptoRng>(
                trans: &mut Transcript<F>,
                cfg: &decomp::Config,
                source: &CanonicalProverOracle<'_, F, H, P>,
                borrow: &P,
                helper: &P,
                digits: &[&CanonicalProverOracle<'_, F, H, P>],
                statistics: &mut crate::packed_extension_lookup::ProverStatistics,
                rng: &mut R,
            ) -> Result<Self::Decomposition, Error> {
                $radix::prove_with_statistics::<F, EF, H, P, R>(
                    trans, cfg, source, borrow, helper, digits, statistics, rng,
                )
                .map_err(convert)
            }
            fn verify_decomposition(
                trans: &mut Transcript<F>,
                cfg: &decomp::Config,
                source: &CanonicalVerifierOracle<'_, H::Output, P>,
                borrow: &P,
                helper: &P,
                digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
                proof: &Self::Decomposition,
            ) -> Result<(), Error> {
                $radix::verify::<F, EF, H, P>(trans, cfg, source, borrow, helper, digits, proof)
                    .map_err(convert)
            }
            fn accumulator(
                trans: &mut Transcript<F>,
                shape: &acc::Shape,
                initial: &[F],
                final_acc: &[F],
                sources: &[&CanonicalProverOracle<'_, F, H, P>],
            ) -> Result<Self::Accumulator, Error> {
                acc::prove_canonical::<F, H, P>(trans, shape, initial, final_acc, sources)
                    .map_err(convert)
            }
            fn verify_accumulator(
                trans: &mut Transcript<F>,
                shape: &acc::Shape,
                initial: &[F],
                final_acc: &[F],
                sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
                proof: &Self::Accumulator,
            ) -> Result<(), Error> {
                acc::verify_canonical::<F, H, P>(trans, shape, initial, final_acc, sources, proof)
                    .map_err(convert)
            }
            fn monomial<R: Rng + CryptoRng>(
                trans: &mut Transcript<F>,
                plan: &mono::Plan,
                evaluation_parameters: &P,
                coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
                rng: &mut R,
            ) -> Result<Self::Monomial, Error> {
                mono::canonical::prove::<F, H, P, R>(
                    trans,
                    plan,
                    evaluation_parameters,
                    coefficients,
                    rng,
                )
                .map_err(convert)
            }
            fn verify_monomial(
                trans: &mut Transcript<F>,
                plan: &mono::Plan,
                evaluation_parameters: &P,
                coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
                proof: &Self::Monomial,
            ) -> Result<(), Error> {
                mono::canonical::verify::<F, H, P>(
                    trans,
                    plan,
                    evaluation_parameters,
                    coefficients,
                    proof,
                )
                .map_err(convert)
            }
            fn key_switch<R: Rng + CryptoRng>(
                trans: &mut Transcript<F>,
                pp: &final_stage::Parameters<'_, P>,
                key: &ks::canonical::ProverKey<F, H, P>,
                acc: &[F],
                a: &[F],
                b: F,
                coefficients: &[PackedTable<F>],
                rng: &mut R,
            ) -> Result<Self::KeySwitch, Error> {
                $key::prove::<F, EF, H, P, R>(trans, pp, key, acc, a, b, coefficients, rng)
                    .map_err(convert)
            }
            fn verify_key_switch(
                trans: &mut Transcript<F>,
                pp: &final_stage::Parameters<'_, P>,
                key: &ks::ExpectedKey<H::Output>,
                acc: &[F],
                a: &[F],
                b: F,
                proof: &Self::KeySwitch,
            ) -> Result<(), Error> {
                $key::verify::<F, EF, H, P>(trans, pp, key, acc, a, b, proof).map_err(convert)
            }
        }
    };
}
backend!(
    PerLimb,
    per_limb,
    per_limb_key,
    super::PROTOCOL_VERSION,
    b"HasteBoots complete canonical-backend binary NAND PBS v10"
);
backend!(
    Shared,
    shared_radix,
    shared_key,
    11,
    b"HasteBoots complete canonical-backend binary NAND PBS v11"
);
backend!(
    ClassicalShared,
    shared_radix,
    shared_key,
    12,
    b"HasteBoots complete classical-profile binary NAND PBS v12"
);

pub(super) struct ClassicalGkr;
impl Mode for ClassicalGkr {
    const VERSION: u32 = 13;
    const DOMAIN: &'static [u8] =
        b"HasteBoots complete classical-profile binary NAND PBS v13 LogUp-GKR";
    const USE_JOINT_GROUPS: bool = true;
}
impl<F, EF, H, P> Stages<F, EF, H, P> for ClassicalGkr
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type Hadamard = relation::BatchedCanonicalRelationProof<F, P::MultiRootProof>;
    type Ntt = ntt::BatchedCanonicalProof<F, P::MultiRootProof>;
    type Decomposition = gkr_radix::Proof<F, EF, H::Output, P::MultiRootProof>;
    type Accumulator = acc::BatchedCanonicalProof<F, P::MultiRootProof>;
    type Monomial = mono::canonical::BatchedProof<F, H::Output, P::MultiRootProof>;
    type KeySwitch =
        gkr_key::BatchedProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>;
    fn hadamard(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[&CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Hadamard, Error> {
        relation::prove_batched_canonical::<F, H, P>(
            trans,
            shape,
            factors,
            &mut relation::ProverStatistics::default(),
        )
        .map_err(convert)
    }
    fn verify_hadamard(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Hadamard,
    ) -> Result<(), Error> {
        relation::verify_batched_canonical::<F, H, P>(trans, shape, factors, proof).map_err(convert)
    }
    fn ntt(
        trans: &mut Transcript<F>,
        shape: &ntt::Shape,
        co: &[CanonicalProverOracle<'_, F, H, P>],
        ev: &[CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Ntt, Error> {
        ntt::prove_batched_canonical::<F, H, P>(trans, shape, co, ev).map_err(convert)
    }
    fn verify_ntt(
        trans: &mut Transcript<F>,
        shape: &ntt::Shape,
        co: &[CanonicalVerifierOracle<'_, H::Output, P>],
        ev: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Ntt,
    ) -> Result<(), Error> {
        ntt::verify_batched_canonical::<F, H, P>(trans, shape, co, ev, proof).map_err(convert)
    }
    fn decompose<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        source: &CanonicalProverOracle<'_, F, H, P>,
        borrow: &P,
        helper: &P,
        digits: &[&CanonicalProverOracle<'_, F, H, P>],
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<Self::Decomposition, Error> {
        gkr_radix::prove_with_statistics::<F, EF, H, P, R>(
            trans, cfg, source, borrow, helper, digits, statistics, rng,
        )
        .map_err(convert)
    }
    fn verify_decomposition(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        source: &CanonicalVerifierOracle<'_, H::Output, P>,
        borrow: &P,
        helper: &P,
        digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Decomposition,
    ) -> Result<(), Error> {
        gkr_radix::verify::<F, EF, H, P>(trans, cfg, source, borrow, helper, digits, proof)
            .map_err(convert)
    }
    fn decompose_pair<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<Vec<Self::Decomposition>, Error> {
        Ok(vec![gkr_radix::prove_pair_with_statistics::<F, EF, H, P, R>(
            trans, cfg, sources, borrow, helper, digits, statistics, rng,
        )
        .map_err(convert)?])
    }
    fn verify_decomposition_pair(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
        proofs: &[Self::Decomposition],
    ) -> Result<(), Error> {
        if proofs.len() != 1 {
            return Err(error("merged decomposition proof count"));
        }
        gkr_radix::verify_pair::<F, EF, H, P>(trans, cfg, sources, borrow, helper, digits, &proofs[0])
            .map_err(convert)
    }
    fn accumulator(
        trans: &mut Transcript<F>,
        shape: &acc::Shape,
        initial: &[F],
        final_acc: &[F],
        sources: &[&CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Accumulator, Error> {
        acc::prove_batched_canonical::<F, H, P>(trans, shape, initial, final_acc, sources)
            .map_err(convert)
    }
    fn verify_accumulator(
        trans: &mut Transcript<F>,
        shape: &acc::Shape,
        initial: &[F],
        final_acc: &[F],
        sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Accumulator,
    ) -> Result<(), Error> {
        acc::verify_batched_canonical::<F, H, P>(trans, shape, initial, final_acc, sources, proof)
            .map_err(convert)
    }
    fn monomial<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
        rng: &mut R,
    ) -> Result<Self::Monomial, Error> {
        mono::canonical::prove_batched::<F, H, P, R>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            rng,
        )
        .map_err(convert)
    }
    fn verify_monomial(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Monomial,
    ) -> Result<(), Error> {
        mono::canonical::verify_batched::<F, H, P>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            proof,
        )
        .map_err(convert)
    }
    fn key_switch<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::canonical::ProverKey<F, H, P>,
        acc: &[F],
        a: &[F],
        b: F,
        coefficients: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<Self::KeySwitch, Error> {
        gkr_key::prove_batched::<F, EF, H, P, R>(trans, pp, key, acc, a, b, coefficients, rng)
            .map_err(convert)
    }
    fn verify_key_switch(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::ExpectedKey<H::Output>,
        acc: &[F],
        a: &[F],
        b: F,
        proof: &Self::KeySwitch,
    ) -> Result<(), Error> {
        gkr_key::verify_batched::<F, EF, H, P>(trans, pp, key, acc, a, b, proof).map_err(convert)
    }
}

pub(super) struct ClassicalGkrZk;
impl Mode for ClassicalGkrZk {
    const VERSION: u32 = 14;
    const DOMAIN: &'static [u8] =
        b"HasteBoots complete classical-profile binary NAND PBS v14 TrueZK LogUp-GKR";
    const USE_JOINT_GROUPS: bool = true;
}
impl<F, EF, H, P> Stages<F, EF, H, P> for ClassicalGkrZk
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type Hadamard = relation::BatchedCanonicalRelationProof<F, P::MultiRootProof>;
    type Ntt = ntt::BatchedCanonicalProof<F, P::MultiRootProof>;
    type Decomposition = gkr_radix::ZkProof<F, EF, H::Output, P::MultiRootProof>;
    type Accumulator = acc::BatchedCanonicalProof<F, P::MultiRootProof>;
    type Monomial = mono::canonical::BatchedProof<F, H::Output, P::MultiRootProof>;
    type KeySwitch =
        gkr_key::BatchedZkProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>;
    fn hadamard(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[&CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Hadamard, Error> {
        relation::prove_batched_canonical::<F, H, P>(
            trans,
            shape,
            factors,
            &mut relation::ProverStatistics::default(),
        )
        .map_err(convert)
    }
    fn verify_hadamard(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Hadamard,
    ) -> Result<(), Error> {
        relation::verify_batched_canonical::<F, H, P>(trans, shape, factors, proof).map_err(convert)
    }
    fn ntt(
        trans: &mut Transcript<F>,
        shape: &ntt::Shape,
        co: &[CanonicalProverOracle<'_, F, H, P>],
        ev: &[CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Ntt, Error> {
        ntt::prove_batched_canonical::<F, H, P>(trans, shape, co, ev).map_err(convert)
    }
    fn verify_ntt(
        trans: &mut Transcript<F>,
        shape: &ntt::Shape,
        co: &[CanonicalVerifierOracle<'_, H::Output, P>],
        ev: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Ntt,
    ) -> Result<(), Error> {
        ntt::verify_batched_canonical::<F, H, P>(trans, shape, co, ev, proof).map_err(convert)
    }
    fn decompose<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        source: &CanonicalProverOracle<'_, F, H, P>,
        borrow: &P,
        helper: &P,
        digits: &[&CanonicalProverOracle<'_, F, H, P>],
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<Self::Decomposition, Error> {
        gkr_radix::prove_zk_with_statistics::<F, EF, H, P, R>(
            trans, cfg, source, borrow, helper, digits, statistics, rng,
        )
        .map_err(convert)
    }
    fn verify_decomposition(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        source: &CanonicalVerifierOracle<'_, H::Output, P>,
        borrow: &P,
        helper: &P,
        digits: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Decomposition,
    ) -> Result<(), Error> {
        gkr_radix::verify_zk::<F, EF, H, P>(trans, cfg, source, borrow, helper, digits, proof)
            .map_err(convert)
    }
    fn decompose_pair<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<Vec<Self::Decomposition>, Error> {
        Ok(vec![
            gkr_radix::prove_pair_zk_with_statistics::<F, EF, H, P, R>(
                trans, cfg, sources, borrow, helper, digits, statistics, rng,
            )
            .map_err(convert)?,
        ])
    }
    fn verify_decomposition_pair(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
        proofs: &[Self::Decomposition],
    ) -> Result<(), Error> {
        if proofs.len() != 1 {
            return Err(error("merged zk decomposition proof count"));
        }
        gkr_radix::verify_pair_zk::<F, EF, H, P>(
            trans, cfg, sources, borrow, helper, digits, &proofs[0],
        )
        .map_err(convert)
    }
    fn accumulator(
        trans: &mut Transcript<F>,
        shape: &acc::Shape,
        initial: &[F],
        final_acc: &[F],
        sources: &[&CanonicalProverOracle<'_, F, H, P>],
    ) -> Result<Self::Accumulator, Error> {
        acc::prove_batched_canonical::<F, H, P>(trans, shape, initial, final_acc, sources)
            .map_err(convert)
    }
    fn verify_accumulator(
        trans: &mut Transcript<F>,
        shape: &acc::Shape,
        initial: &[F],
        final_acc: &[F],
        sources: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Accumulator,
    ) -> Result<(), Error> {
        acc::verify_batched_canonical::<F, H, P>(trans, shape, initial, final_acc, sources, proof)
            .map_err(convert)
    }
    fn monomial<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
        rng: &mut R,
    ) -> Result<Self::Monomial, Error> {
        mono::canonical::prove_batched::<F, H, P, R>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            rng,
        )
        .map_err(convert)
    }
    fn verify_monomial(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
        proof: &Self::Monomial,
    ) -> Result<(), Error> {
        mono::canonical::verify_batched::<F, H, P>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            proof,
        )
        .map_err(convert)
    }
    fn key_switch<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::canonical::ProverKey<F, H, P>,
        acc: &[F],
        a: &[F],
        b: F,
        coefficients: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<Self::KeySwitch, Error> {
        gkr_key::prove_batched_zk::<F, EF, H, P, R>(trans, pp, key, acc, a, b, coefficients, rng)
            .map_err(convert)
    }
    fn verify_key_switch(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::ExpectedKey<H::Output>,
        acc: &[F],
        a: &[F],
        b: F,
        proof: &Self::KeySwitch,
    ) -> Result<(), Error> {
        gkr_key::verify_batched_zk::<F, EF, H, P>(trans, pp, key, acc, a, b, proof).map_err(convert)
    }
}

/// Deferred-Role-0 stage adapter for Protocol-13 (`ClassicalGkr`) and Protocol-14 (`ClassicalGkrZk`).
pub(super) trait DeferredGkrStages<F, EF, H, P>: Mode
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type DeferredHadamard;
    type DeferredDecomposition;
    type DeferredMonomial;
    type DeferredKeySwitch;

    fn borrow_commitments(proof: &Self::DeferredDecomposition) -> &[Commitment<H::Output>];

    fn hadamard_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        bound_factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        eval_factors: &[&PackedTable<F>],
        helper: &P,
        rng: &mut R,
    ) -> Result<(Self::DeferredHadamard, relation::DeferredClaims<F>), Error>;

    fn verify_hadamard_deferred(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        helper: &P,
        proof: &Self::DeferredHadamard,
    ) -> Result<relation::DeferredClaims<F>, Error>;

    fn monomial_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
        helper: &P,
        rng: &mut R,
    ) -> Result<(Self::DeferredMonomial, relation::DeferredClaims<F>), Error>;

    fn verify_monomial_deferred(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
        helper: &P,
        proof: &Self::DeferredMonomial,
    ) -> Result<relation::DeferredClaims<F>, Error>;

    fn precompute_pair_borrows(
        _cfg: &decomp::Config,
        _num_vars: usize,
        _width: usize,
        _sources: [&PackedTable<F>; 2],
        _digits: [&[PackedTable<F>]; 2],
    ) -> Result<Option<Vec<PackedTable<F>>>, Error> {
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn decompose_pair_deferred_precommitted<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
        precommitted: Option<(Vec<Commitment<H::Output>>, Vec<P::State>)>,
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<
        (
            Self::DeferredDecomposition,
            Vec<P::State>,
            gkr_radix::DeferredPairClaims<F>,
        ),
        Error,
    > {
        debug_assert!(precommitted.is_none());
        Self::decompose_pair_deferred(
            trans,
            cfg,
            sources,
            borrow,
            helper,
            digits,
            borrow_layout,
            statistics,
            rng,
        )
    }

    fn decompose_pair_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<
        (
            Self::DeferredDecomposition,
            Vec<P::State>,
            gkr_radix::DeferredPairClaims<F>,
        ),
        Error,
    >;

    fn verify_decomposition_pair_deferred(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
        proof: &Self::DeferredDecomposition,
    ) -> Result<gkr_radix::DeferredPairClaims<F>, Error>;

    fn deferred_key_switch<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::canonical::ProverKey<F, H, P>,
        acc: &[F],
        a: &[F],
        b: F,
        coefficients: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<Self::DeferredKeySwitch, Error>;

    fn verify_deferred_key_switch(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::ExpectedKey<H::Output>,
        acc: &[F],
        a: &[F],
        b: F,
        proof: &Self::DeferredKeySwitch,
    ) -> Result<(), Error>;
}

impl<F, EF, H, P> DeferredGkrStages<F, EF, H, P> for ClassicalGkr
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type DeferredHadamard = relation::BatchedCanonicalRelationProof<F, ()>;
    type DeferredDecomposition = gkr_radix::MultProof<F, EF, H::Output, ()>;
    type DeferredMonomial = mono::canonical::VirtualDeferredProof<F>;
    type DeferredKeySwitch = gkr_key::DeferredProof<F, EF, H::Output, P::MultiRootProof>;

    fn borrow_commitments(proof: &Self::DeferredDecomposition) -> &[Commitment<H::Output>] {
        &proof.borrow_commitments
    }

    fn hadamard_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        bound_factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        eval_factors: &[&PackedTable<F>],
        _helper: &P,
        _rng: &mut R,
    ) -> Result<(Self::DeferredHadamard, relation::DeferredClaims<F>), Error> {
        relation::prove_deferred_virtual_canonical::<F, H, P>(
            trans,
            shape,
            bound_factors,
            eval_factors,
            &mut relation::ProverStatistics::default(),
        )
        .map_err(convert)
    }

    fn verify_hadamard_deferred(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        _helper: &P,
        proof: &Self::DeferredHadamard,
    ) -> Result<relation::DeferredClaims<F>, Error> {
        relation::verify_deferred_canonical::<F, H, P>(trans, shape, factors, proof)
            .map_err(convert)
    }

    fn monomial_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
        _helper: &P,
        _rng: &mut R,
    ) -> Result<(Self::DeferredMonomial, relation::DeferredClaims<F>), Error> {
        mono::canonical::prove_virtual_deferred::<F, H, P>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
        )
        .map_err(convert)
    }

    fn verify_monomial_deferred(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
        _helper: &P,
        proof: &Self::DeferredMonomial,
    ) -> Result<relation::DeferredClaims<F>, Error> {
        mono::canonical::verify_virtual_deferred::<F, H, P>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            proof,
        )
        .map_err(convert)
    }

    fn precompute_pair_borrows(
        cfg: &decomp::Config,
        num_vars: usize,
        width: usize,
        sources: [&PackedTable<F>; 2],
        digits: [&[PackedTable<F>]; 2],
    ) -> Result<Option<Vec<PackedTable<F>>>, Error> {
        gkr_radix::precompute_pair_borrow_tables::<F>(cfg, num_vars, width, sources, digits)
            .map(Some)
            .map_err(convert)
    }

    #[allow(clippy::too_many_arguments)]
    fn decompose_pair_deferred_precommitted<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
        precommitted: Option<(Vec<Commitment<H::Output>>, Vec<P::State>)>,
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<
        (
            Self::DeferredDecomposition,
            Vec<P::State>,
            gkr_radix::DeferredPairClaims<F>,
        ),
        Error,
    > {
        gkr_radix::prove_pair_deferred_precommitted_with_statistics::<F, EF, H, P, R>(
            trans,
            cfg,
            sources,
            borrow,
            helper,
            digits,
            borrow_layout,
            precommitted,
            statistics,
            rng,
        )
        .map_err(convert)
    }

    fn decompose_pair_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<
        (
            Self::DeferredDecomposition,
            Vec<P::State>,
            gkr_radix::DeferredPairClaims<F>,
        ),
        Error,
    > {
        gkr_radix::prove_pair_deferred_with_statistics::<F, EF, H, P, R>(
            trans,
            cfg,
            sources,
            borrow,
            helper,
            digits,
            borrow_layout,
            statistics,
            rng,
        )
        .map_err(convert)
    }

    fn verify_decomposition_pair_deferred(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
        proof: &Self::DeferredDecomposition,
    ) -> Result<gkr_radix::DeferredPairClaims<F>, Error> {
        gkr_radix::verify_pair_deferred::<F, EF, H, P>(
            trans, cfg, sources, borrow, helper, digits, proof,
        )
        .map_err(convert)
    }

    fn deferred_key_switch<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::canonical::ProverKey<F, H, P>,
        acc: &[F],
        a: &[F],
        b: F,
        coefficients: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<Self::DeferredKeySwitch, Error> {
        gkr_key::prove_deferred::<F, EF, H, P, R>(trans, pp, key, acc, a, b, coefficients, rng)
            .map_err(convert)
    }

    fn verify_deferred_key_switch(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::ExpectedKey<H::Output>,
        acc: &[F],
        a: &[F],
        b: F,
        proof: &Self::DeferredKeySwitch,
    ) -> Result<(), Error> {
        gkr_key::verify_deferred::<F, EF, H, P>(trans, pp, key, acc, a, b, proof).map_err(convert)
    }
}

impl<F, EF, H, P> DeferredGkrStages<F, EF, H, P> for ClassicalGkrZk
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    type DeferredHadamard = relation::ZkDeferredRelationProof<F, EF, H::Output>;
    type DeferredDecomposition = gkr_radix::CommittedZkProof<F, EF, H::Output, ()>;
    type DeferredMonomial = mono::canonical::VirtualZkDeferredProof<F, EF, H::Output>;
    type DeferredKeySwitch = gkr_key::DeferredZkProof<F, EF, H::Output, P::MultiRootProof>;

    fn borrow_commitments(proof: &Self::DeferredDecomposition) -> &[Commitment<H::Output>] {
        &proof.borrow_commitments
    }

    fn hadamard_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        bound_factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        eval_factors: &[&PackedTable<F>],
        helper: &P,
        rng: &mut R,
    ) -> Result<(Self::DeferredHadamard, relation::DeferredClaims<F>), Error> {
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        relation::prove_deferred_zk_virtual_canonical::<F, EF, H, P, R>(
            trans,
            shape,
            bound_factors,
            eval_factors,
            blowup,
            initial_queries,
            pow_bits,
            &mut relation::ProverStatistics::default(),
            rng,
        )
        .map_err(convert)
    }

    fn verify_hadamard_deferred(
        trans: &mut Transcript<F>,
        shape: &sumcheck::packed::PackedShape<F>,
        factors: &[CanonicalVerifierOracle<'_, H::Output, P>],
        helper: &P,
        proof: &Self::DeferredHadamard,
    ) -> Result<relation::DeferredClaims<F>, Error> {
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        relation::verify_deferred_zk_canonical::<F, EF, H, P>(
            trans,
            shape,
            factors,
            blowup,
            initial_queries,
            pow_bits,
            proof,
        )
        .map_err(convert)
    }

    fn monomial_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[&CanonicalProverOracle<'_, F, H, P>],
        helper: &P,
        rng: &mut R,
    ) -> Result<(Self::DeferredMonomial, relation::DeferredClaims<F>), Error> {
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        mono::canonical::prove_virtual_deferred_zk::<F, EF, H, P, R>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            blowup,
            initial_queries,
            pow_bits,
            rng,
        )
        .map_err(convert)
    }

    fn verify_monomial_deferred(
        trans: &mut Transcript<F>,
        plan: &mono::Plan,
        evaluation_parameters: &P,
        coefficients: &[CanonicalVerifierOracle<'_, H::Output, P>],
        helper: &P,
        proof: &Self::DeferredMonomial,
    ) -> Result<relation::DeferredClaims<F>, Error> {
        let (blowup, initial_queries, pow_bits) = helper.zk_mask_params();
        mono::canonical::verify_virtual_deferred_zk::<F, EF, H, P>(
            trans,
            plan,
            evaluation_parameters,
            coefficients,
            blowup,
            initial_queries,
            pow_bits,
            proof,
        )
        .map_err(convert)
    }

    fn decompose_pair_deferred<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalProverOracle<'_, F, H, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[&CanonicalProverOracle<'_, F, H, P>]; 2],
        borrow_layout: Option<&pcs::matrix_weighted::backend::LiftRowLayout>,
        statistics: &mut crate::packed_extension_lookup::ProverStatistics,
        rng: &mut R,
    ) -> Result<
        (
            Self::DeferredDecomposition,
            Vec<P::State>,
            gkr_radix::DeferredPairClaims<F>,
        ),
        Error,
    > {
        gkr_radix::prove_pair_deferred_committed_zk_with_statistics::<F, EF, H, P, R>(
            trans,
            cfg,
            sources,
            borrow,
            helper,
            digits,
            borrow_layout,
            statistics,
            rng,
        )
        .map_err(convert)
    }

    fn verify_decomposition_pair_deferred(
        trans: &mut Transcript<F>,
        cfg: &decomp::Config,
        sources: [&CanonicalVerifierOracle<'_, H::Output, P>; 2],
        borrow: &P,
        helper: &P,
        digits: [&[CanonicalVerifierOracle<'_, H::Output, P>]; 2],
        proof: &Self::DeferredDecomposition,
    ) -> Result<gkr_radix::DeferredPairClaims<F>, Error> {
        gkr_radix::verify_pair_deferred_committed_zk::<F, EF, H, P>(
            trans, cfg, sources, borrow, helper, digits, proof,
        )
        .map_err(convert)
    }

    fn deferred_key_switch<R: Rng + CryptoRng>(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::canonical::ProverKey<F, H, P>,
        acc: &[F],
        a: &[F],
        b: F,
        coefficients: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<Self::DeferredKeySwitch, Error> {
        gkr_key::prove_deferred_zk::<F, EF, H, P, R>(trans, pp, key, acc, a, b, coefficients, rng)
            .map_err(convert)
    }

    fn verify_deferred_key_switch(
        trans: &mut Transcript<F>,
        pp: &final_stage::Parameters<'_, P>,
        key: &ks::ExpectedKey<H::Output>,
        acc: &[F],
        a: &[F],
        b: F,
        proof: &Self::DeferredKeySwitch,
    ) -> Result<(), Error> {
        gkr_key::verify_deferred_zk::<F, EF, H, P>(trans, pp, key, acc, a, b, proof)
            .map_err(convert)
    }
}
