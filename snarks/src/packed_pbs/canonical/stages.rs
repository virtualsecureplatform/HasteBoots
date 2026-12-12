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
