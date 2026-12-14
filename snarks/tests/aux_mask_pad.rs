use algebra::{AbstractExtensionField, Field};
use helper::{FiatShamirTranscript, Transcript};
use num_traits::{One, Zero};
use pcs::whir;
use snarks::zk_aux::AuxZkProver;

#[test]
fn aux_committed_quartic_pad_at_limit() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::Sha512;

    let mut rng = StdRng::seed_from_u64(313);
    let mut replay = rng.clone();
    let mut aux = AuxZkProver::<F, E, Sha512>::new(15, 4, 106, 0, &mut rng).unwrap();
    let mut table: Vec<_> = (0..32768).map(|_| F::random(&mut replay)).collect();
    table[32264..32268].fill(F::zero());
    let (commitment, _) = whir::commit::<F, E, Sha512>(aux.params(), table.clone()).unwrap();
    assert_eq!(aux.aux_mask_root(), commitment.root);

    // Consume every usable word except the last extension element.
    let (first, previous) = aux.alloc_base(32260).unwrap();
    assert_eq!(first, 0);
    assert_eq!(previous, table[..32260]);
    let (offset, pad) = aux.alloc_ext().unwrap();
    assert_eq!(offset, 32260);
    assert_eq!(pad.as_base_slice(), &table[32260..32264]);
    assert!(aux.alloc_base(1).is_err());
    assert_eq!(aux.alloc_base(0).unwrap().0, 32264);
    assert_eq!(aux.aux_mask_root(), commitment.root);

    // Hold the fresh mask rows fixed to isolate the effect of the last pad.
    let params = whir::Parameters::<F, E>::new_zk(9, 4, 16, 0).unwrap();
    let n = 1 << params.num_vars;
    let row = (0..n).map(|_| F::random(&mut rng)).collect();
    let (root, state) = whir::commit::<F, E, Sha512>(&params, row).unwrap();
    let weights = vec![E::one(); n];
    let claim = E::dot_base(&weights, &state.evals);
    let witness_pad = E::from_base_slice(&previous[..4]);
    let masked = [claim + witness_pad];
    let transcript = || {
        let mut t = Transcript::<E>::new_classical_extension::<F>(&[37u8; 64]);
        t.append_message(
            b"HasteBoots Protocol-14 HVZK aux_mask root v1",
            &(aux.m_pad() as u64, aux.aux_mask_root()),
        );
        t
    };
    let prove = |mask_pad| {
        whir::prove_shared_multi_root_zk_blinded::<F, E, Sha512, _>(
            &params,
            &mut transcript(),
            &[&state],
            weights.clone(),
            &[claim],
            &masked,
            &[witness_pad],
            mask_pad,
            &mut rng.clone(),
        )
        .unwrap()
    };
    let unpadded = prove(E::zero()).0.zk_mask.unwrap();
    let (proof, eta, sigma) = prove(pad);
    let opening = proof.zk_mask.as_ref().unwrap();
    assert_eq!(opening.mask_tree_root, unpadded.mask_tree_root);
    assert_eq!(opening.mask_claim, unpadded.mask_claim + pad);
    assert_eq!(sigma, witness_pad + eta * pad);
    let checked = whir::verify_shared_multi_root_zk_blinded::<F, E, Sha512, _>(
        &params,
        &mut transcript(),
        &[root],
        &masked,
        sigma,
        &proof,
        |_| Ok(vec![E::one(); 1 << params.final_vars]),
    )
    .unwrap();
    assert_eq!(checked, eta);
}
