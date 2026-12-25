//! Deterministic serde fixture for FormalProof4FHE's WhirProofBytes.
//! The contents exercise field boundaries and serialization, not proof validity.
use algebra::{AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension4 as E};
use pcs::{
    matrix_weighted::whir::{
        DeferredLiftBlindedMultiMatrixProof, DeferredLiftMultiMatrixProof,
        DeferredPlainBlindedMultiMatrixProof, DeferredPlainMultiMatrixProof, LiftMultiMatrixProof,
        MultiRootProof,
    },
    utils::{hash::Digest512, merkle_tree::MerkleMultiProof},
    whir::{
        LiftExtMultiOpening, LiftMultiRootProof, LiftRoundProof, LiftZkOpening,
        SharedMultiRootProof, SharedZkMaskOpening, SumcheckPoly,
    },
};
use std::io::{self, Write};

fn digest(seed: u8) -> Digest512 {
    Digest512(std::array::from_fn(|i| seed.wrapping_add(i as u8)))
}

fn path(seed: u8) -> MerkleMultiProof<Digest512> {
    MerkleMultiProof {
        aux_hashes: vec![digest(seed), digest(seed + 1)],
    }
}

fn scalar(seed: u64) -> E {
    E::from_base_fn(|i| F::new(seed + i as u64))
}

fn checks(seed: u64, n: u64) -> Vec<SumcheckPoly<E>> {
    (0..n)
        .map(|i| SumcheckPoly {
            c0: scalar(seed + 12 * i),
            c1: scalar(seed + 12 * i + 4),
            c2: scalar(seed + 12 * i + 8),
        })
        .collect()
}

fn opening(seed: u8, n: u64) -> LiftExtMultiOpening<E, Digest512> {
    LiftExtMultiOpening {
        blocks: vec![(0..n).map(|j| scalar(1000 * seed as u64 + 4 * j)).collect()],
        multiproof: path(seed),
    }
}

fn main() -> io::Result<()> {
    let p = SharedMultiRootProof {
        tree_roots: (1..=4).map(digest).collect(),
        group_indices: vec![0, 250, 251, 65536],
        group_sizes: vec![1, 65535, 65536, u32::MAX],
        zk_mask: Some(SharedZkMaskOpening {
            mask_tree_root: digest(5),
            mask_claim: scalar(u64::MAX - 3),
            mask_blocks: vec![(0..16).map(|j| F::new(32 + j)).collect()],
            mask_multiproof: path(6),
        }),
        initial_sumcheck: checks(100, 2),
        base_blocks: (0..4)
            .map(|i| {
                vec![
                    (0..4)
                        .map(|j| F::new(0x1122334455667700 + 4 * i + j))
                        .collect(),
                ]
            })
            .collect(),
        base_multiproofs: (10..14).map(path).collect(),
        rounds: (0..3u8)
            .map(|i| LiftRoundProof {
                root: digest(20 + i),
                ood_eval: scalar(200 + i as u64 * 4),
                beep_extra_ood_evals: Vec::new(),
                beep_fold_halves: Vec::new(),
                ext_opening: (i != 0).then(|| opening(30 + i, 8)),
                sumcheck: checks(300 + 100 * i as u64, if i == 2 { 1 } else { 3 }),
                pow_nonce: [250, 251, 1 << 32][i as usize],
            })
            .collect(),
        final_poly: (0..64).map(|j| scalar(600 + 4 * j)).collect(),
        final_ext_opening: Some(opening(40, 2)),
        pow_nonce: u64::MAX,
    };
    let cfg = bincode::config::standard();
    let bytes = bincode::serde::encode_to_vec(&p, cfg).unwrap();
    let (copy, used): (SharedMultiRootProof<F, E, Digest512>, _) =
        bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
    assert_eq!(used, bytes.len());
    assert_eq!(bincode::serde::encode_to_vec(copy, cfg).unwrap(), bytes);
    io::stdout().write_all(&bytes)?;
    let mut plain = p.clone();
    plain.zk_mask = None;
    let rows = vec![vec![vec![F::new(73), F::new(74)]]];
    let cross = vec![vec![scalar(75), scalar(79)]];
    let lift = LiftMultiRootProof {
        tree_roots: vec![digest(41)],
        group_indices: vec![251],
        group_sizes: vec![65536],
        batch_deep_evals: vec![vec![scalar(83)]],
        batch_deep_evals_2: vec![vec![scalar(87)]],
        beep_extra_deep_evals: Vec::new(),
        initial_sumcheck: checks(91, 1),
        column_values: rows.clone(),
        column_multiproofs: vec![path(42)],
        rounds: vec![],
        final_poly: vec![scalar(103)],
        final_ext_opening: None,
        pow_nonce: 65536,
        zk_opening: None,
    };
    let blinded = LiftMultiRootProof {
        zk_opening: Some(LiftZkOpening {
            mask_tree_root: digest(43),
            mask_eval_claim: scalar(107),
            mask_deep_eval: scalar(111),
            mask_deep_eval_2: scalar(115),
            mask_extra_deep_evals: Vec::new(),
            combined_tail: vec![scalar(119), scalar(123)],
            mask_column_values: vec![vec![F::new(127)]],
            mask_multiproof: path(44),
            tail_evals: vec![scalar(128)],
            tail_batch_quotient: vec![scalar(132)],
        }),
        ..lift.clone()
    };
    let aux = snarks::zk_aux::AuxBatchProof {
        aux_mask_root: digest(45),
        gate_c_root: digest(46),
        y_lin_gate: scalar(196),
        gate_sumcheck: (0..2)
            .map(
                |i| snarks::packed_extension_lookup::canonical::gkr::CubicPoly {
                    c0: scalar(200 + 16 * i),
                    c1: scalar(204 + 16 * i),
                    c2: scalar(208 + 16 * i),
                    c3: scalar(212 + 16 * i),
                },
            )
            .collect(),
        gate_terminal: std::array::from_fn(|i| scalar(232 + 4 * i as u64)),
        cross_evals: (0..12).map(|i| scalar(248 + 4 * i)).collect(),
        shared_proof: p.clone(),
    };
    let cases = [
        MultiRootProof::Plain(plain.clone()),
        MultiRootProof::Lifted(LiftMultiMatrixProof {
            row_evals: rows.clone(),
            lift_proof: lift.clone(),
        }),
        MultiRootProof::DeferredPlain(DeferredPlainMultiMatrixProof {
            cross_evals: vec![scalar(136)],
            shared_proof: plain,
        }),
        MultiRootProof::DeferredLifted(DeferredLiftMultiMatrixProof {
            row_evals: vec![rows.clone()],
            cross_evals: cross.clone(),
            lift_proof: lift,
        }),
        MultiRootProof::DeferredPlainBlinded(DeferredPlainBlindedMultiMatrixProof {
            masked_cross_evals: (0..12).map(|j| scalar(140 + 4 * j)).collect(),
            sigma_otp: scalar(188),
            shared_proof: p,
        }),
        MultiRootProof::DeferredLiftedBlinded(DeferredLiftBlindedMultiMatrixProof {
            masked_row_evals: vec![rows],
            masked_cross_evals: cross,
            y_eval_otp: scalar(192),
            lift_proof: blinded,
        }),
    ];
    for case in cases {
        let bytes = bincode::serde::encode_to_vec(&case, cfg).unwrap();
        let (copy, used): (MultiRootProof<F, E, Digest512>, _) =
            bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
        assert_eq!(used, bytes.len());
        assert_eq!(bincode::serde::encode_to_vec(copy, cfg).unwrap(), bytes);
        io::stdout().write_all(&bytes)?;
    }
    let bytes = bincode::serde::encode_to_vec(&aux, cfg).unwrap();
    let (copy, used): (snarks::zk_aux::AuxBatchProof<F, E, Digest512>, _) =
        bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
    assert_eq!(used, bytes.len());
    assert_eq!(bincode::serde::encode_to_vec(copy, cfg).unwrap(), bytes);
    io::stdout().write_all(&bytes)
}
