//! Full-scale native 128-bit Goldilocks TFHE NAND PBS benchmark (`N = 1024, lwe = 728`)
//! comparing:
//!   1. End-to-end Protocol-12 `classical::prove` / `verify` with WHIR (`GoldilocksExtension4`, `B=4, t0=146`).
//!   2. 4-Role Joint-Tree Batched WHIR (`commit_batch` / `prove_joint_batch` / `verify_joint_batch`)
//!      at full native TFHE role dimensions (`m_0 = 21, 23, 11, 13`).

//! Build with `--features transcript-audit` to inspect verifier requests on
//! the v16 and v17 paths. For supported unmasked profiles it checks the
//! order and size of every effective draw, including child seeds and finishes.
//! Set HAYATE_AUDIT_PLAN to a file from FormalProof4FHE's HayatePlan.lean
//! to check a PQ128 schedule including zero-length type declarations.
//! For PQ128 SHAKE256, also recompute the evaluation-key columns and
//! compare the complete trees and slot descriptors to both openings.
//! Audit timings and peak memory include observation.

#[cfg(feature = "transcript-audit")]
#[path = "native_whir_pbs_benchmark/audit.rs"]
mod audit;

use algebra::{
    AbstractExtensionField, AsInto, Field, Goldilocks, GoldilocksExtension3, GoldilocksExtension4,
    GoldilocksExtension5, GoldilocksExtension6,
    utils::{Block, Prg},
};
use fhe_core::SecretKeyPack;
use pcs::{
    classical_profile::{Backend, ClassicalProfile, HashSuite, Role, Specification},
    utils::hash::{
        Blake3_256Hash, Blake3Hash, Digest512, Hash, Shake256_256Hash, Shake256Hash,
    },
};
use rand::{SeedableRng, rngs::StdRng};
use serde::{Serialize, de::DeserializeOwned};
use sha2::Sha512;
use snarks::packed_pbs::{self as pbs, canonical::classical};
use std::time::Instant;
use vfhe::{
    Decryptor, Encryptor,
    bfhe::{Evaluator, GOLDILOCKS_BINARY_128_BITS_PARAMETERS},
};

type F = Goldilocks;
type E3 = GoldilocksExtension3;
type E4 = GoldilocksExtension4;
type E5 = GoldilocksExtension5;
type E6 = GoldilocksExtension6;

fn peak_rss_mib() -> f64 {
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(kb_str) = rest.split_whitespace().next() {
                    if let Ok(kb) = kb_str.parse::<f64>() {
                        return kb / 1024.0;
                    }
                }
            }
        }
    }
    0.0
}

#[allow(clippy::too_many_arguments)]
fn run_benchmark_v16_with_hash<Ext, H>(
    ext_label: &str,
    hash_label: &str,
    hash_suite: HashSuite,
    width: usize,
    blowup: usize,
    queries: usize,
    pow_bits: usize,
    batch_gates: usize,
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
    H: Hash + Send + Sync,
    H::Output: Serialize + DeserializeOwned + 'static,
{
    let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let batchfold = std::env::args().any(|arg| arg == "--batchfold");
    let no_unit_cols = std::env::args().any(|arg| arg == "--no-unit-cols");
    let unit_cols = !no_unit_cols;
    println!(
        "=== Native 128-bit Goldilocks TFHE PBS v16 ({}, hash={}, N=1024, lwe=728, width={}, dims={:?}, B={}, t0={}, pow_bits={}, batchfold={}, unit_cols={}, gates={}) ===",
        ext_label,
        hash_label,
        width,
        dims,
        blowup,
        queries,
        pow_bits,
        batchfold,
        unit_cols,
        batch_gates
    );

    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, Ext>(specification)
        .unwrap()
        .with_hash_suite(hash_suite);
    let bundle = if pow_bits > 0 {
        profile
            .whir_parameters_with_pow_bits::<F, Ext>(pow_bits)
            .unwrap()
    } else {
        profile.whir_parameters::<F, Ext>().unwrap()
    };
    let bundle = if batchfold {
        bundle.with_batchfold().unwrap()
    } else {
        bundle
    };
    let bundle = if unit_cols {
        bundle.with_unit_columns().unwrap()
    } else {
        bundle
    };

    let native_params = *GOLDILOCKS_BINARY_128_BITS_PARAMETERS;
    let sk = SecretKeyPack::with_rng(native_params, Prg::from_seed(Block::from([42u8; 16])));
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    #[cfg(feature = "transcript-audit")]
    let track = batchfold && unit_cols && pow_bits == 0
        && matches!(Ext::D, 4 | 6)
        && unit_column_queries(blowup, Ext::D == 6) == Some(queries);
    #[cfg(feature = "transcript-audit")]
    let key_audit = (track && Ext::D == 6 && H::SUITE_ID == Shake256Hash::SUITE_ID).then(|| {
        audit::Preprocessing::begin(
            &bundle,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        )
    });
    let t_pre = Instant::now();
    let setup = classical::preprocess_gkr_with_hash::<F, Ext, H, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(941),
    )
    .unwrap();
    let pre_s = t_pre.elapsed().as_secs_f64();
    let expected = setup.verifier();
    #[cfg(feature = "transcript-audit")]
    let prepared = key_audit.map(audit::Preprocessing::finish);
    #[cfg(feature = "transcript-audit")]
    let (expected, checked_keys) = standalone_setup(&bundle, &evaluator, expected, prepared.is_some());
    println!(
        "[Native WHIR PBS v16] preprocess={:.2}s, peak_rss={:.1} MiB",
        pre_s,
        peak_rss_mib()
    );

    if batch_gates > 1 {
        let t_fhe_all = Instant::now();
        let mut pairs = Vec::with_capacity(batch_gates);
        let mut traces = Vec::with_capacity(batch_gates);
        for g in 0..batch_gates {
            let b0 = g & 1;
            let b1 = (g >> 1) & 1;
            let xg = encryptor.encrypt(b0.as_into());
            let yg = encryptor.encrypt(b1.as_into());
            let (og, trg) = evaluator.nand(&xg, &yg);
            let expected_val: <F as Field>::Value = (1usize - b0 * b1).as_into();
            assert_eq!(decryptor.decrypt_with_noise(&og).0, expected_val);
            pairs.push((xg, yg, og));
            traces.push(trg);
        }
        println!(
            "[Native WHIR v16 Batch-{} PBS] {}x TFHE NAND traces={:.1}ms ({:.1}ms/gate)",
            batch_gates,
            batch_gates,
            t_fhe_all.elapsed().as_secs_f64() * 1e3,
            t_fhe_all.elapsed().as_secs_f64() * 1e3 / (batch_gates as f64),
        );
        let statements: Vec<pbs::Statement<'_, F>> = pairs
            .iter()
            .map(|(xg, yg, og)| pbs::Statement {
                left_a: xg.a(),
                left_b: xg.b(),
                right_a: yg.a(),
                right_b: yg.b(),
                output_a: og.a(),
                output_b: og.b(),
            })
            .collect();
        let mut stats = pbs::ProverStatistics::default();
        let t_prove = Instant::now();
        let proof = classical::prove_batch_v16_with_hash_consuming::<F, Ext, H, _, _>(
            &bundle,
            &setup,
            &statements,
            traces,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::BatchedVirtualGkrProof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                H::Output,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        #[cfg(feature = "transcript-audit")]
        let audit = audit::VerifierAudit::start(track);
        let t_verify = Instant::now();
        classical::verify_batch_v16_with_hash::<F, Ext, H, _>(
            &bundle,
            &expected,
            &statements,
            &decoded,
        )
        .unwrap();
        let verify_s = t_verify.elapsed().as_secs_f64();
        #[cfg(feature = "transcript-audit")]
        {
            if track {
                audit.check_schedule(false, batch_gates, Ext::D, &bundle.roles()[0].whir().queries);
                if H::SUITE_ID == Shake256Hash::SUITE_ID {
                    audit.check_shake(&bundle, &expected, false, &statements, prepared.as_ref());
                }
            }
            audit.report();
        }
        #[cfg(feature = "transcript-audit")]
        if let Some(v) = checked_keys.as_ref() {
            let (obj, used) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
            assert_eq!(used, bytes.len());
            v.verify_pq128_batch(&statements, &obj).unwrap();
            assert!(v.verify_pq128_batch(&statements[..1], &obj).is_err());
            assert!(v.verify_pq128_batch(&vec![statements[0].clone(); 1025], &obj).is_err());
            println!("audit prepared=batch accepted=true invalid_rejected=true");
        }
        let mode_label = match (batchfold, unit_cols) {
            (true, true) => "v16 FusedBatch+VirtualCMux+UnitCols+BatchFold",
            (true, false) => "v16 FusedBatch+VirtualCMux+BatchFold",
            (false, true) => "v16 FusedBatch+VirtualCMux+UnitCols",
            (false, false) => "v16 FusedBatch+VirtualCMux",
        };
        println!(
            "[Native WHIR Batch-{} PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
            batch_gates,
            mode_label,
            hash_label,
            stats.preparation.as_secs_f64(),
            stats.hadamard.as_secs_f64(),
            stats.decomposition.as_secs_f64(),
            stats.canonical_lookup.preparation.as_secs_f64(),
            stats.canonical_lookup.sumcheck.as_secs_f64(),
            stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
            stats.accumulator.as_secs_f64(),
            stats.monomial.as_secs_f64(),
            stats.role0_opening.as_secs_f64(),
            stats.key_switch.as_secs_f64(),
        );
        println!(
            "[Native WHIR Batch-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            hash_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            bytes.len(),
            bytes.len() as f64 / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (bytes.len() as f64 / 1024.0) / (batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(1usize.as_into());
    let t_fhe = Instant::now();
    let (out, trace) = evaluator.nand(&x, &y);
    let fhe_ms = t_fhe.elapsed().as_secs_f64() * 1e3;
    let value: <F as Field>::Value = (1usize - 1usize * 1usize).as_into();
    assert_eq!(decryptor.decrypt_with_noise(&out).0, value);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };
    println!("[Native WHIR PBS v16] TFHE NAND trace={:.1}ms", fhe_ms);

    let mut stats = pbs::ProverStatistics::default();
    let t_prove = Instant::now();
    let proof = classical::prove_v16_with_hash_consuming::<F, Ext, H, _, _>(
        &bundle,
        &setup,
        &statement,
        trace,
        &mut StdRng::seed_from_u64(951),
        &mut stats,
    )
    .unwrap();
    let prove_s = t_prove.elapsed().as_secs_f64();
    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let (decoded, used): (
        classical::VirtualGkrProof<
            F,
            Ext,
            pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
            pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
            pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
            H::Output,
        >,
        usize,
    ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
    assert_eq!(used, bytes.len());
    #[cfg(feature = "transcript-audit")]
    let audit = audit::VerifierAudit::start(track);
    let t_verify = Instant::now();
    classical::verify_v16_with_hash::<F, Ext, H, _>(&bundle, &expected, &statement, &decoded)
        .unwrap();
    let verify_s = t_verify.elapsed().as_secs_f64();
    #[cfg(feature = "transcript-audit")]
    {
        if track {
            audit.check_schedule(false, 1, Ext::D, &bundle.roles()[0].whir().queries);
            if H::SUITE_ID == Shake256Hash::SUITE_ID {
                audit.check_shake(
                    &bundle,
                    &expected,
                    false,
                    std::slice::from_ref(&statement),
                    prepared.as_ref(),
                );
            }
        }
        audit.report();
    }
    #[cfg(feature = "transcript-audit")]
    if let Some(v) = checked_keys.as_ref() {
        let (obj, used) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        v.verify_pq128_direct(&statement, &obj).unwrap();
        let mut changed = statement.clone();
        changed.output_a = &[];
        assert!(v.verify_pq128_direct(&changed, &obj).is_err());
        println!("audit prepared=direct accepted=true invalid_rejected=true");
    }
    let mode_label = match (batchfold, unit_cols) {
        (true, true) => "v16 VirtualCMux+UnitCols+BatchFold",
        (true, false) => "v16 VirtualCMux+BatchFold",
        (false, true) => "v16 VirtualCMux+UnitCols",
        (false, false) => "v16 VirtualCMux",
    };
    println!(
        "[Native WHIR PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
        mode_label,
        hash_label,
        stats.preparation.as_secs_f64(),
        stats.hadamard.as_secs_f64(),
        stats.decomposition.as_secs_f64(),
        stats.canonical_lookup.preparation.as_secs_f64(),
        stats.canonical_lookup.sumcheck.as_secs_f64(),
        stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
        stats.accumulator.as_secs_f64(),
        stats.monomial.as_secs_f64(),
        stats.role0_opening.as_secs_f64(),
        stats.key_switch.as_secs_f64(),
    );
    println!(
        "[Native WHIR PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] preprocess={:.2}s, prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB), peak_rss={:.1} MiB",
        mode_label,
        ext_label,
        hash_label,
        blowup,
        queries,
        pow_bits,
        pre_s,
        prove_s,
        verify_s,
        bytes.len(),
        bytes.len() as f64 / (1024.0 * 1024.0),
        peak_rss_mib()
    );
}

fn run_benchmark_with_hash<Ext, H>(
    ext_label: &str,
    hash_label: &str,
    hash_suite: HashSuite,
    width: usize,
    blowup: usize,
    queries: usize,
    pow_bits: usize,
    use_zk: bool,
    use_v12: bool,
    batch_gates: usize,
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
    H: Hash<Output = Digest512> + Send + Sync,
{
    let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let batchfold = std::env::args().any(|arg| arg == "--batchfold");
    let qualification = "128-bit";
    println!(
        "=== Native {qualification} Goldilocks TFHE PBS ({}, hash={}, N=1024, lwe=728, width={}, dims={:?}, B={}, t0={}, pow_bits={}, zk={}, batchfold={}, gates={}) ===",
        ext_label, hash_label, width, dims, blowup, queries, pow_bits, use_zk, batchfold, batch_gates
    );

    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, Ext>(specification)
        .unwrap()
        .with_hash_suite(hash_suite);
    let bundle = if use_zk {
        profile.whir_parameters_zk::<F, Ext>(pow_bits).unwrap()
    } else if pow_bits > 0 {
        profile
            .whir_parameters_with_pow_bits::<F, Ext>(pow_bits)
            .unwrap()
    } else {
        profile.whir_parameters::<F, Ext>().unwrap()
    };

    let bundle = if batchfold {
        assert!(
            !use_zk && !use_v12,
            "--batchfold requires the non-hiding v13/v15 schedule"
        );
        bundle.with_batchfold().unwrap()
    } else {
        bundle
    };
    let bundle = if std::env::args().any(|arg| arg == "--unit-cols") {
        assert!(
            !use_zk && !use_v12,
            "--unit-cols requires a non-hiding WHIR schedule"
        );
        bundle.with_unit_columns().unwrap()
    } else {
        bundle
    };

    let native_params = *GOLDILOCKS_BINARY_128_BITS_PARAMETERS;
    let sk = SecretKeyPack::with_rng(native_params, Prg::from_seed(Block::from([42u8; 16])));
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let t_pre = Instant::now();
    let setup_v12 = if use_v12 {
        Some(
            classical::preprocess::<F, Ext, _, _>(
                &bundle,
                cfg.clone(),
                evaluator.binary_bootstrap_key().unwrap(),
                evaluator.rlwe_key_switching_key().unwrap().as_slice(),
                &mut StdRng::seed_from_u64(941),
            )
            .unwrap(),
        )
    } else {
        None
    };
    let setup_gkr = if !use_v12 {
        Some(
            classical::preprocess_gkr_with_hash::<F, Ext, H, _, _>(
                &bundle,
                cfg,
                evaluator.binary_bootstrap_key().unwrap(),
                evaluator.rlwe_key_switching_key().unwrap().as_slice(),
                &mut StdRng::seed_from_u64(941),
            )
            .unwrap(),
        )
    } else {
        None
    };
    let pre_s = t_pre.elapsed().as_secs_f64();
    let expected = if let Some(ref s) = setup_v12 {
        s.verifier()
    } else {
        setup_gkr.as_ref().unwrap().verifier()
    };
    println!(
        "[Native WHIR PBS] preprocess={:.2}s, peak_rss={:.1} MiB",
        pre_s,
        peak_rss_mib()
    );

    if batch_gates > 1 {
        assert!(
            !use_v12 && !use_zk,
            "--batch <K> currently targets non-hiding v13/v15"
        );
        let t_fhe_all = Instant::now();
        let mut pairs = Vec::with_capacity(batch_gates);
        let mut traces = Vec::with_capacity(batch_gates);
        for g in 0..batch_gates {
            let b0 = g & 1;
            let b1 = (g >> 1) & 1;
            let xg = encryptor.encrypt(b0.as_into());
            let yg = encryptor.encrypt(b1.as_into());
            let (og, trg) = evaluator.nand(&xg, &yg);
            let expected_val: <F as Field>::Value = (1usize - b0 * b1).as_into();
            assert_eq!(decryptor.decrypt_with_noise(&og).0, expected_val);
            pairs.push((xg, yg, og));
            traces.push(trg);
        }
        println!(
            "[Native WHIR Batch-{} PBS] {}x TFHE NAND traces={:.1}ms ({:.1}ms/gate)",
            batch_gates,
            batch_gates,
            t_fhe_all.elapsed().as_secs_f64() * 1e3,
            t_fhe_all.elapsed().as_secs_f64() * 1e3 / (batch_gates as f64),
        );
        let statements: Vec<pbs::Statement<'_, F>> = pairs
            .iter()
            .map(|(xg, yg, og)| pbs::Statement {
                left_a: xg.a(),
                left_b: xg.b(),
                right_a: yg.a(),
                right_b: yg.b(),
                output_a: og.a(),
                output_b: og.b(),
            })
            .collect();
        let setup = setup_gkr.as_ref().unwrap();
        let mut stats = pbs::ProverStatistics::default();
        let t_prove = Instant::now();
        let proof = classical::prove_batch_gkr_with_hash_consuming::<F, Ext, H, _, _>(
            &bundle,
            setup,
            &statements,
            traces,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::BatchedGkrProof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let t_verify = Instant::now();
        classical::verify_batch_gkr_with_hash::<F, Ext, H, _>(
            &bundle,
            &expected,
            &statements,
            &decoded,
        )
        .unwrap();
        let verify_s = t_verify.elapsed().as_secs_f64();
        let mode_label = if batchfold {
            "v15 SharedKey-Batch+BatchFold+LiftWHIR+VirtualNTT+Mult-GKR"
        } else {
            "v15 SharedKey-Batch+LiftWHIR+VirtualNTT+Mult-GKR"
        };
        println!(
            "[Native WHIR Batch-{} PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
            batch_gates,
            mode_label,
            hash_label,
            stats.preparation.as_secs_f64(),
            stats.hadamard.as_secs_f64(),
            stats.decomposition.as_secs_f64(),
            stats.canonical_lookup.preparation.as_secs_f64(),
            stats.canonical_lookup.sumcheck.as_secs_f64(),
            stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
            stats.accumulator.as_secs_f64(),
            stats.monomial.as_secs_f64(),
            stats.role0_opening.as_secs_f64(),
            stats.key_switch.as_secs_f64(),
        );
        println!(
            "[Native WHIR Batch-{} PBS ({}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            bytes.len(),
            bytes.len() as f64 / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (bytes.len() as f64 / 1024.0) / (batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(1usize.as_into());
    let t_fhe = Instant::now();
    let (out, trace) = evaluator.nand(&x, &y);
    let fhe_ms = t_fhe.elapsed().as_secs_f64() * 1e3;
    let value: <F as Field>::Value = (1usize - 1usize * 1usize).as_into();
    assert_eq!(decryptor.decrypt_with_noise(&out).0, value);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };
    println!("[Native WHIR PBS] TFHE NAND trace={:.1}ms", fhe_ms);

    let mut stats = pbs::ProverStatistics::default();
    let (prove_s, bytes, verify_s, mode_label) = if let Some(ref setup) = setup_v12 {
        let t_prove = Instant::now();
        let proof = classical::prove_with_statistics::<F, Ext, _, _>(
            &bundle,
            setup,
            &statement,
            &trace,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();
        drop(trace);
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::Proof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let t_verify = Instant::now();
        classical::verify::<F, Ext, _>(&bundle, &expected, &statement, &decoded).unwrap();
        (prove_s, bytes, t_verify.elapsed().as_secs_f64(), "v12 LiftWHIR")
    } else if use_zk {
        let setup = setup_gkr.as_ref().unwrap();
        let t_prove = Instant::now();
        let proof = classical::prove_gkr_zk_with_hash_consuming::<F, Ext, H, _, _>(
            &bundle,
            setup,
            &statement,
            trace,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::GkrZkProof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let t_verify = Instant::now();
        classical::verify_gkr_zk_with_hash::<F, Ext, H, _>(&bundle, &expected, &statement, &decoded)
            .unwrap();
        (
            prove_s,
            bytes,
            t_verify.elapsed().as_secs_f64(),
            "v14 LiftWHIR+VirtualNTT+LogUp-GKR+TrueZK",
        )
    } else {
        let setup = setup_gkr.as_ref().unwrap();
        let t_prove = Instant::now();
        let proof = classical::prove_gkr_with_hash_consuming::<F, Ext, H, _, _>(
            &bundle,
            setup,
            &statement,
            trace,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::GkrProof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::Proof<F, Ext, Digest512>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let t_verify = Instant::now();
        classical::verify_gkr_with_hash::<F, Ext, H, _>(&bundle, &expected, &statement, &decoded)
            .unwrap();
        (
            prove_s,
            bytes,
            t_verify.elapsed().as_secs_f64(),
            if batchfold {
                "v13+ BatchFold+LiftWHIR+VirtualNTT+Mult-GKR"
            } else {
                "v13 LiftWHIR+VirtualNTT+LogUp-GKR"
            },
        )
    };
    println!(
        "[Native WHIR PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, ntt={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, commit={:.2}s, sumcheck={:.2}s, term={:.2}s, open={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
        mode_label,
        hash_label,
        stats.preparation.as_secs_f64(),
        stats.hadamard.as_secs_f64(),
        stats.ntt.as_secs_f64(),
        stats.decomposition.as_secs_f64(),
        stats.canonical_lookup.preparation.as_secs_f64(),
        stats.canonical_lookup.commitment.as_secs_f64(),
        stats.canonical_lookup.sumcheck.as_secs_f64(),
        stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
        stats.canonical_lookup.openings.as_secs_f64(),
        stats.accumulator.as_secs_f64(),
        stats.monomial.as_secs_f64(),
        stats.role0_opening.as_secs_f64(),
        stats.key_switch.as_secs_f64(),
    );

    println!(
        "[Native WHIR PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] preprocess={:.2}s, prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB), peak_rss={:.1} MiB",
        mode_label,
        ext_label,
        hash_label,
        blowup,
        queries,
        pow_bits,
        pre_s,
        prove_s,
        verify_s,
        bytes.len(),
        bytes.len() as f64 / (1024.0 * 1024.0),
        peak_rss_mib()
    );
}

#[allow(clippy::too_many_arguments)]
fn run_benchmark_v17_with_hash<Ext, H>(
    ext_label: &str,
    hash_label: &str,
    hash_suite: HashSuite,
    width: usize,
    blowup: usize,
    queries: usize,
    pow_bits: usize,
    batch_gates: usize,
    use_wired: bool,
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
    H: Hash + Send + Sync,
    H::Output: Serialize + DeserializeOwned + 'static,
{
    let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let batchfold = std::env::args().any(|arg| arg == "--batchfold");
    let unit_cols = !std::env::args().any(|arg| arg == "--no-unit-cols");
    let use_beep = std::env::args().any(|arg| arg == "--beep");
    println!(
        "=== Native 128-bit Goldilocks TFHE PBS v17 (PrefixAcc+FusedMono, {}, hash={}, N=1024, lwe=728, width={}, dims={:?}, B={}, t0={}, pow_bits={}, batchfold={}, unit_cols={}, beep={}, wired={}, gates={}) ===",
        ext_label,
        hash_label,
        width,
        dims,
        blowup,
        queries,
        pow_bits,
        batchfold,
        unit_cols,
        use_beep,
        use_wired,
        batch_gates
    );

    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, Ext>(specification)
        .unwrap()
        .with_hash_suite(hash_suite);
    let bundle = if pow_bits > 0 {
        profile
            .whir_parameters_with_pow_bits::<F, Ext>(pow_bits)
            .unwrap()
    } else {
        profile.whir_parameters::<F, Ext>().unwrap()
    };
    let bundle = if batchfold {
        bundle.with_batchfold().unwrap()
    } else {
        bundle
    };
    let bundle = if unit_cols {
        bundle.with_unit_columns().unwrap()
    } else {
        bundle
    };
    let bundle = if use_beep {
        bundle.with_beep(5).unwrap()
    } else {
        bundle
    };

    let native_params = *GOLDILOCKS_BINARY_128_BITS_PARAMETERS;
    let sk = SecretKeyPack::with_rng(native_params, Prg::from_seed(Block::from([42u8; 16])));
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    #[cfg(feature = "transcript-audit")]
    let track = batchfold && unit_cols && pow_bits == 0 && !use_beep
        && matches!(Ext::D, 4 | 6)
        && unit_column_queries(blowup, Ext::D == 6) == Some(queries);
    #[cfg(feature = "transcript-audit")]
    let key_audit = (track && Ext::D == 6 && H::SUITE_ID == Shake256Hash::SUITE_ID).then(|| {
        audit::Preprocessing::begin(
            &bundle,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        )
    });
    let t_pre = Instant::now();
    let setup = classical::preprocess_gkr_with_hash::<F, Ext, H, _, _>(
        &bundle,
        cfg.clone(),
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(941),
    )
    .unwrap();
    let pre_s = t_pre.elapsed().as_secs_f64();
    let expected = setup.verifier();
    #[cfg(feature = "transcript-audit")]
    let prepared = key_audit.map(audit::Preprocessing::finish);
    #[cfg(feature = "transcript-audit")]
    let (expected, checked_keys) = standalone_setup(&bundle, &evaluator, expected, prepared.is_some());
    println!(
        "[Native WHIR PBS v17] preprocess={:.2}s, peak_rss={:.1} MiB",
        pre_s,
        peak_rss_mib()
    );

    let mode_label = match (batchfold, unit_cols, use_wired) {
        (true, true, true) => "v17 Wired+PrefixAcc+FusedMono+UnitCols+BatchFold",
        (true, true, false) => "v17 PrefixAcc+FusedMono+UnitCols+BatchFold",
        (true, false, true) => "v17 Wired+PrefixAcc+FusedMono+BatchFold",
        (true, false, false) => "v17 PrefixAcc+FusedMono+BatchFold",
        (false, true, true) => "v17 Wired+PrefixAcc+FusedMono+UnitCols",
        (false, true, false) => "v17 PrefixAcc+FusedMono+UnitCols",
        (false, false, true) => "v17 Wired+PrefixAcc+FusedMono",
        (false, false, false) => "v17 PrefixAcc+FusedMono",
    };

    if use_wired {
        use classical::{WireRef, WiredProgram};
        let in0 = encryptor.encrypt(1usize.as_into());
        let in1 = encryptor.encrypt(0usize.as_into());
        let mut cur_bit = 1usize;
        let mut cur_ct = in0.clone();
        let mut gates = Vec::with_capacity(batch_gates);
        let mut gate_outputs = Vec::with_capacity(batch_gates);
        let mut traces = Vec::with_capacity(batch_gates);
        let t_fhe = Instant::now();
        for g in 0..batch_gates {
            let (rhs_ref, rhs_bit, rhs_ct) = if g % 2 == 0 {
                (WireRef::ProgramInput(1), 0usize, &in1)
            } else {
                (WireRef::ProgramInput(0), 1usize, &in0)
            };
            let lhs_ref = if g == 0 {
                WireRef::ProgramInput(0)
            } else {
                WireRef::GateOutput(g - 1)
            };
            let (out, trace) = evaluator.nand(&cur_ct, rhs_ct);
            cur_bit = 1 - cur_bit * rhs_bit;
            assert_eq!(decryptor.decrypt_with_noise(&out).0, cur_bit.as_into());
            gates.push((lhs_ref, rhs_ref));
            gate_outputs.push((out.a().to_vec(), out.b()));
            traces.push(trace);
            cur_ct = out;
        }
        let fhe_ms = t_fhe.elapsed().as_secs_f64() * 1e3;
        println!(
            "[Native WHIR v17 Wired-{} PBS] {}x dependent TFHE NAND traces={:.1}ms ({:.1}ms/gate)",
            batch_gates,
            batch_gates,
            fhe_ms,
            fhe_ms / (batch_gates as f64)
        );
        let final_out = gate_outputs.last().unwrap().clone();
        let program = WiredProgram {
            inputs: vec![
                (in0.a().to_vec(), in0.b()),
                (in1.a().to_vec(), in1.b()),
            ],
            gates,
            output_gates: vec![batch_gates - 1],
            outputs: vec![final_out],
        };
        let mut stats = pbs::ProverStatistics::default();
        let t_prove = Instant::now();
        let proof = classical::prove_wired_v17_with_hash_consuming::<F, Ext, H, _, _>(
            &bundle,
            &setup,
            &program,
            gate_outputs,
            traces,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::WiredPrefixVirtualGkrProof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                H::Output,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        #[cfg(feature = "transcript-audit")]
        let audit = audit::VerifierAudit::start(track);
        let t_verify = Instant::now();
        classical::verify_wired_v17_with_hash::<F, Ext, H, _>(
            &bundle, &expected, &program, &decoded,
        )
        .unwrap();
        let verify_s = t_verify.elapsed().as_secs_f64();
        #[cfg(feature = "transcript-audit")]
        {
            if track {
                audit.check_schedule(true, batch_gates, Ext::D, &bundle.roles()[0].whir().queries);
                if H::SUITE_ID == Shake256Hash::SUITE_ID {
                    let statements = audit::resolve(&program, &decoded.gate_outputs).unwrap();
                    audit.check_shake(
                        &bundle, &expected, true, &statements, prepared.as_ref(),
                    );
                    audit.export_wires(&program, &decoded.gate_outputs);
                }
            }
            audit.report();
        }
        #[cfg(feature = "transcript-audit")]
        if let Some(v) = checked_keys.as_ref() {
            let (obj, used) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
            assert_eq!(used, bytes.len());
            v.verify_pq128_wired(&program, &obj).unwrap();
            let mut bad = program.clone();
            bad.gates.clear();
            assert!(v.verify_pq128_wired(&bad, &obj).is_err());
            bad.gates.resize(1025, program.gates[0].clone());
            assert!(v.verify_pq128_wired(&bad, &obj).is_err());
            println!("audit prepared=wired accepted=true invalid_rejected=true");
        }
        println!(
            "[Native WHIR Wired-{} PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
            batch_gates,
            mode_label,
            hash_label,
            stats.preparation.as_secs_f64(),
            stats.hadamard.as_secs_f64(),
            stats.decomposition.as_secs_f64(),
            stats.canonical_lookup.preparation.as_secs_f64(),
            stats.canonical_lookup.sumcheck.as_secs_f64(),
            stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
            stats.accumulator.as_secs_f64(),
            stats.monomial.as_secs_f64(),
            stats.role0_opening.as_secs_f64(),
            stats.key_switch.as_secs_f64(),
        );
        println!(
            "[Native WHIR Wired-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            hash_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            bytes.len(),
            bytes.len() as f64 / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (bytes.len() as f64 / 1024.0) / (batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    let mut xs = Vec::with_capacity(batch_gates);
    let mut ys = Vec::with_capacity(batch_gates);
    let mut outs = Vec::with_capacity(batch_gates);
    let mut traces = Vec::with_capacity(batch_gates);
    let t_fhe = Instant::now();
    for g in 0..batch_gates {
        let lb = g & 1;
        let rb = (g >> 1) & 1;
        let x = encryptor.encrypt(lb.as_into());
        let y = encryptor.encrypt(rb.as_into());
        let (out, trace) = evaluator.nand(&x, &y);
        let value: <F as Field>::Value = (1usize - lb * rb).as_into();
        assert_eq!(decryptor.decrypt_with_noise(&out).0, value);
        xs.push(x);
        ys.push(y);
        outs.push(out);
        traces.push(trace);
    }
    let fhe_ms = t_fhe.elapsed().as_secs_f64() * 1e3;
    println!(
        "[Native WHIR v17 Batch-{} PBS] {}x TFHE NAND traces={:.1}ms ({:.1}ms/gate)",
        batch_gates,
        batch_gates,
        fhe_ms,
        fhe_ms / (batch_gates as f64)
    );
    let statements: Vec<pbs::Statement<'_, F>> = (0..batch_gates)
        .map(|g| pbs::Statement {
            left_a: xs[g].a(),
            left_b: xs[g].b(),
            right_a: ys[g].a(),
            right_b: ys[g].b(),
            output_a: outs[g].a(),
            output_b: outs[g].b(),
        })
        .collect();
    let mut stats = pbs::ProverStatistics::default();
    let t_prove = Instant::now();
    let proof = classical::prove_v17_with_hash_consuming::<F, Ext, H, _, _>(
        &bundle,
        &setup,
        &statements,
        traces,
        &mut StdRng::seed_from_u64(951),
        &mut stats,
    )
    .unwrap();
    let prove_s = t_prove.elapsed().as_secs_f64();
    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let (decoded, used): (
        classical::PrefixVirtualGkrProof<
            F,
            Ext,
            pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
            pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
            pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
            H::Output,
        >,
        usize,
    ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
    assert_eq!(used, bytes.len());
    #[cfg(feature = "transcript-audit")]
    let audit = audit::VerifierAudit::start(track);
    let t_verify = Instant::now();
    classical::verify_v17_with_hash::<F, Ext, H, _>(&bundle, &expected, &statements, &decoded)
        .unwrap();
    let verify_s = t_verify.elapsed().as_secs_f64();
    #[cfg(feature = "transcript-audit")]
    {
        if track {
            audit.check_schedule(true, batch_gates, Ext::D, &bundle.roles()[0].whir().queries);
            if H::SUITE_ID == Shake256Hash::SUITE_ID {
                audit.check_shake(&bundle, &expected, true, &statements, prepared.as_ref());
            }
        }
        audit.report();
    }
    #[cfg(feature = "transcript-audit")]
    if let Some(v) = checked_keys.as_ref() {
        let (obj, used) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        v.verify_pq128_prefix(&statements, &obj).unwrap();
        assert!(v.verify_pq128_prefix(&[], &obj).is_err());
        assert!(v.verify_pq128_prefix(&vec![statements[0].clone(); 1025], &obj).is_err());
        println!("audit prepared=prefix accepted=true invalid_rejected=true");
    }
    println!(
        "[Native WHIR Batch-{} PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
        batch_gates,
        mode_label,
        hash_label,
        stats.preparation.as_secs_f64(),
        stats.hadamard.as_secs_f64(),
        stats.decomposition.as_secs_f64(),
        stats.canonical_lookup.preparation.as_secs_f64(),
        stats.canonical_lookup.sumcheck.as_secs_f64(),
        stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
        stats.accumulator.as_secs_f64(),
        stats.monomial.as_secs_f64(),
        stats.role0_opening.as_secs_f64(),
        stats.key_switch.as_secs_f64(),
    );
    println!(
        "[Native WHIR Batch-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
        batch_gates,
        mode_label,
        ext_label,
        hash_label,
        blowup,
        queries,
        pow_bits,
        prove_s,
        verify_s,
        bytes.len(),
        bytes.len() as f64 / (1024.0 * 1024.0),
        prove_s / (batch_gates as f64),
        verify_s / (batch_gates as f64),
        (bytes.len() as f64 / 1024.0) / (batch_gates as f64),
        peak_rss_mib(),
    );
}

#[allow(clippy::too_many_arguments)]
fn run_benchmark_v18_with_hash<Ext, H>(
    ext_label: &str,
    hash_label: &str,
    hash_suite: HashSuite,
    width: usize,
    blowup: usize,
    queries: usize,
    pow_bits: usize,
    use_zk: bool,
    batch_gates: usize,
    use_wired: bool,
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
    H: Hash + Send + Sync,
    H::Output: Serialize + DeserializeOwned,
{
    let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let batchfold = std::env::args().any(|arg| arg == "--batchfold");
    let unit_cols = !use_zk && !std::env::args().any(|arg| arg == "--no-unit-cols");
    let use_beep = std::env::args().any(|arg| arg == "--beep");
    let use_zero_wire = std::env::args().any(|arg| arg == "--zero-wire");
    let use_private_plaintext = std::env::args().any(|arg| arg == "--private-plaintext");
    let use_private_circuit = std::env::args().any(|arg| arg == "--private-circuit");
    let use_private_lut = std::env::args().any(|arg| arg == "--private-lut");
    println!(
        "=== Native 128-bit Goldilocks TFHE PBS v18 (HypercubeStack, {}, hash={}, N=1024, lwe=728, width={}, dims={:?}, B={}, t0={}, pow_bits={}, zk={}, batchfold={}, unit_cols={}, beep={}, wired={}, zero_wire={}, private_pt={}, private_circuit={}, private_lut={}, gates={}) ===",
        ext_label,
        hash_label,
        width,
        dims,
        blowup,
        queries,
        pow_bits,
        use_zk,
        batchfold,
        unit_cols,
        use_beep,
        use_wired,
        use_zero_wire,
        use_private_plaintext,
        use_private_circuit,
        use_private_lut,
        batch_gates
    );

    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, Ext>(specification)
        .unwrap()
        .with_hash_suite(hash_suite);
    let bundle = if use_zk {
        let zk_b = profile.whir_parameters_zk::<F, Ext>(pow_bits).unwrap();
        let zk_b = if batchfold {
            zk_b.with_batchfold().unwrap()
        } else {
            zk_b
        };
        if use_beep {
            zk_b.with_beep(5).unwrap()
        } else {
            zk_b
        }
    } else {
        let base = if pow_bits > 0 {
            profile
                .whir_parameters_with_pow_bits::<F, Ext>(pow_bits)
                .unwrap()
        } else {
            profile.whir_parameters::<F, Ext>().unwrap()
        };
        let b = if batchfold {
            base.with_batchfold().unwrap()
        } else {
            base
        };
        let b = if unit_cols {
            b.with_unit_columns().unwrap()
        } else {
            b
        };
        if use_beep {
            b.with_beep(5).unwrap()
        } else {
            b
        }
    };

    let native_params = *GOLDILOCKS_BINARY_128_BITS_PARAMETERS;
    let sk = SecretKeyPack::with_rng(native_params, Prg::from_seed(Block::from([42u8; 16])));
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let t_pre = Instant::now();
    let setup = classical::preprocess_v18_with_hash::<F, Ext, H, _, _>(
        &bundle,
        cfg.clone(),
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(941),
    )
    .unwrap();
    let pre_s = t_pre.elapsed().as_secs_f64();
    let expected = setup.verifier();
    println!(
        "[Native WHIR PBS v18] preprocess={:.2}s, peak_rss={:.1} MiB",
        pre_s,
        peak_rss_mib()
    );

    let mode_label = match (use_zk, batchfold, unit_cols, use_wired) {
        (true, true, _, true) => "v18 ZK+GeneralWired+Hypercube+ZkBatchFold",
        (true, true, _, false) => "v18 ZK+Hypercube+ZkBatchFold",
        (true, false, _, true) => "v18 ZK+GeneralWired+Hypercube",
        (true, false, _, false) => "v18 ZK+Hypercube",
        (false, true, true, true) => "v18 GeneralWired+Hypercube+UnitCols+BatchFold",
        (false, true, true, false) => "v18 Hypercube+UnitCols+BatchFold",
        (false, true, false, true) => "v18 GeneralWired+Hypercube+BatchFold",
        (false, true, false, false) => "v18 Hypercube+BatchFold",
        (false, false, true, true) => "v18 GeneralWired+Hypercube+UnitCols",
        (false, false, true, false) => "v18 Hypercube+UnitCols",
        (false, false, false, true) => "v18 GeneralWired+Hypercube",
        (false, false, false, false) => "v18 Hypercube",
    };

    if use_private_lut {
        use classical::{
            PrivateLutGate, PrivateLutZeroWireProgram, ServerPrivateLutWitness,
        };
        let lut_pool = vec![
            evaluator.nand_lut_coeffs(),
            evaluator.and_majority_lut_coeffs(),
            evaluator.or_lut_coeffs(),
            evaluator.nor_lut_coeffs(),
        ];
        let delta_val: u64 = fhe_core::encode(
            1u64,
            evaluator.parameters().lwe_plain_modulus(),
            evaluator.parameters().lwe_cipher_modulus_value(),
        );
        let delta = F::new(delta_val);
        let one = F::from(1usize);
        let c0 = encryptor.encrypt(1usize.as_into());
        let c1 = encryptor.encrypt(0usize.as_into());
        let num_priv_in = 8usize;
        let priv_ms: Vec<u8> = (0..num_priv_in).map(|i| (i % 2) as u8).collect();
        let noiseless_cts: Vec<fhe_core::LWECiphertext<F>> = priv_ms
            .iter()
            .map(|&m| fhe_core::LWECiphertext::new(vec![F::from(0usize); 728], delta * F::from(m as usize)))
            .collect();

        let mut cur_bit = 1usize;
        let mut cur_ct = c0.clone();
        let mut gates = Vec::with_capacity(batch_gates);
        let mut private_luts = Vec::with_capacity(batch_gates);
        let mut gate_outputs = Vec::with_capacity(batch_gates);
        let mut builder =
            classical::new_v18_streaming_builder(&bundle, &setup, batch_gates).unwrap();
        let mut fhe_dur = std::time::Duration::ZERO;
        let mut ingest_dur = std::time::Duration::ZERO;
        for g in 0..batch_gates {
            let pi = g % num_priv_in;
            let rhs_bit = priv_ms[pi] as usize;
            let in_ct = cur_ct.add_component_wise_ref(&noiseless_cts[pi]);
            let lut_id = g % lut_pool.len();
            let lut_poly = lut_pool[lut_id].clone();
            let t0 = Instant::now();
            let (out, trace) =
                evaluator.bootstrap(in_ct, algebra::Polynomial::new(lut_poly.clone()));
            fhe_dur += t0.elapsed();
            cur_bit = match lut_id {
                0 => 1 - (cur_bit & rhs_bit),
                1 => cur_bit & rhs_bit,
                2 => cur_bit | rhs_bit,
                _ => 1 - (cur_bit | rhs_bit),
            };
            assert_eq!(decryptor.decrypt_with_noise(&out).0, cur_bit as u64);
            let t1 = Instant::now();
            builder.push_trace(trace).unwrap();
            ingest_dur += t1.elapsed();
            gates.push(PrivateLutGate {
                pub_input_terms: if g == 0 { vec![(0, one)] } else { vec![] },
                priv_input_terms: vec![(pi, one)],
                wire_terms: if g == 0 { vec![] } else { vec![(g - 1, one)] },
                bias_b: F::from(0usize),
            });
            private_luts.push(lut_poly);
            gate_outputs.push((out.a().to_vec(), out.b()));
            cur_ct = out;
        }
        let final_out = gate_outputs.last().unwrap().clone();
        let program = PrivateLutZeroWireProgram {
            client_inputs: vec![(c0.a().to_vec(), c0.b()), (c1.a().to_vec(), c1.b())],
            num_private_inputs: num_priv_in,
            plaintext_modulus: 2,
            delta,
            gates,
            output_gates: vec![batch_gates - 1],
            outputs: vec![final_out],
        };
        let witness = ServerPrivateLutWitness {
            private_primary_inputs: priv_ms,
            private_luts,
        };
        let t_off = Instant::now();
        let server_comm = classical::preprocess_server_private_luts::<F, Ext, H, _>(
            &bundle,
            program.num_private_inputs,
            program.plaintext_modulus,
            1024usize,
            witness,
            &mut StdRng::seed_from_u64(986),
        )
        .unwrap();
        let off_s = t_off.elapsed().as_secs_f64();
        println!(
            "[Native WHIR v18 PrivateLutZeroWire-{} (N_priv={}, K_secret_luts={})] fhe={:.1}ms, offline_server_commit={:.3}s, stream_ingest={:.2}s",
            batch_gates,
            num_priv_in,
            batch_gates,
            fhe_dur.as_secs_f64() * 1e3,
            off_s,
            ingest_dur.as_secs_f64(),
        );
        let mut stats = pbs::ProverStatistics::default();
        stats.preparation += ingest_dur;
        let t_prove = Instant::now();
        let proof = classical::prove_private_lut_v18_zero_wire_from_streamed::<F, Ext, H, _>(
            &bundle,
            &setup,
            &program,
            &server_comm,
            gate_outputs,
            builder,
            &mut StdRng::seed_from_u64(987),
            &mut stats,
        )
        .unwrap();
        let prove_s = (ingest_dur + t_prove.elapsed()).as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::PrivateLutZeroWireV18Proof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                H::Output,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let prim_root = server_comm.primary_root();
        let lut_root = server_comm.lut_root();
        let t_verify = Instant::now();
        classical::verify_private_lut_v18_zero_wire_with_hash::<F, Ext, H>(
            &bundle,
            &expected,
            &program,
            Some(&prim_root),
            Some(&lut_root),
            &decoded,
        )
        .unwrap();
        let verify_s = t_verify.elapsed().as_secs_f64();
        println!(
            "[Native WHIR PrivateLutZeroWire-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            hash_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            bytes.len(),
            (bytes.len() as f64) / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (bytes.len() as f64) / (1024.0 * batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    if use_private_circuit {
        use classical::{
            GateLutSpec, PrivateCircuitGate, PrivateCircuitZeroWireProgram,
            ServerPrivateCircuitWitness,
        };
        let lut_catalog = vec![
            evaluator.nand_lut_coeffs(),
            evaluator.and_majority_lut_coeffs(),
            evaluator.or_lut_coeffs(),
            evaluator.nor_lut_coeffs(),
        ];
        let delta_val: u64 = fhe_core::encode(
            1u64,
            evaluator.parameters().lwe_plain_modulus(),
            evaluator.parameters().lwe_cipher_modulus_value(),
        );
        let delta = F::new(delta_val);
        let one = F::from(1usize);
        let c0 = encryptor.encrypt(1usize.as_into());
        let c1 = encryptor.encrypt(0usize.as_into());
        let num_priv_in = 8usize;
        let priv_ms: Vec<u8> = (0..num_priv_in).map(|i| (i % 2) as u8).collect();
        let noiseless_cts: Vec<fhe_core::LWECiphertext<F>> = priv_ms
            .iter()
            .map(|&m| fhe_core::LWECiphertext::new(vec![F::from(0usize); 728], delta * F::from(m as usize)))
            .collect();

        let mut cur_bit = 1usize;
        let mut cur_ct = c0.clone();
        let mut gates = Vec::with_capacity(batch_gates);
        let mut gate_lut_ids = Vec::with_capacity(batch_gates);
        let mut gate_outputs = Vec::with_capacity(batch_gates);
        let mut builder =
            classical::new_v18_streaming_builder(&bundle, &setup, batch_gates).unwrap();
        let mut fhe_dur = std::time::Duration::ZERO;
        let mut ingest_dur = std::time::Duration::ZERO;
        for g in 0..batch_gates {
            let pi = g % num_priv_in;
            let rhs_bit = priv_ms[pi] as usize;
            let in_ct = cur_ct.add_component_wise_ref(&noiseless_cts[pi]);
            let lut_id = g % lut_catalog.len();
            let t0 = Instant::now();
            let (out, trace) = evaluator.bootstrap(
                in_ct,
                algebra::Polynomial::new(lut_catalog[lut_id].clone()),
            );
            fhe_dur += t0.elapsed();
            cur_bit = match lut_id {
                0 => 1 - (cur_bit & rhs_bit),
                1 => cur_bit & rhs_bit,
                2 => cur_bit | rhs_bit,
                _ => 1 - (cur_bit | rhs_bit),
            };
            assert_eq!(decryptor.decrypt_with_noise(&out).0, cur_bit as u64);
            let t1 = Instant::now();
            builder.push_trace(trace).unwrap();
            ingest_dur += t1.elapsed();
            gates.push(PrivateCircuitGate {
                pub_input_terms: if g == 0 { vec![(0, one)] } else { vec![] },
                priv_input_terms: vec![(pi, one)],
                wire_terms: if g == 0 { vec![] } else { vec![(g - 1, one)] },
                bias_b: F::from(0usize),
                lut_spec: GateLutSpec::Private,
            });
            gate_lut_ids.push(lut_id);
            gate_outputs.push((out.a().to_vec(), out.b()));
            cur_ct = out;
        }
        let final_out = gate_outputs.last().unwrap().clone();
        let program = PrivateCircuitZeroWireProgram {
            client_inputs: vec![(c0.a().to_vec(), c0.b()), (c1.a().to_vec(), c1.b())],
            num_private_inputs: num_priv_in,
            plaintext_modulus: 2,
            delta,
            lut_catalog,
            gates,
            output_gates: vec![batch_gates - 1],
            outputs: vec![final_out],
        };
        let witness = ServerPrivateCircuitWitness {
            private_primary_inputs: priv_ms,
            gate_lut_ids,
        };
        let t_off = Instant::now();
        let server_comm = classical::preprocess_server_private_circuit_inputs::<F, Ext, H, _>(
            &bundle,
            program.num_private_inputs,
            program.plaintext_modulus,
            program.gates.len(),
            program.lut_catalog.len(),
            witness,
            &mut StdRng::seed_from_u64(984),
        )
        .unwrap();
        let off_s = t_off.elapsed().as_secs_f64();
        println!(
            "[Native WHIR v18 PrivateCircuitZeroWire-{} (N_priv={}, U=4)] fhe={:.1}ms, offline_server_commit={:.3}s, stream_ingest={:.2}s",
            batch_gates,
            num_priv_in,
            fhe_dur.as_secs_f64() * 1e3,
            off_s,
            ingest_dur.as_secs_f64(),
        );
        let mut stats = pbs::ProverStatistics::default();
        stats.preparation += ingest_dur;
        let t_prove = Instant::now();
        let proof = classical::prove_private_circuit_v18_zero_wire_from_streamed::<F, Ext, H, _>(
            &bundle,
            &setup,
            &program,
            &server_comm,
            gate_outputs,
            builder,
            &mut StdRng::seed_from_u64(985),
            &mut stats,
        )
        .unwrap();
        let prove_s = (ingest_dur + t_prove.elapsed()).as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::PrivateCircuitZeroWireV18Proof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                H::Output,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let srv_root = server_comm.root();
        let t_verify = Instant::now();
        classical::verify_private_circuit_v18_zero_wire_with_hash::<F, Ext, H>(
            &bundle,
            &expected,
            &program,
            Some(&srv_root),
            &decoded,
        )
        .unwrap();
        let verify_s = t_verify.elapsed().as_secs_f64();
        println!(
            "[Native WHIR PrivateCircuitZeroWire-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            hash_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            bytes.len(),
            (bytes.len() as f64) / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (bytes.len() as f64) / (1024.0 * batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    if use_private_plaintext {
        assert!(use_zk, "--private-plaintext requires --zk");
        let p_mod = 4usize;
        let cand_luts = vec![
            evaluator.nand_lut_coeffs(),
            evaluator.xor_lut_coeffs(),
            evaluator.or_lut_coeffs(),
            evaluator.and_majority_lut_coeffs(),
        ];
        let mut gates = Vec::with_capacity(batch_gates);
        let mut secret_choices = Vec::with_capacity(batch_gates);
        let mut builder =
            classical::new_v18_streaming_builder(&bundle, &setup, batch_gates).unwrap();
        let mut fhe_dur = std::time::Duration::ZERO;
        let mut ingest_dur = std::time::Duration::ZERO;
        for g in 0..batch_gates {
            let x = encryptor.encrypt((g % 2).as_into());
            let y = encryptor.encrypt(((g + 1) % 2).as_into());
            let sum_ct = x.add_component_wise_ref(&y);
            let choice = g % p_mod;
            let t0 = Instant::now();
            let (out, trace) = evaluator.bootstrap(
                sum_ct.clone(),
                algebra::Polynomial::new(cand_luts[choice].clone()),
            );
            fhe_dur += t0.elapsed();
            let t1 = Instant::now();
            builder.push_trace(trace).unwrap();
            ingest_dur += t1.elapsed();
            gates.push(
                classical::PrivatePlaintextGate::from_candidate_luts(
                    sum_ct.a().to_vec(),
                    sum_ct.b(),
                    &cand_luts,
                    out.a().to_vec(),
                    out.b(),
                )
                .unwrap(),
            );
            secret_choices.push(choice);
        }
        let t_off = Instant::now();
        let server_comm = classical::preprocess_server_plaintexts::<F, Ext, H, _>(
            &bundle,
            &secret_choices,
            p_mod,
            &mut StdRng::seed_from_u64(982),
        )
        .unwrap();
        let off_s = t_off.elapsed().as_secs_f64();
        println!(
            "[Native WHIR v18 PrivatePlaintext-{} (p={})] fhe={:.1}ms, offline_server_commit={:.3}s, stream_ingest={:.2}s",
            batch_gates,
            p_mod,
            fhe_dur.as_secs_f64() * 1e3,
            off_s,
            ingest_dur.as_secs_f64(),
        );
        let mut stats = pbs::ProverStatistics::default();
        stats.preparation += ingest_dur;
        let t_prove = Instant::now();
        let proof = classical::prove_v18_private_plaintext_zk_from_streamed::<F, Ext, H, _>(
            &bundle,
            &setup,
            &gates,
            &server_comm,
            builder,
            &mut StdRng::seed_from_u64(983),
            &mut stats,
        )
        .unwrap();
        let prove_s = (ingest_dur + t_prove.elapsed()).as_secs_f64();
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::PrivatePlaintextV18Proof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                H::Output,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        let t_verify = Instant::now();
        classical::verify_v18_private_plaintext_zk::<F, Ext, H>(
            &bundle,
            &expected,
            &gates,
            Some(server_comm.root()),
            &decoded,
        )
        .unwrap();
        let verify_s = t_verify.elapsed().as_secs_f64();
        println!(
            "[Native WHIR PrivatePlaintext-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            hash_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            bytes.len(),
            (bytes.len() as f64) / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (bytes.len() as f64) / (1024.0 * batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    if use_wired || use_zero_wire {
        use classical::{GeneralWiredGate, GeneralWiredProgram, WireRef};
        let in0 = encryptor.encrypt(1usize.as_into());
        let in1 = encryptor.encrypt(0usize.as_into());
        let lut_nand = evaluator.nand_lut_coeffs();
        let lut_and_maj = evaluator.and_majority_lut_coeffs();
        let lut_or = evaluator.or_lut_coeffs();
        let lut_xor = evaluator.xor_lut_coeffs();
        let one = F::from(1usize);
        let two = F::from(2usize);
        let neg_two = -two;
        let mut cur_bit = 1usize;
        let mut cur_ct = in0.clone();
        let mut gates = Vec::with_capacity(batch_gates);
        let mut gate_outputs = Vec::with_capacity(batch_gates);
        let mut builder = classical::new_v18_streaming_builder(&bundle, &setup, batch_gates).unwrap();
        let mut fhe_dur = std::time::Duration::ZERO;
        let mut ingest_dur = std::time::Duration::ZERO;
        for g in 0..batch_gates {
            let lhs_ref = if g == 0 {
                WireRef::ProgramInput(0)
            } else {
                WireRef::GateOutput(g - 1)
            };
            let (rhs_ref, rhs_bit, rhs_ct) = if g % 2 == 0 {
                (WireRef::ProgramInput(1), 0usize, &in1)
            } else {
                (WireRef::ProgramInput(0), 1usize, &in0)
            };
            // Cycle across NAND, XOR, OR, AND to benchmark mixed general-LUT circuits!
            let t0 = Instant::now();
            let (out, trace, gate_desc, next_bit) = match g % 4 {
                0 => {
                    let (o, tr) = evaluator.nand(&cur_ct, rhs_ct);
                    let desc = GeneralWiredGate {
                        linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                        offset_b: F::from(0usize),
                        lut: lut_nand.clone(),
                    };
                    (o, tr, desc, 1 - cur_bit * rhs_bit)
                }
                1 => {
                    let (o, tr) = evaluator.xor(&cur_ct, rhs_ct);
                    let desc = GeneralWiredGate {
                        linear_inputs: vec![(two, lhs_ref), (neg_two, rhs_ref)],
                        offset_b: F::from(0usize),
                        lut: lut_xor.clone(),
                    };
                    (o, tr, desc, cur_bit ^ rhs_bit)
                }
                2 => {
                    let (o, tr) = evaluator.or(&cur_ct, rhs_ct);
                    let desc = GeneralWiredGate {
                        linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                        offset_b: F::from(0usize),
                        lut: lut_or.clone(),
                    };
                    (o, tr, desc, cur_bit | rhs_bit)
                }
                _ => {
                    let (o, tr) = evaluator.and(&cur_ct, rhs_ct);
                    let desc = GeneralWiredGate {
                        linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                        offset_b: F::from(0usize),
                        lut: lut_and_maj.clone(),
                    };
                    (o, tr, desc, cur_bit & rhs_bit)
                }
            };
            fhe_dur += t0.elapsed();
            cur_bit = next_bit;
            assert_eq!(decryptor.decrypt_with_noise(&out).0, cur_bit as u64);
            let t1 = Instant::now();
            builder.push_trace(trace).unwrap();
            ingest_dur += t1.elapsed();
            gates.push(gate_desc);
            gate_outputs.push((out.a().to_vec(), out.b()));
            cur_ct = out;
        }
        let fhe_ms = fhe_dur.as_secs_f64() * 1e3;
        println!(
            "[Native WHIR v18 GeneralWired-{} PBS] {}x dependent mixed-LUT (NAND/XOR/OR/AND) traces={:.1}ms ({:.1}ms/gate), stream_ingest={:.2}s",
            batch_gates,
            batch_gates,
            fhe_ms,
            fhe_ms / (batch_gates as f64),
            ingest_dur.as_secs_f64(),
        );
        let final_out = gate_outputs.last().unwrap().clone();
        let program = GeneralWiredProgram {
            inputs: vec![
                (in0.a().to_vec(), in0.b()),
                (in1.a().to_vec(), in1.b()),
            ],
            gates,
            output_gates: vec![batch_gates - 1],
            outputs: vec![final_out],
        };
        let mut stats = pbs::ProverStatistics::default();
        stats.preparation += ingest_dur;
        let t_prove = Instant::now();
        let (prove_s, verify_s, wired_bytes_len) = if use_zero_wire {
            let proof =
                classical::prove_general_wired_v18_zero_wire_from_streamed::<F, Ext, H, _>(
                    &bundle,
                    &setup,
                    &program,
                    gate_outputs,
                    builder,
                    &mut StdRng::seed_from_u64(981),
                    &mut stats,
                )
                .unwrap();
            let prove_s = (ingest_dur + t_prove.elapsed()).as_secs_f64();
            let bytes =
                bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
            let (decoded, used): (
                classical::ZeroWireWiredV18Proof<
                    F,
                    Ext,
                    pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                    pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
            assert_eq!(used, bytes.len());
            let t_verify = Instant::now();
            classical::verify_general_wired_v18_zero_wire_with_hash::<F, Ext, H>(
                &bundle, &expected, &program, &decoded,
            )
            .unwrap();
            (prove_s, t_verify.elapsed().as_secs_f64(), bytes.len())
        } else {
            let proof = classical::prove_general_wired_v18_compact_from_streamed::<F, Ext, H, _, _>(
                &bundle,
                &setup,
                &program,
                gate_outputs,
                builder,
                &mut StdRng::seed_from_u64(981),
                &mut stats,
            )
            .unwrap();
            let prove_s = (ingest_dur + t_prove.elapsed()).as_secs_f64();
            let bytes =
                bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
            let (decoded, used): (
                classical::CompactWiredHypercubeProof<
                    F,
                    Ext,
                    pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                    pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
                    pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
                    H::Output,
                >,
                usize,
            ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
            assert_eq!(used, bytes.len());
            let t_verify = Instant::now();
            classical::verify_general_wired_v18_compact_with_hash::<F, Ext, H, _>(
                &bundle, &expected, &program, &decoded,
            )
            .unwrap();
            (prove_s, t_verify.elapsed().as_secs_f64(), bytes.len())
        };
        println!(
            "[Native WHIR GeneralWired-{} PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
            batch_gates,
            mode_label,
            hash_label,
            stats.preparation.as_secs_f64(),
            stats.hadamard.as_secs_f64(),
            stats.decomposition.as_secs_f64(),
            stats.canonical_lookup.preparation.as_secs_f64(),
            stats.canonical_lookup.sumcheck.as_secs_f64(),
            stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
            stats.accumulator.as_secs_f64(),
            stats.monomial.as_secs_f64(),
            stats.role0_opening.as_secs_f64(),
            stats.key_switch.as_secs_f64(),
        );
        println!(
            "[Native WHIR GeneralWired-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
            batch_gates,
            mode_label,
            ext_label,
            hash_label,
            blowup,
            queries,
            pow_bits,
            prove_s,
            verify_s,
            wired_bytes_len,
            wired_bytes_len as f64 / (1024.0 * 1024.0),
            prove_s / (batch_gates as f64),
            verify_s / (batch_gates as f64),
            (wired_bytes_len as f64 / 1024.0) / (batch_gates as f64),
            peak_rss_mib(),
        );
        return;
    }

    let mut xs = Vec::with_capacity(batch_gates);
    let mut ys = Vec::with_capacity(batch_gates);
    let mut outs = Vec::with_capacity(batch_gates);
    let mut builder = classical::new_v18_streaming_builder(&bundle, &setup, batch_gates).unwrap();
    let mut fhe_dur = std::time::Duration::ZERO;
    let mut ingest_dur = std::time::Duration::ZERO;
    for g in 0..batch_gates {
        let lb = g & 1;
        let rb = (g >> 1) & 1;
        let x = encryptor.encrypt(lb.as_into());
        let y = encryptor.encrypt(rb.as_into());
        let t0 = Instant::now();
        let (out, trace) = evaluator.nand(&x, &y);
        fhe_dur += t0.elapsed();
        let value: <F as Field>::Value = (1usize - lb * rb).as_into();
        assert_eq!(decryptor.decrypt_with_noise(&out).0, value);
        let t1 = Instant::now();
        builder.push_trace(trace).unwrap();
        ingest_dur += t1.elapsed();
        xs.push(x);
        ys.push(y);
        outs.push(out);
    }
    let fhe_ms = fhe_dur.as_secs_f64() * 1e3;
    println!(
        "[Native WHIR v18 Batch-{} PBS] {}x TFHE NAND traces={:.1}ms ({:.1}ms/gate), stream_ingest={:.2}s",
        batch_gates,
        batch_gates,
        fhe_ms,
        fhe_ms / (batch_gates as f64),
        ingest_dur.as_secs_f64(),
    );
    let statements: Vec<pbs::Statement<'_, F>> = (0..batch_gates)
        .map(|g| pbs::Statement {
            left_a: xs[g].a(),
            left_b: xs[g].b(),
            right_a: ys[g].a(),
            right_b: ys[g].b(),
            output_a: outs[g].a(),
            output_b: outs[g].b(),
        })
        .collect();
    let mut stats = pbs::ProverStatistics::default();
    stats.preparation += ingest_dur;
    let t_prove = Instant::now();
    let proof = classical::prove_v18_from_streamed::<F, Ext, H, _, _>(
        &bundle,
        &setup,
        &statements,
        builder,
        &mut StdRng::seed_from_u64(981),
        &mut stats,
    )
    .unwrap();
    let prove_s = (ingest_dur + t_prove.elapsed()).as_secs_f64();
    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let (decoded, used): (
        classical::HypercubeVirtualGkrProof<
            F,
            Ext,
            pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
            pcs::matrix_weighted::whir::Proof<F, Ext, H::Output>,
            pcs::matrix_weighted::whir::MultiRootProof<F, Ext, H::Output>,
            H::Output,
        >,
        usize,
    ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
    assert_eq!(used, bytes.len());
    let t_verify = Instant::now();
    classical::verify_v18_with_hash::<F, Ext, H, _>(&bundle, &expected, &statements, &decoded)
        .unwrap();
    let verify_s = t_verify.elapsed().as_secs_f64();
    println!(
        "[Native WHIR Batch-{} PBS breakdown ({}, {})] prep={:.2}s, hadamard={:.2}s, decomp={:.2}s (lookup: prep={:.2}s, sumcheck={:.2}s, term={:.2}s), acc={:.2}s, mono={:.2}s, role0_open={:.2}s, ks={:.2}s",
        batch_gates,
        mode_label,
        hash_label,
        stats.preparation.as_secs_f64(),
        stats.hadamard.as_secs_f64(),
        stats.decomposition.as_secs_f64(),
        stats.canonical_lookup.preparation.as_secs_f64(),
        stats.canonical_lookup.sumcheck.as_secs_f64(),
        stats.canonical_lookup.terminal_evaluation.as_secs_f64(),
        stats.accumulator.as_secs_f64(),
        stats.monomial.as_secs_f64(),
        stats.role0_opening.as_secs_f64(),
        stats.key_switch.as_secs_f64(),
    );
    println!(
        "[Native WHIR Batch-{} PBS ({}, {}, {}, B={}, t0={}, pow_bits={})] total: prove={:.2}s, verify={:.2}s, proof_size={} bytes ({:.2} MiB) | per-gate: prove={:.3}s/gate, verify={:.4}s/gate, proof_size={:.1} KiB/gate | peak_rss={:.1} MiB",
        batch_gates,
        mode_label,
        ext_label,
        hash_label,
        blowup,
        queries,
        pow_bits,
        prove_s,
        verify_s,
        bytes.len(),
        bytes.len() as f64 / (1024.0 * 1024.0),
        prove_s / (batch_gates as f64),
        verify_s / (batch_gates as f64),
        (bytes.len() as f64 / 1024.0) / (batch_gates as f64),
        peak_rss_mib(),
    );
}

#[allow(clippy::too_many_arguments)]
fn dispatch_hash<Ext>(
    hash_name: &str,
    ext_label: &str,
    width: usize,
    blowup: usize,
    queries: usize,
    pow_bits: usize,
    use_zk: bool,
    use_v12: bool,
    use_v16: bool,
    use_v17: bool,
    use_v18: bool,
    use_wired: bool,
    batch_gates: usize,
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
{
    if use_v18 {
        assert!(
            !use_v12,
            "--v18 targets Hypercube-Stacked single, fused-batch, general-LUT wired & ZK schedules"
        );
        match hash_name {
            "shake256-256" => run_benchmark_v18_with_hash::<Ext, Shake256_256Hash>(
                ext_label,
                "SHAKE256-256",
                HashSuite::Shake256_256,
                width,
                blowup,
                queries,
                pow_bits,
                use_zk,
                batch_gates,
                use_wired,
            ),
            "blake3-256" => run_benchmark_v18_with_hash::<Ext, Blake3_256Hash>(
                ext_label,
                "BLAKE3-256",
                HashSuite::Blake3_256,
                width,
                blowup,
                queries,
                pow_bits,
                use_zk,
                batch_gates,
                use_wired,
            ),
            "blake3" | "blake3-512" => run_benchmark_v18_with_hash::<Ext, Blake3Hash>(
                ext_label,
                "BLAKE3-512",
                HashSuite::Blake3,
                width,
                blowup,
                queries,
                pow_bits,
                use_zk,
                batch_gates,
                use_wired,
            ),
            "sha512" | "sha-512" => run_benchmark_v18_with_hash::<Ext, Sha512>(
                ext_label,
                "SHA-512",
                HashSuite::Sha512,
                width,
                blowup,
                queries,
                pow_bits,
                use_zk,
                batch_gates,
                use_wired,
            ),
            _ => run_benchmark_v18_with_hash::<Ext, Shake256Hash>(
                ext_label,
                "SHAKE256-512",
                HashSuite::Shake256,
                width,
                blowup,
                queries,
                pow_bits,
                use_zk,
                batch_gates,
                use_wired,
            ),
        }
        return;
    }
    if use_v17 {
        assert!(
            !use_zk && !use_v12,
            "--v17 targets non-hiding PrefixAcc+FusedMono single, fused-batch & wired schedules"
        );
        match hash_name {
            "shake256-256" => run_benchmark_v17_with_hash::<Ext, Shake256_256Hash>(
                ext_label,
                "SHAKE256-256",
                HashSuite::Shake256_256,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
                use_wired,
            ),
            "blake3-256" => run_benchmark_v17_with_hash::<Ext, Blake3_256Hash>(
                ext_label,
                "BLAKE3-256",
                HashSuite::Blake3_256,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
                use_wired,
            ),
            "blake3" | "blake3-512" => run_benchmark_v17_with_hash::<Ext, Blake3Hash>(
                ext_label,
                "BLAKE3-512",
                HashSuite::Blake3,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
                use_wired,
            ),
            "sha512" | "sha-512" => run_benchmark_v17_with_hash::<Ext, Sha512>(
                ext_label,
                "SHA-512",
                HashSuite::Sha512,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
                use_wired,
            ),
            _ => run_benchmark_v17_with_hash::<Ext, Shake256Hash>(
                ext_label,
                "SHAKE256-512",
                HashSuite::Shake256,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
                use_wired,
            ),
        }
        return;
    }
    if use_v16 {
        assert!(
            !use_zk && !use_v12,
            "--v16 currently targets non-hiding Virtual-CMux single & fused-batch schedules"
        );
        match hash_name {
            "shake256-256" => run_benchmark_v16_with_hash::<Ext, Shake256_256Hash>(
                ext_label,
                "SHAKE256-256",
                HashSuite::Shake256_256,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
            ),
            "blake3-256" => run_benchmark_v16_with_hash::<Ext, Blake3_256Hash>(
                ext_label,
                "BLAKE3-256",
                HashSuite::Blake3_256,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
            ),
            "blake3" | "blake3-512" => run_benchmark_v16_with_hash::<Ext, Blake3Hash>(
                ext_label,
                "BLAKE3-512",
                HashSuite::Blake3,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
            ),
            "sha512" | "sha-512" => run_benchmark_v16_with_hash::<Ext, Sha512>(
                ext_label,
                "SHA-512",
                HashSuite::Sha512,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
            ),
            _ => run_benchmark_v16_with_hash::<Ext, Shake256Hash>(
                ext_label,
                "SHAKE256-512",
                HashSuite::Shake256,
                width,
                blowup,
                queries,
                pow_bits,
                batch_gates,
            ),
        }
        return;
    }
    match hash_name {
        "blake3" | "blake3-512" => run_benchmark_with_hash::<Ext, Blake3Hash>(
            ext_label,
            "BLAKE3-512",
            HashSuite::Blake3,
            width,
            blowup,
            queries,
            pow_bits,
            use_zk,
            use_v12,
            batch_gates,
        ),
        "sha512" | "sha-512" => run_benchmark_with_hash::<Ext, Sha512>(
            ext_label,
            "SHA-512",
            HashSuite::Sha512,
            width,
            blowup,
            queries,
            pow_bits,
            use_zk,
            use_v12,
            batch_gates,
        ),
        _ => run_benchmark_with_hash::<Ext, Shake256Hash>(
            ext_label,
            "SHAKE256-512",
            HashSuite::Shake256,
            width,
            blowup,
            queries,
            pow_bits,
            use_zk,
            use_v12,
            batch_gates,
        ),
    }
}

// Protocol16BlowupProfile schedules also apply to Protocol 17.
fn unit_column_queries(blowup: usize, pq128: bool) -> Option<usize> {
    let (classical, quantum) = match blowup {
        2 => (278, 576),
        4 => (122, 254),
        8 => (82, 168),
        _ => return None,
    };
    Some(if pq128 { quantum } else { classical })
}

// WHIR indexBits = roundDomainBits - factor. The domain shrinks by
// domain_shifts, independently of the reduction in polynomial variables.
#[cfg(any(test, feature = "transcript-audit"))]
fn tree_heights(blowup: usize) -> [usize; 7] {
    [18, 14, 12, 10, 11, 8, 8].map(|h| h + blowup.ilog2() as usize)
}

#[test]
fn batchfold_matches_lean_schedules() {
    fn check<Ext: AbstractExtensionField<F> + Serialize>(
        blowup: usize,
        width: usize,
        expected: [usize; 4],
    ) {
        let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
        let roles = cfg.variables(width).unwrap().map(|num_vars| Role {
            num_vars,
            width,
            queries: unit_column_queries(blowup, Ext::D == 6).unwrap(),
            left_vars: None,
            block_width: None,
        });
        let profile = ClassicalProfile::new_atomic_columns::<F, Ext>(Specification {
            backend: Backend::Whir,
            roles,
            blowup,
            fragment_vars: None,
        })
        .unwrap();
        let bundle = profile
            .whir_parameters::<F, Ext>()
            .unwrap()
            .with_batchfold()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let main = bundle.roles()[0].whir();
        let key = bundle.roles()[2].whir();
        assert_eq!((main.num_vars, key.num_vars), (18, 11));
        assert_eq!(main.queries, expected);
        assert_eq!(key.queries, expected[..3]);
        assert_eq!(main.folding_factors, [0, 4, 4, 4]);
        assert_eq!(key.folding_factors, [0, 3, 2]);
        assert_eq!(main.domain_shifts, [0, 2, 2, 2]);
        assert_eq!(key.domain_shifts, [0, 1, 1]);
        let bits = [main, key].into_iter().flat_map(|p| {
            (0..p.num_rounds()).map(|i| p.domain_bits(i) - p.folding_factors[i])
        });
        assert!(bits.eq(tree_heights(blowup)));
    }
    check::<E4>(2, 4, [278, 278, 102, 62]);
    check::<E4>(4, 4, [122, 122, 68, 45]);
    check::<E4>(8, 4, [82, 82, 55, 39]);
    check::<E6>(2, 8, [576, 576, 212, 127]);
    check::<E6>(4, 8, [254, 254, 140, 94]);
    check::<E6>(8, 8, [168, 168, 111, 80]);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let blowup: usize = args
        .windows(2)
        .find(|w| w[0] == "--blowup")
        .and_then(|w| w[1].parse::<usize>().ok())
        .unwrap_or(4usize);
    assert!(
        matches!(blowup, 2 | 4 | 8 | 16 | 32),
        "--blowup must be 2, 4, 8, 16, or 32 for 128-bit calibrated schedules"
    );
    let batch_gates: usize = args
        .windows(2)
        .find(|w| w[0] == "--batch")
        .and_then(|w| w[1].parse::<usize>().ok())
        .unwrap_or(1usize);
    assert!(batch_gates >= 1, "--batch must be >= 1");
    let use_johnson = args.iter().any(|a| a == "--johnson");
    let no_pow = args.iter().any(|a| a == "--no-pow");
    let use_zk = args.iter().any(|a| a == "--zk");
    let use_v12 = args.iter().any(|a| a == "--v12");
    let use_v16 = args.iter().any(|a| a == "--v16");
    let use_v17 = args.iter().any(|a| a == "--v17");
    let use_v18 = args.iter().any(|a| a == "--v18");
    let use_wired = args.iter().any(|a| a == "--wired");
    let use_pq128 = args.iter().any(|a| a == "--pq128");
    let use_beep = args.iter().any(|a| a == "--beep");
    // Protocol 13 only. See FormalProof4FHETest/HasteBootsNoPow.lean.
    let pow17 = args.iter().any(|a| a == "--pow17");
    assert!(
        !pow17 || !(use_johnson || no_pow || use_zk || use_v12 || use_pq128 || use_beep),
        "--pow17 requires the classical Protocol 13 profile"
    );
    let hash_name: String = args
        .windows(2)
        .find(|w| w[0] == "--hash")
        .map(|w| w[1].to_ascii_lowercase())
        .unwrap_or_else(|| "shake256".to_string());

    let unit_queries = unit_column_queries(blowup, use_pq128).filter(|_| {
        (use_v16 || use_v17) && !use_v18 && !use_beep && no_pow
            && !use_zk && !args.iter().any(|a| a == "--no-unit-cols")
    });
    if std::env::var_os("HAYATE_AUDIT_EXECUTION").is_some() {
        assert!(
            cfg!(feature = "transcript-audit")
                && use_pq128
                && matches!(hash_name.as_str(), "shake256" | "shake256-512")
                && unit_queries.is_some()
                && args.iter().any(|a| a == "--batchfold")
                && batch_gates <= 1024,
            "execution export requires the PQ128 SHAKE256 unit-column BatchFold audit"
        );
    }
    if use_pq128 {
        assert!(
            !matches!(hash_name.as_str(), "shake256-256" | "blake3-256"),
            "--pq128 QROM 128-bit security requires a 512-bit hash (SHAKE256-512 or BLAKE3-512) against quantum BHT collision search"
        );
        let (pq_queries, pq_pow) = if let Some(count) = unit_queries {
            (count, 0usize)
        } else if use_beep || no_pow {
            let t0 = match (use_v18, blowup) {
                (_, 2) => 576usize,
                (true, 4) => 248usize,
                (false, 4) => 247usize,
                (true, 8) => 165usize,
                (false, 8) => 164usize,
                (true, 16) => 124usize,
                (false, 16) => 123usize,
                (_, 32) => 99usize,
                _ => unreachable!(),
            };
            (t0, 0usize)
        } else {
            let t0 = match blowup {
                2 => 520usize,
                4 => 244usize,
                8 => 152usize,
                16 => 124usize,
                32 => 99usize,
                _ => unreachable!(),
            };
            (t0, if blowup >= 16 { 0usize } else { 20usize })
        };
        if use_beep {
            dispatch_hash::<E5>(
                &hash_name,
                "GoldilocksExtension5-BEEP-PQ128",
                8,
                blowup,
                pq_queries,
                pq_pow,
                use_zk,
                use_v12,
                use_v16,
                use_v17,
                use_v18,
                use_wired,
                batch_gates,
            );
        } else {
            dispatch_hash::<E6>(
                &hash_name,
                "GoldilocksExtension6-PQ128",
                8,
                blowup,
                pq_queries,
                pq_pow,
                use_zk,
                use_v12,
                use_v16,
                use_v17,
                use_v18,
                use_wired,
                batch_gates,
            );
        }
    } else {
        let (queries, pow_bits) = if use_johnson {
            (146usize, 0usize)
        } else if let Some(count) = unit_queries {
            (count, 0usize)
        } else if use_beep || no_pow {
            // Protocol-19 Wave-7 BEEP strictly enforces `pow_bits = 0` (zero grinding,
            // zero MCA, zero legacy `WhirCandidateLedger.extra` slack).
            // Matches Lean `protocol19_beep_4c_tight_nopow_sound` (v17) &
            // `protocol19_beep_wave7_v18_ks_zero_acc_sound` (v18 4-opening Hypercube-KS).
            let t0 = match (use_v18, blowup) {
                (_, 2) => 278usize,
                (true, 4) => 122usize,
                (false, 4) => 121usize,
                (true, 8) => 81usize,
                (false, 8) => 80usize,
                (true, 16) => 61usize,
                (false, 16) => 60usize,
                (_, 32) => 49usize,
                _ => unreachable!(),
            };
            (t0, 0usize)
        } else if pow17 {
            (106usize, 17usize)
        } else {
            let t0 = match blowup {
                2 => 242usize,
                4 => 106usize,
                8 => 71usize,
                16 => 62usize,
                32 => 49usize,
                _ => unreachable!(),
            };
            (t0, if blowup >= 16 { 0usize } else { 18usize })
        };
        if use_beep {
            dispatch_hash::<E3>(
                &hash_name,
                "GoldilocksExtension3-BEEP",
                4,
                blowup,
                queries,
                pow_bits,
                use_zk,
                use_v12,
                use_v16,
                use_v17,
                use_v18,
                use_wired,
                batch_gates,
            );
        } else {
            dispatch_hash::<E4>(
                &hash_name,
                "GoldilocksExtension4",
                4,
                blowup,
                queries,
                pow_bits,
                use_zk,
                use_v12,
                use_v16,
                use_v17,
                use_v18,
                use_wired,
                batch_gates,
            );
        }
    }
}

// Optional cross-check. Keep it outside both the optimized setup timer and
// the verifier observation window. A successful check uses the rebuilt setup
// for all subsequent proof verification and rejection tests.
#[cfg(feature = "transcript-audit")]
fn standalone_setup<'a, O: Serialize + 'static>(
    bundle: &'a dyn std::any::Any,
    evaluator: &Evaluator<F>,
    expected: classical::VerifierSetup<O>,
    audited: bool,
) -> (
    classical::VerifierSetup<O>,
    Option<classical::public_key::Prepared<'a>>,
) {
    if std::env::var_os("HAYATE_AUDIT_SETUP").is_none() {
        return (expected, None);
    }
    assert!(audited, "standalone setup requires the PQ128 SHAKE256 audit");
    type Bundle = pcs::classical_profile::ProfileParameters<
        pcs::matrix_weighted::whir::Parameters<F, E6>,
    >;
    let bundle = bundle.downcast_ref::<Bundle>().expect("sextic WHIR");
    let br = evaluator.binary_bootstrap_key().unwrap();
    let ks = evaluator.rlwe_key_switching_key().unwrap().as_slice();
    use classical::public_key::preprocess_pq128_verifier;
    assert!(preprocess_pq128_verifier(bundle, &br[..727], ks).is_err());
    assert!(preprocess_pq128_verifier(bundle, br, &[]).is_err());
    let started = Instant::now();
    let prepared = classical::public_key::Prepared::new(bundle, br, ks).unwrap();
    let rebuilt = prepared.public_setup();
    let elapsed = started.elapsed().as_secs_f64();
    let cfg = bincode::config::standard().with_fixed_int_encoding();
    let original = bincode::serde::encode_to_vec(&expected, cfg).unwrap();
    let material = bincode::serde::encode_to_vec(&rebuilt.verifier, cfg).unwrap();
    assert_eq!(original, material, "public and grouped verifier setups differ");
    println!(
        "audit standalone_setup=true bytes={} parameters={} elapsed={elapsed:.2}s",
        material.len(),
        rebuilt.parameters.len()
    );
    let verifier: Box<dyn std::any::Any> = Box::new(rebuilt.verifier.clone());
    (*verifier.downcast().ok().expect("SHAKE256 digest type"), Some(prepared))
}
