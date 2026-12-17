//! Full-scale native 128-bit Goldilocks TFHE NAND PBS benchmark (`N = 1024, lwe = 728`)
//! comparing:
//!   1. End-to-end Protocol-12 `classical::prove` / `verify` with WHIR (`GoldilocksExtension4`, `B=4, t0=146`).
//!   2. 4-Role Joint-Tree Batched WHIR (`commit_batch` / `prove_joint_batch` / `verify_joint_batch`)
//!      at full native TFHE role dimensions (`m_0 = 21, 23, 11, 13`).

use algebra::{
    AbstractExtensionField, AsInto, Field, Goldilocks, GoldilocksExtension4, GoldilocksExtension6,
    utils::{Block, Prg},
};
use fhe_core::SecretKeyPack;
use pcs::{
    classical_profile::{Backend, ClassicalProfile, HashSuite, Role, Specification},
    utils::hash::{Blake3Hash, Digest512, Hash, Shake256Hash},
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
type E4 = GoldilocksExtension4;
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
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
    H: Hash<Output = Digest512> + Send + Sync,
{
    let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let qualification = if std::env::args().any(|arg| arg == "--batchfold") {
        "experimental BatchFold, unrated"
    } else {
        "128-bit"
    };
    println!(
        "=== Native {qualification} Goldilocks TFHE PBS ({}, hash={}, N=1024, lwe=728, width={}, dims={:?}, B={}, t0={}, pow_bits={}, zk={}) ===",
        ext_label, hash_label, width, dims, blowup, queries, pow_bits, use_zk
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

    let batchfold = std::env::args().any(|arg| arg == "--batchfold");
    let bundle = if batchfold {
        assert!(!use_zk && !use_v12 && width == 4 && queries == 106 && pow_bits == 18,
            "--batchfold requires the default unmasked v13 schedule");
        bundle.experimental_batchfold().unwrap()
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
                "experimental BatchFold+LiftWHIR+VirtualNTT+LogUp-GKR"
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

fn dispatch_hash<Ext>(
    hash_name: &str,
    ext_label: &str,
    width: usize,
    blowup: usize,
    queries: usize,
    pow_bits: usize,
    use_zk: bool,
    use_v12: bool,
) where
    Ext: AbstractExtensionField<F> + Serialize + DeserializeOwned,
{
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
        ),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let blowup = 4usize;
    let use_johnson = args.iter().any(|a| a == "--johnson");
    let no_pow = args.iter().any(|a| a == "--no-pow");
    let use_zk = args.iter().any(|a| a == "--zk");
    let use_v12 = args.iter().any(|a| a == "--v12");
    let use_pq128 = args.iter().any(|a| a == "--pq128");
    // Protocol 13 only. See FormalProof4FHETest/HasteBootsNoPow.lean.
    let pow17 = args.iter().any(|a| a == "--pow17");
    assert!(
        !pow17 || !(use_johnson || no_pow || use_zk || use_v12 || use_pq128),
        "--pow17 requires the classical Protocol 13 profile"
    );
    let hash_name: String = args
        .windows(2)
        .find(|w| w[0] == "--hash")
        .map(|w| w[1].to_ascii_lowercase())
        .unwrap_or_else(|| "shake256".to_string());

    if use_pq128 {
        let (pq_queries, pq_pow) = if no_pow { (254usize, 0usize) } else { (244usize, 20usize) };
        dispatch_hash::<E6>(
            &hash_name,
            "GoldilocksExtension6-PQ128",
            8,
            blowup,
            pq_queries,
            pq_pow,
            use_zk,
            use_v12,
        );
    } else {
        let (queries, pow_bits) = if use_johnson {
            (146usize, 0usize)
        } else if no_pow {
            (122usize, 0usize)
        } else if pow17 {
            (106usize, 17usize)
        } else {
            (106usize, 18usize)
        };
        dispatch_hash::<E4>(
            &hash_name,
            "GoldilocksExtension4",
            4,
            blowup,
            queries,
            pow_bits,
            use_zk,
            use_v12,
        );
    }
}
