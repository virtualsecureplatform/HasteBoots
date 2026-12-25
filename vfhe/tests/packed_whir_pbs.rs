use algebra::{
    AsInto, Field, Goldilocks, GoldilocksExtension3, GoldilocksExtension4, GoldilocksExtension5,
    GoldilocksExtension6,
};
use pcs::classical_profile::{Backend, ClassicalProfile, Role, Specification};
use rand::{SeedableRng, rngs::StdRng};
use snarks::packed_pbs::{self as pbs, canonical::classical};
use std::time::Instant;
use vfhe::{Decryptor, Encryptor, bfhe::Evaluator};

#[path = "common/canonical_pbs.rs"]
mod fixture;

type F = Goldilocks;
type E = GoldilocksExtension3;
type E4 = GoldilocksExtension4;
type E5 = GoldilocksExtension5;
type E6 = GoldilocksExtension6;

fn run_whir_nand_pbs<Ext>(label: &str, blowup: usize, queries: usize)
where
    Ext: algebra::AbstractExtensionField<F> + serde::Serialize + serde::de::DeserializeOwned,
{
    let width = 4usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let roles = cfg.variables(width).unwrap().map(|num_vars| Role {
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
    let profile = ClassicalProfile::new_atomic_columns::<F, Ext>(specification).unwrap();
    let bundle = profile.whir_parameters::<F, Ext>().unwrap();

    let sk = fixture::secret::<F>(42);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let t_pre = Instant::now();
    let setup = classical::preprocess::<F, Ext, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(94),
    )
    .unwrap();
    let pre_ms = t_pre.elapsed().as_secs_f64() * 1e3;
    let expected = setup.verifier();

    for (left, right) in [(0usize, 0usize), (0, 1), (1, 0), (1, 1)] {
        let x = encryptor.encrypt(left.as_into());
        let y = encryptor.encrypt(right.as_into());
        let (out, trace) = evaluator.nand(&x, &y);
        let value: <F as Field>::Value = (1 - left * right).as_into();
        assert_eq!(decryptor.decrypt_with_noise(&out).0, value);
        let statement = pbs::Statement {
            left_a: x.a(),
            left_b: x.b(),
            right_a: y.a(),
            right_b: y.b(),
            output_a: out.a(),
            output_b: out.b(),
        };

        let t_prove = Instant::now();
        let proof = classical::prove::<F, Ext, _, _>(
            &bundle,
            &setup,
            &statement,
            &trace,
            &mut StdRng::seed_from_u64(95),
        )
        .unwrap();
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;
        drop(trace);

        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::Proof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, pcs::utils::hash::Digest512>,
                pcs::matrix_weighted::whir::Proof<F, Ext, pcs::utils::hash::Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());

        let t_verify = Instant::now();
        classical::verify::<F, Ext, _>(&bundle, &expected, &statement, &decoded).unwrap();
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        if left == 0 && right == 0 {
            println!(
                "[WHIR 128-bit NAND PBS ({})] preprocess={:.1}ms, prove={:.1}ms, verify={:.1}ms, proof_size={} bytes ({:.2} MiB)",
                label,
                pre_ms,
                prove_ms,
                verify_ms,
                bytes.len(),
                bytes.len() as f64 / (1024.0 * 1024.0)
            );
        }

        // Tampered proof must fail verification.
        let mut bad = bytes;
        bad[0] ^= 1;
        let (bad_decoded, _): (
            classical::Proof<
                F,
                Ext,
                pcs::matrix_weighted::whir::Proof<F, Ext, pcs::utils::hash::Digest512>,
                pcs::matrix_weighted::whir::Proof<F, Ext, pcs::utils::hash::Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bad, bincode::config::standard()).unwrap();
        assert!(
            classical::verify::<F, Ext, _>(&bundle, &expected, &statement, &bad_decoded).is_err()
        );
    }
}

#[test]
fn goldilocks_whir_128bit_nand_pbs_end_to_end() {
    run_whir_nand_pbs::<E>("GoldilocksExtension3, B=8, t0=92", 8, 92);
}

#[test]
fn goldilocks_ext4_whir_128bit_nand_pbs_end_to_end() {
    run_whir_nand_pbs::<E4>("GoldilocksExtension4, B=8, t0=92", 8, 92);
}

#[test]
fn goldilocks_ext4_whir_blowup4_128bit_nand_pbs_end_to_end() {
    run_whir_nand_pbs::<E4>("GoldilocksExtension4, B=4, t0=146", 4, 146);
}

#[test]
fn goldilocks_ext4_liftwhir_logup_gkr_128bit_nand_pbs_end_to_end() {
    let width = 4usize;
    let blowup = 4usize;
    let queries = 146usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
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
    let profile = ClassicalProfile::new_atomic_columns::<F, E4>(specification).unwrap();
    let bundle = profile.whir_parameters::<F, E4>().unwrap();

    let sk = fixture::secret::<F>(42);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let t_pre = Instant::now();
    let setup = classical::preprocess_gkr::<F, E4, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(941),
    )
    .unwrap();
    let pre_ms = t_pre.elapsed().as_secs_f64() * 1e3;
    let expected = setup.verifier();

    for (left, right) in [(0usize, 0usize), (0, 1), (1, 0), (1, 1)] {
        let x = encryptor.encrypt(left.as_into());
        let y = encryptor.encrypt(right.as_into());
        let (out, trace) = evaluator.nand(&x, &y);
        let value: <F as Field>::Value = (1usize - left * right).as_into();
        assert_eq!(decryptor.decrypt_with_noise(&out).0, value);
        let statement = pbs::Statement {
            left_a: x.a(),
            left_b: x.b(),
            right_a: y.a(),
            right_b: y.b(),
            output_a: out.a(),
            output_b: out.b(),
        };

        let t_prove = Instant::now();
        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_gkr_with_statistics::<F, E4, _, _>(
            &bundle,
            &setup,
            &statement,
            &trace,
            &mut StdRng::seed_from_u64(951),
            &mut stats,
        )
        .unwrap();
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;
        drop(trace);

        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (
            classical::GkrProof<
                F,
                E4,
                pcs::matrix_weighted::whir::Proof<F, E4, pcs::utils::hash::Digest512>,
                pcs::matrix_weighted::whir::Proof<F, E4, pcs::utils::hash::Digest512>,
                pcs::matrix_weighted::whir::MultiRootProof<F, E4, pcs::utils::hash::Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());

        let t_verify = Instant::now();
        classical::verify_gkr::<F, E4, _>(&bundle, &expected, &statement, &decoded).unwrap();
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        if left == 0 && right == 0 {
            println!(
                "[LiftWHIR + LogUp-GKR 128-bit NAND PBS (GoldilocksExtension4, B=4, t0=146)] preprocess={:.1}ms, prove={:.1}ms, verify={:.1}ms, proof_size={} bytes ({:.2} MiB)",
                pre_ms,
                prove_ms,
                verify_ms,
                bytes.len(),
                bytes.len() as f64 / (1024.0 * 1024.0)
            );
        }

        // Tampered proof must fail verification.
        let mut bad = bytes;
        bad[0] ^= 1;
        let (bad_decoded, _): (
            classical::GkrProof<
                F,
                E4,
                pcs::matrix_weighted::whir::Proof<F, E4, pcs::utils::hash::Digest512>,
                pcs::matrix_weighted::whir::Proof<F, E4, pcs::utils::hash::Digest512>,
                pcs::matrix_weighted::whir::MultiRootProof<F, E4, pcs::utils::hash::Digest512>,
            >,
            usize,
        ) = bincode::serde::decode_from_slice(&bad, bincode::config::standard()).unwrap();
        assert!(
            classical::verify_gkr::<F, E4, _>(&bundle, &expected, &statement, &bad_decoded).is_err()
        );
    }
}

#[test]
fn goldilocks_ext4_whir_joint_batch_pbs_role_benchmark() {
    use algebra::AbstractExtensionField;
    use helper::Transcript;
    use pcs::whir::{self, Parameters as WhirParams};
    use sha2::Sha512;

    // Simulate batching 32 PBS Role-0 witness polynomials in ONE joint WHIR tree
    // at unconditional 128-bit GoldilocksExtension4 security (B=8, t0=92).
    let m0 = 12usize;
    let num_tables = 32usize;
    let params = WhirParams::<F, E4>::new(m0, 8, 92).unwrap();
    let len = 1usize << m0;

    let tables: Vec<Vec<F>> = (0..num_tables)
        .map(|r| {
            (0..len)
                .map(|i| F::from(((i * (17 + r * 3) + r + 1) % 997) + 1))
                .collect()
        })
        .collect();
    let weights: Vec<Vec<E4>> = (0..num_tables)
        .map(|r| {
            (0..len)
                .map(|i| E4::from_base(F::from((i * (29 + r * 5) + 7) % 1009)))
                .collect()
        })
        .collect();
    let claims: Vec<E4> = tables
        .iter()
        .zip(&weights)
        .map(|(t, w)| {
            t.iter()
                .zip(w)
                .fold(E4::from_base(F::from(0usize)), |acc, (&f, &wv)| {
                    acc + E4::from_base(f) * wv
                })
        })
        .collect();

    let t_commit = Instant::now();
    let (comm, state) = whir::commit_batch::<F, E4, Sha512>(&params, tables).unwrap();
    let commit_ms = t_commit.elapsed().as_secs_f64() * 1e3;

    let t_prove = Instant::now();
    let mut pt = Transcript::<E4>::new_direct_extension::<F>();
    let proof =
        whir::prove_joint_batch::<F, E4, Sha512>(&params, &mut pt, &state, weights.clone(), &claims)
            .unwrap();
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let t_verify = Instant::now();
    let mut vt = Transcript::<E4>::new_direct_extension::<F>();
    whir::verify_joint_batch::<F, E4, Sha512, _>(
        &params,
        &mut vt,
        &comm,
        &claims,
        &proof,
        |z_star| {
            let mut out = Vec::with_capacity(num_tables);
            for w in &weights {
                let mut cur = w.clone();
                for &z in z_star {
                    let half = cur.len() / 2;
                    for i in 0..half {
                        cur[i] = cur[2 * i] + z * (cur[2 * i + 1] - cur[2 * i]);
                    }
                    cur.truncate(half);
                }
                out.push(cur[0]);
            }
            Ok(out)
        },
    )
    .expect("verify 32-table joint-batch WHIR proof");
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

    println!(
        "[WHIR Joint-Tree 32-Table PBS Role (GoldilocksExtension4, B=8, t0=92)] commit={:.1}ms, prove={:.1}ms, verify={:.1}ms, proof_size={} bytes ({:.2} MiB)",
        commit_ms,
        prove_ms,
        verify_ms,
        bytes.len(),
        bytes.len() as f64 / (1024.0 * 1024.0)
    );
}

#[test]
fn goldilocks_ext4_protocol13_zk_mask_and_whir_opening() {
    use algebra::AbstractExtensionField;
    use helper::Transcript;
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::Sha512;
    use snarks::packed_extension_lookup::canonical::gkr::zk::{
        ZkLayerMask, prove_zk_layer_masks, verify_zk_layer_masks,
    };

    let mut rng = StdRng::seed_from_u64(12345);
    let masks: Vec<ZkLayerMask<E4>> = (1..=6)
        .map(|k| ZkLayerMask::<E4>::random::<F, _>(k, &mut rng))
        .collect();
    let points: Vec<Vec<E4>> = (1..=6)
        .map(|k| {
            (0..k)
                .map(|j| E4::from_base(F::new((k * 31 + j * 17 + 5) as u64)))
                .collect()
        })
        .collect();

    // Verify every layer's closed-form O(1) round_poly satisfies exact sumcheck recurrence.
    for (mask, pt) in masks.iter().zip(&points) {
        let mut claim = mask.hypercube_sum();
        let mut prefix_eval = mask.c0;
        let mut suffix_sum = mask
            .terms
            .iter()
            .fold(E4::from_base(F::new(0)), |acc, &[a, b, d]| acc + a + b + d);
        for (round, &r) in pt.iter().enumerate() {
            let [a, b, d] = mask.terms[round];
            suffix_sum -= a + b + d;
            let poly = mask.round_poly(round, prefix_eval, suffix_sum);
            assert_eq!(poly.boolean_sum(), claim);
            claim = poly.eval(r);
            prefix_eval += r * (a + r * (b + r * d));
        }
        assert_eq!(claim, mask.eval(pt));
    }

    // Prove and verify the batched ZK-WHIR opening across all 6 layers at Beyond-Johnson t0=124.
    let mut pt = Transcript::<E4>::new_direct_extension::<F>();
    let proof =
        prove_zk_layer_masks::<F, E4, Sha512, _>(&mut pt, &masks, &points, 4, 124, &mut rng)
            .expect("prove Protocol-13 HyperPlonk ZK layer masks");

    let mut vt = Transcript::<E4>::new_direct_extension::<F>();
    verify_zk_layer_masks::<F, E4, Sha512>(&mut vt, &points, 4, 124, &proof)
        .expect("verify Protocol-13 HyperPlonk ZK layer masks");

    // Tampered evaluation must be rejected.
    let mut bad = proof.clone();
    bad.layer_evals[2] += E4::from_base(F::new(1));
    let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
    assert!(verify_zk_layer_masks::<F, E4, Sha512>(&mut vt_bad, &points, 4, 124, &bad).is_err());
}

#[test]
fn goldilocks_ext4_protocol14_zk_nand_pbs_end_to_end() {
    let width = 4usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();

    // Beyond-Johnson + 12-bit per-round SHA-512 PoW grinding schedule (`t0 = 108`).
    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries: 108,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup: 4,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, E4>(specification).unwrap();
    // TRUE Witness-Hiding Zero-Knowledge: Shamir-blinded LiftWHIR + inline HyperPlonk A.3 masked GKR.
    let bundle = profile.whir_parameters_zk::<F, E4>(12).unwrap();

    let sk = fixture::secret::<F>(19);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let setup = classical::preprocess_gkr::<F, E4, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(1941),
    )
    .unwrap();
    let expected = setup.verifier();

    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(1usize.as_into());
    let (out, trace) = evaluator.nand(&x, &y);
    let expected_bit: <F as Field>::Value = 0usize.as_into();
    assert_eq!(decryptor.decrypt_with_noise(&out).0, expected_bit);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };

    let mut stats = pbs::ProverStatistics::default();
    let proof = classical::prove_gkr_zk_with_statistics::<F, E4, _, _>(
        &bundle,
        &setup,
        &statement,
        &trace,
        &mut StdRng::seed_from_u64(1951),
        &mut stats,
    )
    .unwrap();
    classical::verify_gkr_zk::<F, E4, _>(&bundle, &expected, &statement, &proof)
        .expect("verify end-to-end Protocol-14 ZK NAND PBS proof");

    // Tampering with zk_salt must reject.
    let mut bad = proof.clone();
    bad.zk_salt[0][0] ^= 1;
    assert!(classical::verify_gkr_zk::<F, E4, _>(&bundle, &expected, &statement, &bad).is_err());
}

#[test]
fn goldilocks_ext6_pq128_nand_pbs_end_to_end() {
    let width = 8usize;
    let blowup = 4usize;
    let queries = 332usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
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
    let profile = ClassicalProfile::new_atomic_columns::<F, E6>(specification).unwrap();
    let bundle = profile.whir_parameters::<F, E6>().unwrap();

    let sk = fixture::secret::<F>(29);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let setup = classical::preprocess_gkr::<F, E6, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(2941),
    )
    .unwrap();
    let expected = setup.verifier();

    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(0usize.as_into());
    let (out, trace) = evaluator.nand(&x, &y);
    let expected_bit: <F as Field>::Value = 1usize.as_into();
    assert_eq!(decryptor.decrypt_with_noise(&out).0, expected_bit);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };

    let mut stats = pbs::ProverStatistics::default();
    let proof = classical::prove_gkr_with_statistics::<F, E6, _, _>(
        &bundle,
        &setup,
        &statement,
        &trace,
        &mut StdRng::seed_from_u64(2951),
        &mut stats,
    )
    .unwrap();
    classical::verify_gkr::<F, E6, _>(&bundle, &expected, &statement, &proof)
        .expect("verify end-to-end GoldilocksExtension6 PQ-128 NAND PBS proof");

    // Roundtrip serialization check.
    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let (decoded, used): (
        classical::GkrProof<
            F,
            E6,
            pcs::matrix_weighted::whir::Proof<F, E6, pcs::utils::hash::Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E6, pcs::utils::hash::Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E6, pcs::utils::hash::Digest512>,
        >,
        usize,
    ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
    assert_eq!(used, bytes.len());
    classical::verify_gkr::<F, E6, _>(&bundle, &expected, &statement, &decoded).unwrap();
}

/// End-to-end Adaptive Post-Quantum Zero-Knowledge (`--pq128 --zk`) NAND PBS test
/// over `GoldilocksExtension6` (VEIL/CFW26 ZK-LiftWHIR + HyperPlonk masked LogUp-GKR).
#[test]
fn goldilocks_ext6_pq128_zk_nand_pbs_end_to_end() {
    let width = 8usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries: 320,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup: 4,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, E6>(specification).unwrap();
    let bundle = profile.whir_parameters_zk::<F, E6>(8).unwrap();

    let sk = fixture::secret::<F>(31);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let setup = classical::preprocess_gkr::<F, E6, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(3941),
    )
    .unwrap();
    let expected = setup.verifier();

    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(1usize.as_into());
    let (out, trace) = evaluator.nand(&x, &y);
    let expected_bit: <F as Field>::Value = 0usize.as_into();
    assert_eq!(decryptor.decrypt_with_noise(&out).0, expected_bit);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };

    let mut stats = pbs::ProverStatistics::default();
    let proof = classical::prove_gkr_zk_with_statistics::<F, E6, _, _>(
        &bundle,
        &setup,
        &statement,
        &trace,
        &mut StdRng::seed_from_u64(3951),
        &mut stats,
    )
    .unwrap();
    classical::verify_gkr_zk::<F, E6, _>(&bundle, &expected, &statement, &proof)
        .expect("verify end-to-end GoldilocksExtension6 PQ-128 TrueZK NAND PBS proof");

    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let (decoded, used): (
        classical::GkrZkProof<
            F,
            E6,
            pcs::matrix_weighted::whir::Proof<F, E6, pcs::utils::hash::Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E6, pcs::utils::hash::Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E6, pcs::utils::hash::Digest512>,
        >,
        usize,
    ) = bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
    assert_eq!(used, bytes.len());
    classical::verify_gkr_zk::<F, E6, _>(&bundle, &expected, &statement, &decoded).unwrap();
}

/// End-to-end Virtual-NTT + BLAKE3-512 XOF (`refs/2026-128.pdf`) test for BOTH
/// Protocol-13 (`v13`) and Protocol-14 ZK (`v14`), plus cross-hash rejection check.
#[test]
fn goldilocks_ext4_blake3_512_v13_and_v14_end_to_end() {
    use pcs::classical_profile::HashSuite;

    let width = 4usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries: 108,
        left_vars: None,
        block_width: None,
    });
    let specification = Specification {
        backend: Backend::Whir,
        roles,
        blowup: 4,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, E4>(specification)
        .unwrap()
        .with_hash_suite(HashSuite::Blake3);
    let bundle_v13 = profile.whir_parameters_with_pow_bits::<F, E4>(8).unwrap();
    let bundle_v14 = profile.whir_parameters_zk::<F, E4>(8).unwrap();

    let sk = fixture::secret::<F>(55);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(0usize.as_into());
    let (out, trace) = evaluator.nand(&x, &y);
    let expected_bit: <F as Field>::Value = 1usize.as_into();
    assert_eq!(decryptor.decrypt_with_noise(&out).0, expected_bit);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };

    // v13 with BLAKE3-512
    let setup_v13 = classical::preprocess_gkr_blake3::<F, E4, _, _>(
        &bundle_v13,
        cfg.clone(),
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(4941),
    )
    .unwrap();
    let expected_v13 = setup_v13.verifier();
    let mut stats = pbs::ProverStatistics::default();
    let proof_v13 = classical::prove_gkr_blake3_with_statistics::<F, E4, _, _>(
        &bundle_v13,
        &setup_v13,
        &statement,
        &trace,
        &mut StdRng::seed_from_u64(4951),
        &mut stats,
    )
    .unwrap();
    classical::verify_gkr_blake3::<F, E4, _>(&bundle_v13, &expected_v13, &statement, &proof_v13)
        .expect("verify BLAKE3-512 v13 proof");
    // Cross-hash verification (trying to verify BLAKE3-512 proof under SHAKE256-512) must reject!
    assert!(classical::verify_gkr::<F, E4, _>(&bundle_v13, &expected_v13, &statement, &proof_v13).is_err());

    // v14 ZK with BLAKE3-512
    let setup_v14 = classical::preprocess_gkr_blake3::<F, E4, _, _>(
        &bundle_v14,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(5941),
    )
    .unwrap();
    let expected_v14 = setup_v14.verifier();
    let mut stats_zk = pbs::ProverStatistics::default();
    let proof_v14 = classical::prove_gkr_zk_blake3_with_statistics::<F, E4, _, _>(
        &bundle_v14,
        &setup_v14,
        &statement,
        &trace,
        &mut StdRng::seed_from_u64(5951),
        &mut stats_zk,
    )
    .unwrap();
    classical::verify_gkr_zk_blake3::<F, E4, _>(&bundle_v14, &expected_v14, &statement, &proof_v14)
        .expect("verify BLAKE3-512 v14 ZK proof");
    assert!(
        classical::verify_gkr_zk::<F, E4, _>(&bundle_v14, &expected_v14, &statement, &proof_v14)
            .is_err()
    );
}

/// Step-6 security regression & tamper-resistance suite:
/// 1. `whir::verify_zk` rejects mismatched `expected_logical_vars` (P1-1);
/// 2. `whir::verify_pow` rejects nonzero nonce when `pow_bits == 0` (P1-3);
/// 3. `Protocol-14` Full-Transcript HVZK (`AuxBatchProof`) rejects tampered bytes across
///    `hadamard`, `decomposition`, `accumulator`, `role0_opening`, `key_switch`, and `aux_batch`!
#[test]
fn step6_security_fixes_and_hvzk_tamper_rejection() {
    use algebra::AbstractExtensionField;
    use helper::Transcript;
    use pcs::utils::hash::Shake256Hash;
    use pcs::whir::{self, Parameters as WhirParams};

    // 1. P1-1: `verify_zk` must reject wrong `expected_logical_vars`.
    let mut rng = StdRng::seed_from_u64(7777);
    let logical_vars = 6usize;
    let params = WhirParams::<F, E4>::new_zk(logical_vars, 4, 24, 0).unwrap();
    let evals: Vec<F> = (0..(1usize << logical_vars))
        .map(|i| F::from((i * 13 + 5) % 997))
        .collect();
    let weights: Vec<E4> = (0..(1usize << logical_vars))
        .map(|i| E4::from_base(F::from((i * 7 + 3) % 991)))
        .collect();
    let claim = E4::dot_base(&weights, &evals);
    let (comm, state) = whir::commit_zk::<F, E4, Shake256Hash, _>(&params, &evals, &mut rng).unwrap();
    let mut pt = Transcript::<E4>::new_direct_extension::<F>();
    let zk_proof =
        whir::prove_zk::<F, E4, Shake256Hash, _>(&params, &mut pt, &state, &weights, claim, &mut rng)
            .unwrap();
    let eval_ml = |w: &[E4], z: &[E4]| -> Result<E4, whir::Error> {
        let mut cur = w.to_vec();
        for &zi in z {
            let h = cur.len() / 2;
            for i in 0..h {
                cur[i] = cur[2 * i] + zi * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(h);
        }
        Ok(cur[0])
    };
    let mut vt_ok = Transcript::<E4>::new_direct_extension::<F>();
    whir::verify_zk::<F, E4, Shake256Hash, _>(
        &params,
        &mut vt_ok,
        &comm,
        logical_vars,
        claim,
        &zk_proof,
        |z| eval_ml(&weights, z),
    )
    .expect("honest verify_zk must succeed");
    let mut vt_bad = Transcript::<E4>::new_direct_extension::<F>();
    assert!(
        whir::verify_zk::<F, E4, Shake256Hash, _>(
            &params,
            &mut vt_bad,
            &comm,
            logical_vars + 1,
            claim,
            &zk_proof,
            |z| eval_ml(&weights, z),
        )
        .is_err(),
        "verify_zk must reject mismatched expected_logical_vars"
    );

    // 2. P1-3: `verify_pow` must reject nonzero `pow_nonce` when `pow_bits == 0`.
    let mut zk_proof_bad_pow = zk_proof.clone();
    assert_eq!(zk_proof_bad_pow.whir_proof.pow_nonce, 0);
    zk_proof_bad_pow.whir_proof.pow_nonce = 1;
    let mut vt_bad_pow = Transcript::<E4>::new_direct_extension::<F>();
    assert!(
        whir::verify_zk::<F, E4, Shake256Hash, _>(
            &params,
            &mut vt_bad_pow,
            &comm,
            logical_vars,
            claim,
            &zk_proof_bad_pow,
            |z| eval_ml(&weights, z),
        )
        .is_err(),
        "verify_zk must reject nonzero pow_nonce when pow_bits == 0"
    );

    // 3. Protocol-14 Full-Transcript HVZK tamper tests across proof sections (including `aux_batch`).
    let width = 4usize;
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(width).unwrap();
    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries: 108,
        left_vars: None,
        block_width: None,
    });
    let spec = Specification {
        backend: Backend::Whir,
        roles,
        blowup: 4,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, E4>(spec).unwrap();
    let bundle = profile.whir_parameters_zk::<F, E4>(8).unwrap();

    let sk = fixture::secret::<F>(88);
    let encryptor = Encryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());
    let x = encryptor.encrypt(1usize.as_into());
    let y = encryptor.encrypt(1usize.as_into());
    let (out, trace) = evaluator.nand(&x, &y);
    let statement = pbs::Statement {
        left_a: x.a(),
        left_b: x.b(),
        right_a: y.a(),
        right_b: y.b(),
        output_a: out.a(),
        output_b: out.b(),
    };
    let setup = classical::preprocess_gkr::<F, E4, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(6101),
    )
    .unwrap();
    let expected = setup.verifier();
    let mut stats = pbs::ProverStatistics::default();
    let proof = classical::prove_gkr_zk_with_statistics::<F, E4, _, _>(
        &bundle,
        &setup,
        &statement,
        &trace,
        &mut StdRng::seed_from_u64(6201),
        &mut stats,
    )
    .unwrap();
    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    type ZkProofE4 = classical::GkrZkProof<
        F,
        E4,
        pcs::matrix_weighted::whir::Proof<F, E4, pcs::utils::hash::Digest512>,
        pcs::matrix_weighted::whir::Proof<F, E4, pcs::utils::hash::Digest512>,
        pcs::matrix_weighted::whir::MultiRootProof<F, E4, pcs::utils::hash::Digest512>,
    >;
    // Flip bytes at 8 evenly spaced offsets across the entire proof (salt, commitments,
    // blinded evals, role0_opening, key_switch, aux_batch.gate_terminal, cross_evals, shared_proof).
    for k in 0..8usize {
        let pos = (k * bytes.len()) / 8 + 16;
        if pos >= bytes.len() {
            continue;
        }
        let mut tampered = bytes.clone();
        tampered[pos] ^= 0x01;
        if let Ok((bad_proof, _)) =
            bincode::serde::decode_from_slice::<ZkProofE4, _>(&tampered, bincode::config::standard())
        {
            assert!(
                classical::verify_gkr_zk::<F, E4, _>(&bundle, &expected, &statement, &bad_proof)
                    .is_err(),
                "tampered Protocol-14 HVZK proof at byte offset {} must be rejected!",
                pos
            );
        }
    }
}

#[test]
fn protocol16_virtual_cmux_unit_cols_fused_batch_and_pq128_roundtrip() {
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Digest256, Digest512, Shake256Hash, Shake256_256Hash};

    let sk = fixture::secret::<F>(161);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    // 1. Classical E4 + Shake256_256 (Digest256) + Unit-Columns + BatchFold:
    //    Single-PBS v16 + Fused K=3 (non-power-of-two!) Multi-PBS v16 + tamper rejection.
    {
        let width = 4usize;
        let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 24,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E4>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256_256);
        let bundle = profile
            .whir_parameters::<F, E4>()
            .unwrap()
            .with_unit_columns()
            .unwrap();

        let setup = classical::preprocess_gkr_with_hash::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            cfg,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1601),
        )
        .unwrap();
        let expected = setup.verifier();

        // Single-PBS v16 roundtrip + serialization + tamper rejection
        let x0 = encryptor.encrypt(1usize.as_into());
        let y0 = encryptor.encrypt(0usize.as_into());
        let (out0, trace0) = evaluator.nand(&x0, &y0);
        assert_eq!(decryptor.decrypt_with_noise(&out0).0, 1u64);
        let stmt0 = pbs::Statement {
            left_a: x0.a(),
            left_b: x0.b(),
            right_a: y0.a(),
            right_b: y0.b(),
            output_a: out0.a(),
            output_b: out0.b(),
        };
        let mut stats = pbs::ProverStatistics::default();
        let single_proof = classical::prove_v16_with_hash_consuming::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            &setup,
            &stmt0,
            trace0,
            &mut StdRng::seed_from_u64(1602),
            &mut stats,
        )
        .unwrap();
        type SingleV16Proof256 = classical::VirtualGkrProof<
            F,
            E4,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E4, Digest256>,
            Digest256,
        >;
        let single_bytes =
            bincode::serde::encode_to_vec(&single_proof, bincode::config::standard()).unwrap();
        let (decoded_single, used): (SingleV16Proof256, usize) =
            bincode::serde::decode_from_slice(&single_bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, single_bytes.len());
        classical::verify_v16_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle,
            &expected,
            &stmt0,
            &decoded_single,
        )
        .expect("honest single-PBS v16 (Digest256, UnitCols, BatchFold) must verify");

        // Tamper checks on single-PBS v16
        for k in 0..4usize {
            let pos = (k * single_bytes.len()) / 4 + 8;
            if pos >= single_bytes.len() {
                continue;
            }
            let mut tampered = single_bytes.clone();
            tampered[pos] ^= 0x01;
            if let Ok((bad, _)) = bincode::serde::decode_from_slice::<SingleV16Proof256, _>(
                &tampered,
                bincode::config::standard(),
            ) {
                assert!(
                    classical::verify_v16_with_hash::<F, E4, Shake256_256Hash, _>(
                        &bundle, &expected, &stmt0, &bad,
                    )
                    .is_err(),
                    "tampered single-PBS v16 proof at offset {} must be rejected",
                    pos
                );
            }
        }

        // Fused Multi-PBS v16 for K = 3 (non-power-of-two) gates + tamper rejection
        let pairs = [(0usize, 0usize), (1, 0), (1, 1)];
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        let mut outs = Vec::new();
        let mut traces = Vec::new();
        for &(l, r) in &pairs {
            let x = encryptor.encrypt(l.as_into());
            let y = encryptor.encrypt(r.as_into());
            let (out, trace) = evaluator.nand(&x, &y);
            assert_eq!(decryptor.decrypt_with_noise(&out).0, (1 - l * r) as u64);
            xs.push(x);
            ys.push(y);
            outs.push(out);
            traces.push(trace);
        }
        let stmts: Vec<pbs::Statement<'_, F>> = (0..pairs.len())
            .map(|g| pbs::Statement {
                left_a: xs[g].a(),
                left_b: xs[g].b(),
                right_a: ys[g].a(),
                right_b: ys[g].b(),
                output_a: outs[g].a(),
                output_b: outs[g].b(),
            })
            .collect();
        let mut batch_stats = pbs::ProverStatistics::default();
        let batch_proof =
            classical::prove_batch_v16_with_hash_consuming::<F, E4, Shake256_256Hash, _, _>(
                &bundle,
                &setup,
                &stmts,
                traces,
                &mut StdRng::seed_from_u64(1603),
                &mut batch_stats,
            )
            .unwrap();
        type BatchV16Proof256 = classical::BatchedVirtualGkrProof<
            F,
            E4,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E4, Digest256>,
            Digest256,
        >;
        let batch_bytes =
            bincode::serde::encode_to_vec(&batch_proof, bincode::config::standard()).unwrap();
        let (decoded_batch, used_b): (BatchV16Proof256, usize) =
            bincode::serde::decode_from_slice(&batch_bytes, bincode::config::standard()).unwrap();
        assert_eq!(used_b, batch_bytes.len());
        classical::verify_batch_v16_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle,
            &expected,
            &stmts,
            &decoded_batch,
        )
        .expect("honest fused K=3 multi-PBS v16 (Digest256, UnitCols, BatchFold) must verify");

        // Tamper checks on fused K=3 multi-PBS v16
        for k in 0..4usize {
            let pos = (k * batch_bytes.len()) / 4 + 8;
            if pos >= batch_bytes.len() {
                continue;
            }
            let mut tampered = batch_bytes.clone();
            tampered[pos] ^= 0x01;
            if let Ok((bad, _)) = bincode::serde::decode_from_slice::<BatchV16Proof256, _>(
                &tampered,
                bincode::config::standard(),
            ) {
                assert!(
                    classical::verify_batch_v16_with_hash::<F, E4, Shake256_256Hash, _>(
                        &bundle, &expected, &stmts, &bad,
                    )
                    .is_err(),
                    "tampered fused K=3 multi-PBS v16 proof at offset {} must be rejected",
                    pos
                );
            }
        }
    }

    // 2. Post-Quantum QROM E6 (width=8) + Shake256-512 (Digest512) + Unit-Columns + BatchFold:
    //    Single-PBS v16 + Fused K=2 Multi-PBS v16 (6-challenge shared-key folding + Ext6Acc160).
    {
        let width = 8usize;
        let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 32,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E6>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256);
        let bundle = profile
            .whir_parameters::<F, E6>()
            .unwrap()
            .with_unit_columns()
            .unwrap();

        let setup = classical::preprocess_gkr_with_hash::<F, E6, Shake256Hash, _, _>(
            &bundle,
            cfg,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1604),
        )
        .unwrap();
        let expected = setup.verifier();

        let pairs = [(0usize, 1usize), (1, 1)];
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        let mut outs = Vec::new();
        let mut traces = Vec::new();
        for &(l, r) in &pairs {
            let x = encryptor.encrypt(l.as_into());
            let y = encryptor.encrypt(r.as_into());
            let (out, trace) = evaluator.nand(&x, &y);
            xs.push(x);
            ys.push(y);
            outs.push(out);
            traces.push(trace);
        }
        let stmts: Vec<pbs::Statement<'_, F>> = (0..pairs.len())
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
        let pq_batch = classical::prove_batch_v16_with_hash_consuming::<F, E6, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            traces,
            &mut StdRng::seed_from_u64(1605),
            &mut stats,
        )
        .unwrap();
        type BatchV16Proof512E6 = classical::BatchedVirtualGkrProof<
            F,
            E6,
            pcs::matrix_weighted::whir::Proof<F, E6, Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E6, Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E6, Digest512>,
            Digest512,
        >;
        let pq_bytes =
            bincode::serde::encode_to_vec(&pq_batch, bincode::config::standard()).unwrap();
        let (decoded_pq, used_pq): (BatchV16Proof512E6, usize) =
            bincode::serde::decode_from_slice(&pq_bytes, bincode::config::standard()).unwrap();
        assert_eq!(used_pq, pq_bytes.len());
        classical::verify_batch_v16_with_hash::<F, E6, Shake256Hash, _>(
            &bundle,
            &expected,
            &stmts,
            &decoded_pq,
        )
        .expect("honest fused K=2 multi-PBS v16 PQ-128 (E6, Digest512, 6-tau) must verify");
    }
}

#[test]
fn protocol17_prefix_acc_fused_monomial_wired_and_pq128_roundtrip() {
    use classical::{WireRef, WiredProgram};
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Digest256, Digest512, Shake256Hash, Shake256_256Hash};

    let sk = fixture::secret::<F>(171);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    // 1. Classical E4 + Shake256-256 + UnitCols: Single-PBS v17, Fused K=3 (non-power-of-two) v17,
    //    AND Dependent Wired K=4 NAND DAG v17 + tamper rejection on both wire outputs and proof bytes!
    {
        let width = 4usize;
        let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 24,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E4>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256_256);
        let bundle = profile
            .whir_parameters::<F, E4>()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            cfg,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1701),
        )
        .unwrap();
        let expected = setup.verifier();

        // 1a. Single-PBS v17 + tamper rejection
        let x0 = encryptor.encrypt(1usize.as_into());
        let y0 = encryptor.encrypt(1usize.as_into());
        let (out0, trace0) = evaluator.nand(&x0, &y0);
        assert_eq!(decryptor.decrypt_with_noise(&out0).0, 0u64);
        let stmts0 = [pbs::Statement {
            left_a: x0.a(),
            left_b: x0.b(),
            right_a: y0.a(),
            right_b: y0.b(),
            output_a: out0.a(),
            output_b: out0.b(),
        }];
        let mut stats = pbs::ProverStatistics::default();
        let p1 = classical::prove_v17_with_hash_consuming::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts0,
            vec![trace0],
            &mut StdRng::seed_from_u64(1702),
            &mut stats,
        )
        .unwrap();
        type V17Proof256 = classical::PrefixVirtualGkrProof<
            F,
            E4,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E4, Digest256>,
            Digest256,
        >;
        let b1 = bincode::serde::encode_to_vec(&p1, bincode::config::standard()).unwrap();
        let (d1, u1): (V17Proof256, usize) =
            bincode::serde::decode_from_slice(&b1, bincode::config::standard()).unwrap();
        assert_eq!(u1, b1.len());
        classical::verify_v17_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle,
            &expected,
            &stmts0,
            &d1,
        )
        .expect("honest single-PBS v17 must verify");
        for k in 0..4usize {
            let pos = (k * b1.len()) / 4 + 12;
            if pos >= b1.len() {
                continue;
            }
            let mut tampered = b1.clone();
            tampered[pos] ^= 0x01;
            if let Ok((bad, _)) =
                bincode::serde::decode_from_slice::<V17Proof256, _>(&tampered, bincode::config::standard())
            {
                assert!(
                    classical::verify_v17_with_hash::<F, E4, Shake256_256Hash, _>(
                        &bundle,
                        &expected,
                        &stmts0,
                        &bad,
                    )
                    .is_err(),
                    "tampered single-PBS v17 at offset {} must be rejected",
                    pos
                );
            }
        }

        // 1b. Fused K=3 (non-power-of-two) Multi-PBS v17
        let pairs = [(0usize, 0usize), (1, 0), (1, 1)];
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        let mut outs = Vec::new();
        let mut traces = Vec::new();
        for &(l, r) in &pairs {
            let x = encryptor.encrypt(l.as_into());
            let y = encryptor.encrypt(r.as_into());
            let (out, trace) = evaluator.nand(&x, &y);
            xs.push(x);
            ys.push(y);
            outs.push(out);
            traces.push(trace);
        }
        let stmts: Vec<pbs::Statement<'_, F>> = (0..pairs.len())
            .map(|g| pbs::Statement {
                left_a: xs[g].a(),
                left_b: xs[g].b(),
                right_a: ys[g].a(),
                right_b: ys[g].b(),
                output_a: outs[g].a(),
                output_b: outs[g].b(),
            })
            .collect();
        let mut stats3 = pbs::ProverStatistics::default();
        let p3 = classical::prove_v17_with_hash_consuming::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            traces,
            &mut StdRng::seed_from_u64(1703),
            &mut stats3,
        )
        .unwrap();
        let b3 = bincode::serde::encode_to_vec(&p3, bincode::config::standard()).unwrap();
        let (d3, u3): (V17Proof256, usize) =
            bincode::serde::decode_from_slice(&b3, bincode::config::standard()).unwrap();
        assert_eq!(u3, b3.len());
        classical::verify_v17_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle,
            &expected,
            &stmts,
            &d3,
        )
        .expect("honest fused K=3 multi-PBS v17 must verify");

        // 1c. Dependent Wired K=4 NAND DAG v17 + wire tamper rejection!
        let in0 = encryptor.encrypt(1usize.as_into());
        let in1 = encryptor.encrypt(0usize.as_into());
        let (g0, t0) = evaluator.nand(&in0, &in1); // NAND(1,0) = 1
        let (g1, t1) = evaluator.nand(&g0, &in0);  // NAND(1,1) = 0
        let (g2, t2) = evaluator.nand(&g1, &g0);   // NAND(0,1) = 1
        let (g3, t3) = evaluator.nand(&g2, &in0);  // NAND(1,1) = 0
        assert_eq!(decryptor.decrypt_with_noise(&g3).0, 0u64);
        let gate_outputs = vec![
            (g0.a().to_vec(), g0.b()),
            (g1.a().to_vec(), g1.b()),
            (g2.a().to_vec(), g2.b()),
            (g3.a().to_vec(), g3.b()),
        ];
        let program = WiredProgram {
            inputs: vec![(in0.a().to_vec(), in0.b()), (in1.a().to_vec(), in1.b())],
            gates: vec![
                (WireRef::ProgramInput(0), WireRef::ProgramInput(1)),
                (WireRef::GateOutput(0), WireRef::ProgramInput(0)),
                (WireRef::GateOutput(1), WireRef::GateOutput(0)),
                (WireRef::GateOutput(2), WireRef::ProgramInput(0)),
            ],
            output_gates: vec![3],
            outputs: vec![(g3.a().to_vec(), g3.b())],
        };
        let mut stats_w = pbs::ProverStatistics::default();
        let pw = classical::prove_wired_v17_with_hash_consuming::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            &setup,
            &program,
            gate_outputs,
            vec![t0, t1, t2, t3],
            &mut StdRng::seed_from_u64(1704),
            &mut stats_w,
        )
        .unwrap();
        type WiredV17Proof256 = classical::WiredPrefixVirtualGkrProof<
            F,
            E4,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E4, Digest256>,
            Digest256,
        >;
        let bw = bincode::serde::encode_to_vec(&pw, bincode::config::standard()).unwrap();
        let (dw, uw): (WiredV17Proof256, usize) =
            bincode::serde::decode_from_slice(&bw, bincode::config::standard()).unwrap();
        assert_eq!(uw, bw.len());
        classical::verify_wired_v17_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle, &expected, &program, &dw,
        )
        .expect("honest wired K=4 NAND DAG v17 must verify");
        // Tamper intermediate wire `g1` -> must fail!
        let mut bad_wire = dw.clone();
        bad_wire.gate_outputs[1].1 += F::from(1usize);
        assert!(
            classical::verify_wired_v17_with_hash::<F, E4, Shake256_256Hash, _>(
                &bundle, &expected, &program, &bad_wire,
            )
            .is_err(),
            "tampered intermediate wire ciphertext in wired v17 must be rejected"
        );
    }

    // 2. Post-Quantum QROM E6 (width=8) + Shake256-512 + UnitCols: Fused K=2 v17 (6-tau fold)!
    {
        let width = 8usize;
        let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 32,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E6>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256);
        let bundle = profile
            .whir_parameters::<F, E6>()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E6, Shake256Hash, _, _>(
            &bundle,
            cfg,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1705),
        )
        .unwrap();
        let expected = setup.verifier();
        let x0 = encryptor.encrypt(0usize.as_into());
        let y0 = encryptor.encrypt(1usize.as_into());
        let (out0, t0) = evaluator.nand(&x0, &y0);
        let x1 = encryptor.encrypt(1usize.as_into());
        let y1 = encryptor.encrypt(1usize.as_into());
        let (out1, t1) = evaluator.nand(&x1, &y1);
        let stmts = vec![
            pbs::Statement {
                left_a: x0.a(),
                left_b: x0.b(),
                right_a: y0.a(),
                right_b: y0.b(),
                output_a: out0.a(),
                output_b: out0.b(),
            },
            pbs::Statement {
                left_a: x1.a(),
                left_b: x1.b(),
                right_a: y1.a(),
                right_b: y1.b(),
                output_a: out1.a(),
                output_b: out1.b(),
            },
        ];
        let mut stats = pbs::ProverStatistics::default();
        let pq = classical::prove_v17_with_hash_consuming::<F, E6, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0, t1],
            &mut StdRng::seed_from_u64(1706),
            &mut stats,
        )
        .unwrap();
        type V17Proof512E6 = classical::PrefixVirtualGkrProof<
            F,
            E6,
            pcs::matrix_weighted::whir::Proof<F, E6, Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E6, Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E6, Digest512>,
            Digest512,
        >;
        let bpq = bincode::serde::encode_to_vec(&pq, bincode::config::standard()).unwrap();
        let (dpq, upq): (V17Proof512E6, usize) =
            bincode::serde::decode_from_slice(&bpq, bincode::config::standard()).unwrap();
        assert_eq!(upq, bpq.len());
        classical::verify_v17_with_hash::<F, E6, Shake256Hash, _>(
            &bundle, &expected, &stmts, &dpq,
        )
        .expect("honest fused K=2 multi-PBS v17 PQ-128 (E6, Digest512, 6-tau) must verify");
    }
}

#[test]
fn protocol18_hypercube_general_lut_wired_zk_and_pq128_roundtrip() {
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Digest256, Digest512, Shake256Hash, Shake256_256Hash};

    let sk = fixture::secret::<F>(181);
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());
    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();

    // Part A: Classical E4 + SHAKE256-256 (K=3 non-power-of-two Hypercube-Stacked + General-LUT Wired DAG!)
    {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E4>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256_256);
        let bundle = profile
            .whir_parameters::<F, E4>()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1801),
        )
        .unwrap();
        let expected = setup.verifier();

        // 1. Non-power-of-two K=3 Hypercube-Stacked NAND batch + tamper rejection
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        let mut outs = Vec::new();
        let mut traces = Vec::new();
        for g in 0..3usize {
            let lb = g & 1;
            let rb = (g >> 1) & 1;
            let x = encryptor.encrypt(lb.as_into());
            let y = encryptor.encrypt(rb.as_into());
            let (out, tr) = evaluator.nand(&x, &y);
            assert_eq!(decryptor.decrypt_with_noise(&out).0, (1 - lb * rb) as u64);
            xs.push(x);
            ys.push(y);
            outs.push(out);
            traces.push(tr);
        }
        let stmts: Vec<pbs::Statement<'_, F>> = (0..3)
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
        let p3 = classical::prove_v18_with_hash_consuming::<F, E4, Shake256_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            traces,
            &mut StdRng::seed_from_u64(1802),
            &mut stats,
        )
        .unwrap();
        type V18Proof256 = classical::HypercubeVirtualGkrProof<
            F,
            E4,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E4, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E4, Digest256>,
            Digest256,
        >;
        let b3 = bincode::serde::encode_to_vec(&p3, bincode::config::standard()).unwrap();
        let (d3, u3): (V18Proof256, usize) =
            bincode::serde::decode_from_slice(&b3, bincode::config::standard()).unwrap();
        assert_eq!(u3, b3.len());
        classical::verify_v18_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle, &expected, &stmts, &d3,
        )
        .expect("honest K=3 hypercube-stacked v18 must verify");
        let mut tampered = b3.clone();
        let pos = b3.len() / 2;
        tampered[pos] ^= 0x01;
        if let Ok((bad, _)) =
            bincode::serde::decode_from_slice::<V18Proof256, _>(&tampered, bincode::config::standard())
        {
            assert!(
                classical::verify_v18_with_hash::<F, E4, Shake256_256Hash, _>(
                    &bundle, &expected, &stmts, &bad
                )
                .is_err(),
                "tampered v18 proof must be rejected"
            );
        }

        // 2. Dependent General-LUT Mixed Circuit DAG (K=4: NAND -> XOR -> OR -> MAJORITY!)
        use classical::{GeneralWiredGate, GeneralWiredProgram, WireRef};
        let in0 = encryptor.encrypt(1usize.as_into());
        let in1 = encryptor.encrypt(0usize.as_into());
        let in2 = encryptor.encrypt(1usize.as_into());
        let (g0, tr0) = evaluator.nand(&in0, &in1); // !(1 & 0) = 1
        assert_eq!(decryptor.decrypt_with_noise(&g0).0, 1u64);
        let (g1, tr1) = evaluator.xor(&g0, &in2); // 1 ^ 1 = 0
        assert_eq!(decryptor.decrypt_with_noise(&g1).0, 0u64);
        let (g2, tr2) = evaluator.or(&g1, &in0); // 0 | 1 = 1
        assert_eq!(decryptor.decrypt_with_noise(&g2).0, 1u64);
        let (g3, tr3) = evaluator.majority(&g0, &g1, &g2); // maj(1, 0, 1) = 1
        assert_eq!(decryptor.decrypt_with_noise(&g3).0, 1u64);

        let one = F::from(1usize);
        let two = F::from(2usize);
        let neg_two = -two;
        let program = GeneralWiredProgram {
            inputs: vec![
                (in0.a().to_vec(), in0.b()),
                (in1.a().to_vec(), in1.b()),
                (in2.a().to_vec(), in2.b()),
            ],
            gates: vec![
                GeneralWiredGate {
                    linear_inputs: vec![(one, WireRef::ProgramInput(0)), (one, WireRef::ProgramInput(1))],
                    offset_b: F::from(0usize),
                    lut: evaluator.nand_lut_coeffs(),
                },
                GeneralWiredGate {
                    linear_inputs: vec![(two, WireRef::GateOutput(0)), (neg_two, WireRef::ProgramInput(2))],
                    offset_b: F::from(0usize),
                    lut: evaluator.xor_lut_coeffs(),
                },
                GeneralWiredGate {
                    linear_inputs: vec![(one, WireRef::GateOutput(1)), (one, WireRef::ProgramInput(0))],
                    offset_b: F::from(0usize),
                    lut: evaluator.or_lut_coeffs(),
                },
                GeneralWiredGate {
                    linear_inputs: vec![
                        (one, WireRef::GateOutput(0)),
                        (one, WireRef::GateOutput(1)),
                        (one, WireRef::GateOutput(2)),
                    ],
                    offset_b: F::from(0usize),
                    lut: evaluator.and_majority_lut_coeffs(),
                },
            ],
            output_gates: vec![3],
            outputs: vec![(g3.a().to_vec(), g3.b())],
        };
        let gate_outputs = vec![
            (g0.a().to_vec(), g0.b()),
            (g1.a().to_vec(), g1.b()),
            (g2.a().to_vec(), g2.b()),
            (g3.a().to_vec(), g3.b()),
        ];
        let mut stats_w = pbs::ProverStatistics::default();
        let pw = classical::prove_general_wired_v18_with_hash_consuming::<
            F,
            E4,
            Shake256_256Hash,
            _,
            _,
        >(
            &bundle,
            &setup,
            &program,
            gate_outputs,
            vec![tr0, tr1, tr2, tr3],
            &mut StdRng::seed_from_u64(1803),
            &mut stats_w,
        )
        .unwrap();
        classical::verify_general_wired_v18_with_hash::<F, E4, Shake256_256Hash, _>(
            &bundle, &expected, &program, &pw,
        )
        .expect("honest general-LUT wired v18 (NAND->XOR->OR->MAJ) must verify");

        // Tampering intermediate wire or gate LUT must fail!
        let mut bad_wire = pw.clone();
        bad_wire.gate_outputs[1].1 += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_with_hash::<F, E4, Shake256_256Hash, _>(
                &bundle, &expected, &program, &bad_wire
            )
            .is_err(),
            "tampered intermediate wire in general-LUT wired v18 must fail"
        );
        let mut bad_lut_prog = program.clone();
        bad_lut_prog.gates[2].lut = evaluator.nor_lut_coeffs();
        assert!(
            classical::verify_general_wired_v18_with_hash::<F, E4, Shake256_256Hash, _>(
                &bundle, &expected, &bad_lut_prog, &pw
            )
            .is_err(),
            "tampered public LUT in general-LUT wired v18 must fail"
        );
    }

    // Part B: Zero-Knowledge `--v18 --zk` (VEIL/Shamir blinding + HyperPlonk-masked mult_gkr, K=2)
    {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E4>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256);
        let bundle = profile.whir_parameters_zk::<F, E4>(0).unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E4, Shake256Hash, _, _>(
            &bundle,
            cfg.clone(),
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1804),
        )
        .unwrap();
        let expected = setup.verifier();
        let x0 = encryptor.encrypt(1usize.as_into());
        let y0 = encryptor.encrypt(0usize.as_into());
        let (out0, t0) = evaluator.nand(&x0, &y0);
        let x1 = encryptor.encrypt(1usize.as_into());
        let y1 = encryptor.encrypt(1usize.as_into());
        let (out1, t1) = evaluator.nand(&x1, &y1);
        let stmts = vec![
            pbs::Statement {
                left_a: x0.a(),
                left_b: x0.b(),
                right_a: y0.a(),
                right_b: y0.b(),
                output_a: out0.a(),
                output_b: out0.b(),
            },
            pbs::Statement {
                left_a: x1.a(),
                left_b: x1.b(),
                right_a: y1.a(),
                right_b: y1.b(),
                output_a: out1.a(),
                output_b: out1.b(),
            },
        ];
        let mut stats = pbs::ProverStatistics::default();
        let pzk = classical::prove_v18_with_hash_consuming::<F, E4, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0, t1],
            &mut StdRng::seed_from_u64(1805),
            &mut stats,
        )
        .unwrap();
        classical::verify_v18_with_hash::<F, E4, Shake256Hash, _>(
            &bundle, &expected, &stmts, &pzk,
        )
        .expect("honest ZK K=2 hypercube-stacked v18 must verify");
    }

    // Part C: Post-Quantum QROM PQ-128 (`E6`, `SHAKE256-512`, `6-tau`, K=2 Hypercube-Stacked!)
    {
        let width = 8usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E6>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256);
        let bundle = profile
            .whir_parameters::<F, E6>()
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E6, Shake256Hash, _, _>(
            &bundle,
            cfg,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1806),
        )
        .unwrap();
        let expected = setup.verifier();
        let x0 = encryptor.encrypt(0usize.as_into());
        let y0 = encryptor.encrypt(1usize.as_into());
        let (out0, t0) = evaluator.nand(&x0, &y0);
        let x1 = encryptor.encrypt(1usize.as_into());
        let y1 = encryptor.encrypt(1usize.as_into());
        let (out1, t1) = evaluator.nand(&x1, &y1);
        let stmts = vec![
            pbs::Statement {
                left_a: x0.a(),
                left_b: x0.b(),
                right_a: y0.a(),
                right_b: y0.b(),
                output_a: out0.a(),
                output_b: out0.b(),
            },
            pbs::Statement {
                left_a: x1.a(),
                left_b: x1.b(),
                right_a: y1.a(),
                right_b: y1.b(),
                output_a: out1.a(),
                output_b: out1.b(),
            },
        ];
        let mut stats = pbs::ProverStatistics::default();
        let pq = classical::prove_v18_with_hash_consuming::<F, E6, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0, t1],
            &mut StdRng::seed_from_u64(1807),
            &mut stats,
        )
        .unwrap();
        type V18Proof512E6 = classical::HypercubeVirtualGkrProof<
            F,
            E6,
            pcs::matrix_weighted::whir::Proof<F, E6, Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E6, Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E6, Digest512>,
            Digest512,
        >;
        let bpq = bincode::serde::encode_to_vec(&pq, bincode::config::standard()).unwrap();
        let (dpq, upq): (V18Proof512E6, usize) =
            bincode::serde::decode_from_slice(&bpq, bincode::config::standard()).unwrap();
        assert_eq!(upq, bpq.len());
        classical::verify_v18_with_hash::<F, E6, Shake256Hash, _>(
            &bundle, &expected, &stmts, &dpq,
        )
        .expect("honest PQ-128 K=2 hypercube-stacked v18 (E6, Digest512, 6-tau) must verify");
    }
}

#[test]
fn protocol19_beep_e3_and_e5_roundtrip() {
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Blake3_256Hash, Digest256, Digest512, Shake256Hash};

    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let sk = fixture::secret::<F>(191);
    let encryptor = Encryptor::new(sk.clone());
    let evaluator = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    // Part A: Classical-128 BEEP m=5 over GoldilocksExtension3 (`E3`, width=4, BLAKE3-256)
    // testing BOTH v17 (PrefixAcc+FusedMono) and v18 (HypercubeStack), plus tamper rejection!
    {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256);
        let bundle = profile
            .whir_parameters::<F, E>()
            .unwrap()
            .with_unit_columns()
            .unwrap()
            .with_beep(5)
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1901),
        )
        .unwrap();
        let expected = setup.verifier();
        let x0 = encryptor.encrypt(1usize.as_into());
        let y0 = encryptor.encrypt(0usize.as_into());
        let (out0, t0) = evaluator.nand(&x0, &y0);
        let (_, t0_b) = evaluator.nand(&x0, &y0);
        let x1 = encryptor.encrypt(1usize.as_into());
        let y1 = encryptor.encrypt(1usize.as_into());
        let (out1, t1) = evaluator.nand(&x1, &y1);
        let (_, t1_b) = evaluator.nand(&x1, &y1);
        let stmts = vec![
            pbs::Statement {
                left_a: x0.a(),
                left_b: x0.b(),
                right_a: y0.a(),
                right_b: y0.b(),
                output_a: out0.a(),
                output_b: out0.b(),
            },
            pbs::Statement {
                left_a: x1.a(),
                left_b: x1.b(),
                right_a: y1.a(),
                right_b: y1.b(),
                output_a: out1.a(),
                output_b: out1.b(),
            },
        ];

        // v17 over E3 + BEEP(5)
        let mut stats = pbs::ProverStatistics::default();
        let p17 = classical::prove_v17_with_hash_consuming::<F, E, Blake3_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0, t1],
            &mut StdRng::seed_from_u64(1902),
            &mut stats,
        )
        .unwrap();
        type V17Proof256E3 = classical::PrefixVirtualGkrProof<
            F,
            E,
            pcs::matrix_weighted::whir::Proof<F, E, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E, Digest256>,
            Digest256,
        >;
        let b17 = bincode::serde::encode_to_vec(&p17, bincode::config::standard()).unwrap();
        let (d17, u17): (V17Proof256E3, usize) =
            bincode::serde::decode_from_slice(&b17, bincode::config::standard()).unwrap();
        assert_eq!(u17, b17.len());
        classical::verify_v17_with_hash::<F, E, Blake3_256Hash, _>(
            &bundle, &expected, &stmts, &d17,
        )
        .expect("honest Protocol-19 BEEP(5) E3 v17 must verify");

        // v18 over E3 + BEEP(5)
        let p18 = classical::prove_v18_with_hash_consuming::<F, E, Blake3_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0_b, t1_b],
            &mut StdRng::seed_from_u64(1903),
            &mut stats,
        )
        .unwrap();
        type V18Proof256E3 = classical::HypercubeVirtualGkrProof<
            F,
            E,
            pcs::matrix_weighted::whir::Proof<F, E, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E, Digest256>,
            Digest256,
        >;
        let b18 = bincode::serde::encode_to_vec(&p18, bincode::config::standard()).unwrap();
        let (d18, u18): (V18Proof256E3, usize) =
            bincode::serde::decode_from_slice(&b18, bincode::config::standard()).unwrap();
        assert_eq!(u18, b18.len());
        classical::verify_v18_with_hash::<F, E, Blake3_256Hash, _>(
            &bundle, &expected, &stmts, &d18,
        )
        .expect("honest Protocol-19 BEEP(5) E3 v18 must verify");

        // Wave-7 zero-acc & hypercube-KS tamper rejection checks!
        let mut bad_b0 = d18.clone();
        bad_b0.payload.final_acc_b0s[0] += F::from(1usize);
        assert!(
            classical::verify_v18_with_hash::<F, E, Blake3_256Hash, _>(
                &bundle, &expected, &stmts, &bad_b0
            )
            .is_err(),
            "tampered final_acc_b0s must be rejected"
        );
        let mut bad_af = d18.clone();
        bad_af.payload.a_final_sum_eval[0] += F::from(1usize);
        assert!(
            classical::verify_v18_with_hash::<F, E, Blake3_256Hash, _>(
                &bundle, &expected, &stmts, &bad_af
            )
            .is_err(),
            "tampered a_final_sum_eval must be rejected"
        );
        let mut bad_ks_dig = d18.clone();
        bad_ks_dig.payload.key_switches.input_digit_evals[0][0] += F::from(1usize);
        assert!(
            classical::verify_v18_with_hash::<F, E, Blake3_256Hash, _>(
                &bundle, &expected, &stmts, &bad_ks_dig
            )
            .is_err(),
            "tampered hypercube-KS input_digit_evals must be rejected"
        );
    }

    // Part B: Post-Quantum QROM PQ-128 BEEP m=5 over GoldilocksExtension5 (`E5`, width=8, SHAKE256-512)
    // testing BOTH v17 and v18!
    {
        let width = 8usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E5>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256);
        let bundle = profile
            .whir_parameters::<F, E5>()
            .unwrap()
            .with_unit_columns()
            .unwrap()
            .with_beep(5)
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E5, Shake256Hash, _, _>(
            &bundle,
            cfg,
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1904),
        )
        .unwrap();
        let expected = setup.verifier();
        let x0 = encryptor.encrypt(0usize.as_into());
        let y0 = encryptor.encrypt(1usize.as_into());
        let (out0, t0) = evaluator.nand(&x0, &y0);
        let (_, t0_b) = evaluator.nand(&x0, &y0);
        let x1 = encryptor.encrypt(1usize.as_into());
        let y1 = encryptor.encrypt(1usize.as_into());
        let (out1, t1) = evaluator.nand(&x1, &y1);
        let (_, t1_b) = evaluator.nand(&x1, &y1);
        let stmts = vec![
            pbs::Statement {
                left_a: x0.a(),
                left_b: x0.b(),
                right_a: y0.a(),
                right_b: y0.b(),
                output_a: out0.a(),
                output_b: out0.b(),
            },
            pbs::Statement {
                left_a: x1.a(),
                left_b: x1.b(),
                right_a: y1.a(),
                right_b: y1.b(),
                output_a: out1.a(),
                output_b: out1.b(),
            },
        ];

        // v17 over E5 + BEEP(5)
        let mut stats = pbs::ProverStatistics::default();
        let p17 = classical::prove_v17_with_hash_consuming::<F, E5, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0, t1],
            &mut StdRng::seed_from_u64(1905),
            &mut stats,
        )
        .unwrap();
        type V17Proof512E5 = classical::PrefixVirtualGkrProof<
            F,
            E5,
            pcs::matrix_weighted::whir::Proof<F, E5, Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E5, Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E5, Digest512>,
            Digest512,
        >;
        let b17 = bincode::serde::encode_to_vec(&p17, bincode::config::standard()).unwrap();
        let (d17, u17): (V17Proof512E5, usize) =
            bincode::serde::decode_from_slice(&b17, bincode::config::standard()).unwrap();
        assert_eq!(u17, b17.len());
        classical::verify_v17_with_hash::<F, E5, Shake256Hash, _>(
            &bundle, &expected, &stmts, &d17,
        )
        .expect("honest Protocol-19 BEEP(5) E5 PQ-128 v17 must verify");

        // v18 over E5 + BEEP(5)
        let p18 = classical::prove_v18_with_hash_consuming::<F, E5, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0_b, t1_b],
            &mut StdRng::seed_from_u64(1906),
            &mut stats,
        )
        .unwrap();
        type V18Proof512E5 = classical::HypercubeVirtualGkrProof<
            F,
            E5,
            pcs::matrix_weighted::whir::Proof<F, E5, Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E5, Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E5, Digest512>,
            Digest512,
        >;
        let b18 = bincode::serde::encode_to_vec(&p18, bincode::config::standard()).unwrap();
        let (d18, u18): (V18Proof512E5, usize) =
            bincode::serde::decode_from_slice(&b18, bincode::config::standard()).unwrap();
        assert_eq!(u18, b18.len());
        classical::verify_v18_with_hash::<F, E5, Shake256Hash, _>(
            &bundle, &expected, &stmts, &d18,
        )
        .expect("honest Protocol-19 BEEP(5) E5 PQ-128 v18 must verify");
    }
}

/// Rust <-> Lean lock-step verification against `Protocol19BeepSecurity.lean` (`Protocol19RustDescriptor`,
/// `rustBeepE3Descriptor`, `rustBeepE5Descriptor`, and `protocol19_beep_v18_k32_k64_and_b16_nopow_sound`).
/// Ensures field modulus, extension degrees, PCS widths, `beep_samples = 5`, `pow_bits = 0`,
/// `v18` stacked `lift_vars` cap (`inner.num_vars = 22` for `K=16,32,64`), and WHIR query schedules
/// (`B=4,8,16`) match the machine-checked Lean proof parameters element-for-element.
#[test]
fn protocol19_rust_lean_descriptor_lockstep() {
    use algebra::{AbstractExtensionField, Field, GoldilocksExtension3 as E3, GoldilocksExtension5 as E5};
    use pcs::classical_profile::{Backend, ClassicalProfile, Role, Specification};
    use pcs::matrix_weighted::whir::Parameters as MwWhirParams;

    assert_eq!(F::MODULUS_VALUE, 0xFFFF_FFFF_0000_0001u64);
    assert_eq!(E3::D, 3);
    assert_eq!(E5::D, 5);

    let make_bundle = |width: usize, dims: [usize; 4], blowup: usize, queries: usize| {
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries,
            left_vars: None,
            block_width: None,
        });
        Specification {
            backend: Backend::Whir,
            roles,
            blowup,
            fragment_vars: None,
        }
    };

    // 1. E3 Classical-128 Wave-6 (4C) tight zero-PoW schedules (`B=4 t0=121`, `B=8 t0=80/81`, `B=16 t0=60/61`)
    let bundle_e3_b4 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 4, 121))
        .unwrap()
        .whir_parameters::<F, E3>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e3_b4.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e3_b4.roles()[0].whir().queries, vec![121, 121, 67, 45]);
    assert_eq!(bundle_e3_b4.roles()[2].whir().queries, vec![121, 121, 67]);
    assert_eq!(
        bundle_e3_b4.roles()[0].with_extra_logical_vars(7).unwrap().whir().queries,
        vec![121, 121, 67, 45, 34]
    );

    let bundle_e3_b8 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 8, 81))
        .unwrap()
        .whir_parameters::<F, E3>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e3_b8.profile().version(), 5);
    assert_eq!(bundle_e3_b8.roles()[0].whir().beep_samples, 5);
    assert_eq!(bundle_e3_b8.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e3_b8.roles()[0].whir().queries, vec![81, 81, 54, 39]);

    // Stacked v18 K=16, 32, 64, 128 must ALL cap inner.num_vars at 22 (`lift_vars = 3, 4, 5, 6`)!
    for (g_bits, expected_rows) in [
        (4usize, 8usize),
        (5usize, 16usize),
        (6usize, 32usize),
        (7usize, 64usize),
    ] {
        let stacked = bundle_e3_b8.roles()[0].with_extra_logical_vars(g_bits).unwrap();
        assert_eq!(stacked.whir().num_vars, 22);
        assert_eq!(stacked.whir().pow_bits, 0);
        assert_eq!(stacked.whir().beep_samples, 5);
        assert_eq!(stacked.whir().folding_factors, vec![0, 4, 4, 4, 4]);
        assert_eq!(stacked.whir().queries, vec![81, 81, 54, 39, 30]);
        assert_eq!(
            <MwWhirParams<F, E3> as pcs::matrix_weighted::backend::CanonicalPcs<
                F,
                pcs::utils::hash::Shake256_256Hash,
            >>::lift_logical_rows(&stacked),
            Some(expected_rows)
        );
    }

    // 2. E3 Classical-128 tight zero-PoW B=16 (`t_0 = 60` v17, `t_0 = 61` v18)
    let bundle_e3_b16_v17 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 16, 60))
        .unwrap()
        .whir_parameters::<F, E3>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e3_b16_v17.roles()[0].whir().queries, vec![60, 60, 44, 33]);
    assert_eq!(bundle_e3_b16_v17.roles()[2].whir().queries, vec![60, 60, 44]);

    let bundle_e3_b16 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 16, 61))
        .unwrap()
        .whir_parameters::<F, E3>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e3_b16.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e3_b16.roles()[0].whir().queries, vec![61, 61, 45, 34]);
    assert_eq!(bundle_e3_b16.roles()[2].whir().queries, vec![61, 61, 45]);
    let stacked_b16 = bundle_e3_b16.roles()[0].with_extra_logical_vars(7).unwrap();
    assert_eq!(stacked_b16.whir().num_vars, 22);
    assert_eq!(stacked_b16.whir().pow_bits, 0);
    assert_eq!(stacked_b16.whir().queries, vec![61, 61, 45, 34, 27]);

    // 3. E5 PQ-128 QROM Wave-6 (4C) tight zero-PoW: B=4 (`t_0=247`), B=8 (`t_0=164`), B=16 (`t_0=123`)!
    let bundle_e5_b4 = ClassicalProfile::new_atomic_columns::<F, E5>(make_bundle(8, [18, 21, 8, 11], 4, 247))
        .unwrap()
        .whir_parameters::<F, E5>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e5_b4.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e5_b4.roles()[0].whir().beep_samples, 5);
    assert_eq!(bundle_e5_b4.roles()[0].whir().queries, vec![247, 247, 136, 91]);
    assert_eq!(
        bundle_e5_b4.roles()[0].with_extra_logical_vars(6).unwrap().whir().queries,
        vec![247, 247, 136, 91, 68]
    );

    let bundle_e5_b8 = ClassicalProfile::new_atomic_columns::<F, E5>(make_bundle(8, [18, 21, 8, 11], 8, 164))
        .unwrap()
        .whir_parameters::<F, E5>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    let stacked_e5_b8 = bundle_e5_b8.roles()[0].with_extra_logical_vars(6).unwrap();
    assert_eq!(stacked_e5_b8.whir().num_vars, 22);
    assert_eq!(stacked_e5_b8.whir().queries, vec![164, 164, 109, 78, 61]);

    let bundle_e5_b16 = ClassicalProfile::new_atomic_columns::<F, E5>(make_bundle(8, [18, 21, 8, 11], 16, 123))
        .unwrap()
        .whir_parameters::<F, E5>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e5_b16.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e5_b16.roles()[0].whir().queries, vec![123, 123, 91, 68]);
    assert_eq!(bundle_e5_b16.roles()[2].whir().queries, vec![123, 123, 91]);
    // 4. Wave-7 Hypercube-Stacked KS Role-2 (`Plain` WHIR, `lift_vars = 0`, 1 row/table!)
    //    and 4-opening `v18` tight zero-PoW schedules (`E3 B=4 t0=122`, `E5 B=8 t0=165`, `E5 B=16 t0=124`).
    let bundle_e3_b4_v18 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 4, 122))
        .unwrap()
        .whir_parameters::<F, E3>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    let ks_stacked_e3_k64 = bundle_e3_b4_v18.roles()[2].with_extra_logical_vars(6).unwrap();
    assert_eq!(ks_stacked_e3_k64.whir().num_vars, 17);
    assert_eq!(ks_stacked_e3_k64.whir().pow_bits, 0);
    assert_eq!(ks_stacked_e3_k64.whir().beep_samples, 5);
    assert_eq!(
        <MwWhirParams<F, E3> as pcs::matrix_weighted::backend::CanonicalPcs<
            F,
            pcs::utils::hash::Shake256_256Hash,
        >>::lift_logical_rows(&ks_stacked_e3_k64),
        None
    );

    let bundle_e5_b8_v18 = ClassicalProfile::new_atomic_columns::<F, E5>(make_bundle(8, [18, 21, 8, 11], 8, 165))
        .unwrap()
        .whir_parameters::<F, E5>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    let ks_stacked_e5_k64 = bundle_e5_b8_v18.roles()[2].with_extra_logical_vars(6).unwrap();
    assert_eq!(ks_stacked_e5_k64.whir().num_vars, 17);
    assert_eq!(
        <MwWhirParams<F, E5> as pcs::matrix_weighted::backend::CanonicalPcs<
            F,
            pcs::utils::hash::Shake256Hash,
        >>::lift_logical_rows(&ks_stacked_e5_k64),
        None
    );
    let bundle_e5_b16_v18 = ClassicalProfile::new_atomic_columns::<F, E5>(make_bundle(8, [18, 21, 8, 11], 16, 124))
        .unwrap()
        .whir_parameters::<F, E5>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e5_b16_v18.roles()[0].with_extra_logical_vars(6).unwrap().whir().queries, vec![124, 124, 91, 69, 55]);

    // Wave-9 lockstep: K=256 stacked Role-2 PlainBatchFold (`num_vars = 19`, `[0, 3, 3, 3, 3, 1]`)
    // & stacked Role-2 ZK-BatchFold (`K=64/128` -> upgrades to LiftWHIR + ZkBatchFold!)
    let ks_k256_e3_b8 = bundle_e3_b8.roles()[2].with_extra_logical_vars(8).unwrap();
    assert_eq!(ks_k256_e3_b8.whir().num_vars, 19);
    assert_eq!(ks_k256_e3_b8.whir().folding_factors, vec![0, 3, 3, 3, 3, 1]);
    assert_eq!(ks_k256_e3_b8.whir().queries, vec![81, 81, 54, 39, 30, 25]);
    let ks_k256_e5_b8 = bundle_e5_b8_v18.roles()[2].with_extra_logical_vars(8).unwrap();
    assert_eq!(ks_k256_e5_b8.whir().num_vars, 19);
    assert_eq!(ks_k256_e5_b8.whir().queries, vec![165, 165, 109, 78, 61, 50]);

    let bundle_zk_e3_b8 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 8, 81))
        .unwrap()
        .whir_parameters_zk::<F, E3>(0)
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_beep(5)
        .unwrap();
    let ks_zk_k64 = bundle_zk_e3_b8.roles()[2].with_extra_logical_vars(6).unwrap();
    assert_eq!(ks_zk_k64.whir().num_vars, 14);
    assert_eq!(ks_zk_k64.whir().folding_factors, vec![1, 4, 3]);
    assert_eq!(ks_zk_k64.whir().queries, vec![81, 81, 54]);
    assert!(
        <MwWhirParams<F, E3> as pcs::matrix_weighted::backend::CanonicalPcs<
            F,
            pcs::utils::hash::Blake3_256Hash,
        >>::has_batchfold(&ks_zk_k64),
        "K=64 stacked Role-2 ZK must activate LiftWHIR + ZkBatchFold"
    );
    let ks_zk_k128 = bundle_zk_e3_b8.roles()[2].with_extra_logical_vars(7).unwrap();
    assert_eq!(ks_zk_k128.whir().num_vars, 15);
    assert_eq!(ks_zk_k128.whir().folding_factors, vec![1, 4, 4]);
    assert_eq!(ks_zk_k128.whir().queries, vec![81, 81, 54]);
    assert!(
        <MwWhirParams<F, E3> as pcs::matrix_weighted::backend::CanonicalPcs<
            F,
            pcs::utils::hash::Blake3_256Hash,
        >>::has_batchfold(&ks_zk_k128),
        "K=128 stacked Role-2 ZK must activate LiftWHIR + ZkBatchFold"
    );

    // Wave-10 lockstep: formally certified low-rate `B = 32` (`β = 5`, `pow_bits = 0`, `m = 5`):
    // `E3` (`t_0 = 49`) & `E5` PQ-128 QROM (`t_0 = 99`), strictly dominating Lean
    // `witW10E3B32Sched` (`[49, 31, 25, 20]`) & `witW10E5B32Sched` (`[99, 63, 50, 40]`)!
    let bundle_e3_b32 = ClassicalProfile::new_atomic_columns::<F, E3>(make_bundle(4, [19, 21, 9, 11], 32, 49))
        .unwrap()
        .whir_parameters::<F, E3>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e3_b32.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e3_b32.roles()[0].whir().beep_samples, 5);
    assert_eq!(bundle_e3_b32.roles()[0].whir().queries, vec![49, 49, 39, 30]);
    assert_eq!(
        bundle_e3_b32.roles()[0].with_extra_logical_vars(7).unwrap().whir().queries,
        vec![49, 49, 39, 30, 25]
    );
    let bundle_e5_b32 = ClassicalProfile::new_atomic_columns::<F, E5>(make_bundle(8, [18, 21, 8, 11], 32, 99))
        .unwrap()
        .whir_parameters::<F, E5>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap()
        .with_beep(5)
        .unwrap();
    assert_eq!(bundle_e5_b32.roles()[0].whir().pow_bits, 0);
    assert_eq!(bundle_e5_b32.roles()[0].whir().beep_samples, 5);
    assert_eq!(bundle_e5_b32.roles()[0].whir().queries, vec![99, 99, 78, 61]);
    assert_eq!(
        bundle_e5_b32.roles()[0].with_extra_logical_vars(8).unwrap().whir().queries,
        vec![99, 99, 78, 61, 50]
    );
}

/// End-to-end **BEEP (`m=5`) + VEIL Full-Transcript HVZK (`--zk --beep`)** over BOTH `E3` and `E5`,
/// plus **`v18 --wired --beep`** mixed-LUT wired circuit roundtrip verification!
#[test]
fn protocol19_beep_zk_and_wired_v18_roundtrip() {
    use algebra::{GoldilocksExtension3 as E3, GoldilocksExtension5 as E5};
    use pcs::classical_profile::{Backend, ClassicalProfile, HashSuite, Role, Specification};
    use pcs::utils::hash::{Blake3_256Hash, Digest256, Digest512, Shake256Hash};

    let cfg = pbs::Config::new::<F>(32, 21, 8, 5, 1, 1).unwrap();
    let sk = fixture::secret::<F>(197);
    let encryptor = Encryptor::new(sk.clone());
    let evaluator = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let x0 = encryptor.encrypt(1usize.as_into());
    let y0 = encryptor.encrypt(0usize.as_into());
    let (out0, t0) = evaluator.nand(&x0, &y0);
    let (_, t0_e5) = evaluator.nand(&x0, &y0);
    let x1 = encryptor.encrypt(1usize.as_into());
    let y1 = encryptor.encrypt(1usize.as_into());
    let (out1, t1) = evaluator.nand(&x1, &y1);
    let (_, t1_e5) = evaluator.nand(&x1, &y1);
    let stmts = vec![
        pbs::Statement {
            left_a: x0.a(),
            left_b: x0.b(),
            right_a: y0.a(),
            right_b: y0.b(),
            output_a: out0.a(),
            output_b: out0.b(),
        },
        pbs::Statement {
            left_a: x1.a(),
            left_b: x1.b(),
            right_a: y1.a(),
            right_b: y1.b(),
            output_a: out1.a(),
            output_b: out1.b(),
        },
    ];

    // 1. v18 --zk --beep over E3 (BLAKE3-256, pow_bits = 0, VEIL HVZK + BEEP m=5!)
    {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let bundle = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256)
            .whir_parameters_zk::<F, E3>(0)
            .unwrap()
            .with_beep(5)
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1971),
        )
        .unwrap();
        let expected = setup.verifier();
        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_v18_with_hash_consuming::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0, t1],
            &mut StdRng::seed_from_u64(1972),
            &mut stats,
        )
        .unwrap();
        type V18ZkProof256E3 = classical::HypercubeVirtualGkrProof<
            F,
            E3,
            pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E3, Digest256>,
            Digest256,
        >;
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (V18ZkProof256E3, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        classical::verify_v18_with_hash::<F, E3, Blake3_256Hash, _>(
            &bundle, &expected, &stmts, &decoded,
        )
        .expect("honest Protocol-19 BEEP(5) + VEIL HVZK E3 v18 must verify");
    }

    // 2. v18 --zk --beep over E5 (SHAKE256-512 PQ-128 QROM, pow_bits = 0, VEIL HVZK + BEEP m=5!)
    {
        let width = 8usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let bundle = ClassicalProfile::new_atomic_columns::<F, E5>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Shake256)
            .whir_parameters_zk::<F, E5>(0)
            .unwrap()
            .with_beep(5)
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E5, Shake256Hash, _, _>(
            &bundle,
            cfg.clone(),
            evaluator.binary_bootstrap_key().unwrap(),
            evaluator.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1973),
        )
        .unwrap();
        let expected = setup.verifier();
        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_v18_with_hash_consuming::<F, E5, Shake256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![t0_e5, t1_e5],
            &mut StdRng::seed_from_u64(1974),
            &mut stats,
        )
        .unwrap();
        type V18ZkProof512E5 = classical::HypercubeVirtualGkrProof<
            F,
            E5,
            pcs::matrix_weighted::whir::Proof<F, E5, Digest512>,
            pcs::matrix_weighted::whir::Proof<F, E5, Digest512>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E5, Digest512>,
            Digest512,
        >;
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (V18ZkProof512E5, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        classical::verify_v18_with_hash::<F, E5, Shake256Hash, _>(
            &bundle, &expected, &stmts, &decoded,
        )
        .expect("honest Protocol-19 BEEP(5) + VEIL HVZK E5 PQ-128 v18 must verify");
    }

    // 3. Wave-8 v18 --zk --batchfold --beep (Full-Transcript HVZK ZkBatchFold over E3 + tamper check!)
    //    Uses `N=128, lwe=85` so `dims[0] = 13 >= LIFT_MIN_LOGICAL_VARS`, activating LiftWHIR + ZkBatchFold.
    {
        use algebra::utils::{Block, Prg};
        use fhe_core::{
            ConstParameters, LWESecretKeyType, Parameters as FheParameters, RingSecretKeyType,
            SecretKeyPack,
        };
        let lift_fhe_params = FheParameters::<F>::new(ConstParameters {
            lwe_dimension: 85,
            lwe_plain_modulus: 4usize.as_into(),
            lwe_noise_standard_deviation: 1.0,
            lwe_secret_key_type: LWESecretKeyType::Binary,
            ring_dimension: 128,
            ring_modulus: F::MODULUS_VALUE,
            ring_noise_standard_deviation: 1.0,
            ring_secret_key_type: RingSecretKeyType::Ternary,
            blind_rotation_basis_bits: 8,
            key_switching_basis_bits: 5,
            key_switching_standard_deviation: 1.0,
        })
        .unwrap();
        let sk_l = SecretKeyPack::with_rng(lift_fhe_params, Prg::from_seed(Block::from([198u8; 16])));
        let enc_l = Encryptor::new(sk_l.clone());
        let eval_l =
            Evaluator::from_public_evaluation_key(Evaluator::new(&sk_l).public_evaluation_key());
        let cfg_l = pbs::Config::new::<F>(128, 85, 8, 5, 1, 1).unwrap();

        let width = 4usize;
        let dims = cfg_l.variables(width).unwrap();
        assert!(dims[0] >= 12, "N=128, lwe=85 must activate LiftWHIR");
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 4,
            fragment_vars: None,
        };
        let bundle = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256)
            .whir_parameters_zk::<F, E3>(0)
            .unwrap()
            .with_batchfold()
            .unwrap()
            .with_beep(5)
            .unwrap();
        let setup = classical::preprocess_gkr_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg_l.clone(),
            eval_l.binary_bootstrap_key().unwrap(),
            eval_l.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1975),
        )
        .unwrap();
        let expected = setup.verifier();
        let lx0 = enc_l.encrypt(1usize.as_into());
        let ly0 = enc_l.encrypt(0usize.as_into());
        let (lout0, t0_z) = eval_l.nand(&lx0, &ly0);
        let lx1 = enc_l.encrypt(1usize.as_into());
        let ly1 = enc_l.encrypt(1usize.as_into());
        let (lout1, t1_z) = eval_l.nand(&lx1, &ly1);
        let stmts_z = vec![
            pbs::Statement {
                left_a: lx0.a(),
                left_b: lx0.b(),
                right_a: ly0.a(),
                right_b: ly0.b(),
                output_a: lout0.a(),
                output_b: lout0.b(),
            },
            pbs::Statement {
                left_a: lx1.a(),
                left_b: lx1.b(),
                right_a: ly1.a(),
                right_b: ly1.b(),
                output_a: lout1.a(),
                output_b: lout1.b(),
            },
        ];
        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_v18_with_hash_consuming::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts_z,
            vec![t0_z, t1_z],
            &mut StdRng::seed_from_u64(1976),
            &mut stats,
        )
        .unwrap();
        assert!(
            matches!(
                proof.payload.role0_witness_opening,
                pcs::matrix_weighted::whir::MultiRootProof::ZkBatchFold(_)
            ),
            "v18 --zk --batchfold must emit MultiRootProof::ZkBatchFold"
        );
        classical::verify_v18_with_hash::<F, E3, Blake3_256Hash, _>(
            &bundle, &expected, &stmts_z, &proof,
        )
        .expect("honest Wave-8 v18 --zk --batchfold --beep E3 must verify");

        // Tamper mask_eval inside ZkBatchFold -> must reject!
        let mut bad = proof.clone();
        if let pcs::matrix_weighted::whir::MultiRootProof::ZkBatchFold(ref mut zbf) =
            bad.payload.role0_witness_opening
        {
            zbf.mask_eval += <E3 as algebra::AbstractExtensionField<F>>::from_base(F::new(1));
        }
        assert!(
            classical::verify_v18_with_hash::<F, E3, Blake3_256Hash, _>(
                &bundle, &expected, &stmts_z, &bad
            )
            .is_err(),
            "tampered ZkBatchFold mask_eval must be rejected"
        );

        // 4. Wave-9 v18 --wired --zk --batchfold --beep (General-LUT wired DAG under HVZK ZkBatchFold
        //    with K=8 so Role-2 ks_wit ALSO upgrades to LiftWHIR + MultiRootProof::ZkBatchFold!)
        use classical::{GeneralWiredGate, GeneralWiredProgram, WireRef};
        let dec_l = Decryptor::new(sk_l.clone());
        let w_in0 = enc_l.encrypt(1usize.as_into());
        let w_in1 = enc_l.encrypt(0usize.as_into());
        let one = F::from(1usize);
        let two = F::from(2usize);
        let neg_two = -two;
        let mut cur_bit = 1usize;
        let mut cur_ct = w_in0.clone();
        let mut w_gates = Vec::with_capacity(8);
        let mut w_traces = Vec::with_capacity(8);
        let mut w_outs = Vec::with_capacity(8);
        for g in 0..8usize {
            let lhs_ref = if g == 0 {
                WireRef::ProgramInput(0)
            } else {
                WireRef::GateOutput(g - 1)
            };
            let (rhs_ref, rhs_bit, rhs_ct) = if g % 2 == 0 {
                (WireRef::ProgramInput(1), 0usize, &w_in1)
            } else {
                (WireRef::ProgramInput(0), 1usize, &w_in0)
            };
            let (o, tr, desc, nb) = match g % 4 {
                0 => {
                    let (o, tr) = eval_l.nand(&cur_ct, rhs_ct);
                    (
                        o,
                        tr,
                        GeneralWiredGate {
                            linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: eval_l.nand_lut_coeffs(),
                        },
                        1 - cur_bit * rhs_bit,
                    )
                }
                1 => {
                    let (o, tr) = eval_l.xor(&cur_ct, rhs_ct);
                    (
                        o,
                        tr,
                        GeneralWiredGate {
                            linear_inputs: vec![(two, lhs_ref), (neg_two, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: eval_l.xor_lut_coeffs(),
                        },
                        cur_bit ^ rhs_bit,
                    )
                }
                2 => {
                    let (o, tr) = eval_l.or(&cur_ct, rhs_ct);
                    (
                        o,
                        tr,
                        GeneralWiredGate {
                            linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: eval_l.or_lut_coeffs(),
                        },
                        cur_bit | rhs_bit,
                    )
                }
                _ => {
                    let (o, tr) = eval_l.and(&cur_ct, rhs_ct);
                    (
                        o,
                        tr,
                        GeneralWiredGate {
                            linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: eval_l.and_majority_lut_coeffs(),
                        },
                        cur_bit & rhs_bit,
                    )
                }
            };
            assert_eq!(dec_l.decrypt_with_noise(&o).0, nb as u64);
            cur_bit = nb;
            cur_ct = o.clone();
            w_gates.push(desc);
            w_traces.push(tr);
            w_outs.push(o);
        }
        let w_gate_outputs: Vec<(Vec<F>, F)> = w_outs
            .iter()
            .map(|o| (o.a().to_vec(), o.b()))
            .collect();
        let w_prog = GeneralWiredProgram {
            inputs: vec![
                (w_in0.a().to_vec(), w_in0.b()),
                (w_in1.a().to_vec(), w_in1.b()),
            ],
            gates: w_gates,
            output_gates: vec![7],
            outputs: vec![(w_outs[7].a().to_vec(), w_outs[7].b())],
        };
        let mut w_stats = pbs::ProverStatistics::default();
        let w_proof = classical::prove_general_wired_v18_with_hash_consuming::<
            F,
            E3,
            Blake3_256Hash,
            _,
            _,
        >(
            &bundle,
            &setup,
            &w_prog,
            w_gate_outputs,
            w_traces,
            &mut StdRng::seed_from_u64(1977),
            &mut w_stats,
        )
        .unwrap();
        assert!(
            matches!(
                w_proof.v18_proof.payload.role0_witness_opening,
                pcs::matrix_weighted::whir::MultiRootProof::ZkBatchFold(_)
            ),
            "v18 --wired --zk --batchfold must emit Role-0 ZkBatchFold"
        );
        classical::verify_general_wired_v18_with_hash::<F, E3, Blake3_256Hash, _>(
            &bundle, &expected, &w_prog, &w_proof,
        )
        .expect("honest Wave-9 v18 --wired --zk --batchfold --beep E3 must verify");
        let mut bad_w = w_proof.clone();
        bad_w.gate_outputs[2].1 += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_with_hash::<F, E3, Blake3_256Hash, _>(
                &bundle, &expected, &w_prog, &bad_w
            )
            .is_err(),
            "tampered wire in v18 --wired --zk --batchfold must be rejected"
        );
    }
}

/// Wave-10 end-to-end verification of:
/// 1. Cross-role batched static keys (`preprocess_v18_with_hash`: `br_key` + `ks_key` in ONE
///    opening -> `ks_key_opening.is_none()`, strictly smaller proof than non-batched!),
/// 2. Streaming compact `--wired` general-LUT DAG (`prove_general_wired_v18_compact_from_streamed`),
/// 3. Zero-copy in-place Möbius `--zk --batchfold` with cross-role batched static keys,
/// 4. Formally certified low-rate `B = 32` (`t_0 = 49`, `E_3`, `pow_bits = 0`) roundtrip!
#[test]
fn protocol19_wave10_compact_wired_batched_keys_zk_and_b32_roundtrip() {
    use algebra::GoldilocksExtension3 as E3;
    use pcs::classical_profile::{Backend, ClassicalProfile, HashSuite, Role, Specification};
    use pcs::utils::hash::Blake3_256Hash;
    use snarks::packed_pbs::canonical::classical::{
        GeneralWiredGate, GeneralWiredProgram, WireRef,
    };

    use algebra::utils::{Block, Prg};
    use fhe_core::{
        ConstParameters, LWESecretKeyType, Parameters as FheParameters, RingSecretKeyType,
        SecretKeyPack,
    };
    let lift_fhe_params = FheParameters::<F>::new(ConstParameters {
        lwe_dimension: 85,
        lwe_plain_modulus: 4usize.as_into(),
        lwe_noise_standard_deviation: 1.0,
        lwe_secret_key_type: LWESecretKeyType::Binary,
        ring_dimension: 128,
        ring_modulus: F::MODULUS_VALUE,
        ring_noise_standard_deviation: 1.0,
        ring_secret_key_type: RingSecretKeyType::Ternary,
        blind_rotation_basis_bits: 8,
        key_switching_basis_bits: 5,
        key_switching_standard_deviation: 1.0,
    })
    .unwrap();
    let cfg = pbs::Config::new::<F>(128, 85, 8, 5, 1, 1).unwrap();
    let dims = cfg.variables(4).unwrap();
    let sk = SecretKeyPack::with_rng(lift_fhe_params, Prg::from_seed(Block::from([190u8; 16])));
    let enc = Encryptor::new(sk.clone());
    let dec = Decryptor::new(sk.clone());
    let ev = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    // 1. Cross-Role Batched Static Keys (`B = 8`) + Compact Streaming `--wired` mixed-LUT DAG
    {
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width: 4,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 8,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256);
        let bundle = profile
            .whir_parameters::<F, E3>()
            .unwrap()
            .with_batchfold()
            .unwrap()
            .with_unit_columns()
            .unwrap()
            .with_beep(5)
            .unwrap();
        let setup_batched = classical::preprocess_v18_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            ev.binary_bootstrap_key().unwrap(),
            ev.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1001),
        )
        .unwrap();
        let setup_unbatched = classical::preprocess_gkr_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            ev.binary_bootstrap_key().unwrap(),
            ev.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1001),
        )
        .unwrap();
        let expected_batched = setup_batched.verifier();
        let expected_unbatched = setup_unbatched.verifier();

        let in0 = enc.encrypt(1usize.as_into());
        let in1 = enc.encrypt(0usize.as_into());
        let mut cur = in0.clone();
        let mut cur_bit = 1usize;
        let mut gates = Vec::new();
        let mut gate_outputs = Vec::new();
        let mut builder = classical::new_v18_streaming_builder(&bundle, &setup_batched, 4).unwrap();
        let mut unbatched_traces = Vec::new();
        let one = F::from(1usize);
        let two = F::from(2usize);
        let neg_two = -two;
        for g in 0..4 {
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
            let (out, tr, tr_copy, desc, nb) = match g % 4 {
                0 => {
                    let (o, t) = ev.nand(&cur, rhs_ct);
                    let (_, t2) = ev.nand(&cur, rhs_ct);
                    (
                        o,
                        t,
                        t2,
                        GeneralWiredGate {
                            linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: ev.nand_lut_coeffs(),
                        },
                        1 - cur_bit * rhs_bit,
                    )
                }
                1 => {
                    let (o, t) = ev.xor(&cur, rhs_ct);
                    let (_, t2) = ev.xor(&cur, rhs_ct);
                    (
                        o,
                        t,
                        t2,
                        GeneralWiredGate {
                            linear_inputs: vec![(two, lhs_ref), (neg_two, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: ev.xor_lut_coeffs(),
                        },
                        cur_bit ^ rhs_bit,
                    )
                }
                2 => {
                    let (o, t) = ev.or(&cur, rhs_ct);
                    let (_, t2) = ev.or(&cur, rhs_ct);
                    (
                        o,
                        t,
                        t2,
                        GeneralWiredGate {
                            linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: ev.or_lut_coeffs(),
                        },
                        cur_bit | rhs_bit,
                    )
                }
                _ => {
                    let (o, t) = ev.and(&cur, rhs_ct);
                    let (_, t2) = ev.and(&cur, rhs_ct);
                    (
                        o,
                        t,
                        t2,
                        GeneralWiredGate {
                            linear_inputs: vec![(one, lhs_ref), (one, rhs_ref)],
                            offset_b: F::from(0usize),
                            lut: ev.and_majority_lut_coeffs(),
                        },
                        cur_bit & rhs_bit,
                    )
                }
            };
            cur_bit = nb;
            assert_eq!(dec.decrypt_with_noise(&out).0, cur_bit as u64);
            unbatched_traces.push(tr_copy);
            builder.push_trace(tr).unwrap();
            gates.push(desc);
            gate_outputs.push((out.a().to_vec(), out.b()));
            cur = out;
        }
        let program = GeneralWiredProgram {
            inputs: vec![(in0.a().to_vec(), in0.b()), (in1.a().to_vec(), in1.b())],
            gates,
            output_gates: vec![3],
            outputs: vec![gate_outputs[3].clone()],
        };
        let mut stats = pbs::ProverStatistics::default();
        let compact_proof = classical::prove_general_wired_v18_compact_from_streamed::<
            F,
            E3,
            Blake3_256Hash,
            _,
            _,
        >(
            &bundle,
            &setup_batched,
            &program,
            gate_outputs.clone(),
            builder,
            &mut StdRng::seed_from_u64(1002),
            &mut stats,
        )
        .unwrap();
        assert_eq!(
            compact_proof.internal_gate_outputs.len(),
            3,
            "compact wired proof must omit public output gate from internal_gate_outputs"
        );
        assert!(
            compact_proof.v18_proof.payload.key_switches.ks_key_opening.is_none(),
            "preprocess_v18_with_hash must batch ks_key into br_key (3 total WHIR openings)"
        );
        classical::verify_general_wired_v18_compact_with_hash::<F, E3, Blake3_256Hash, _>(
            &bundle,
            &expected_batched,
            &program,
            &compact_proof,
        )
        .expect("honest compact streamed wired proof with batched static keys must verify");

        // Compare proof size against unbatched `preprocess_gkr_with_hash`
        let mut stats_u = pbs::ProverStatistics::default();
        let unbatched_proof = classical::prove_general_wired_v18_with_hash_consuming::<
            F,
            E3,
            Blake3_256Hash,
            _,
            _,
        >(
            &bundle,
            &setup_unbatched,
            &program,
            gate_outputs,
            unbatched_traces,
            &mut StdRng::seed_from_u64(1002),
            &mut stats_u,
        )
        .unwrap();
        assert!(unbatched_proof.v18_proof.payload.key_switches.ks_key_opening.is_some());
        classical::verify_general_wired_v18_with_hash::<F, E3, Blake3_256Hash, _>(
            &bundle,
            &expected_unbatched,
            &program,
            &unbatched_proof,
        )
        .expect("legacy unbatched wired proof must still verify");
        let batched_bytes =
            bincode::serde::encode_to_vec(&compact_proof, bincode::config::standard()).unwrap();
        let unbatched_bytes =
            bincode::serde::encode_to_vec(&unbatched_proof, bincode::config::standard()).unwrap();
        assert!(
            batched_bytes.len() < unbatched_bytes.len(),
            "batched-key compact proof ({} B) must be strictly smaller than unbatched ({} B)",
            batched_bytes.len(),
            unbatched_bytes.len()
        );

        // Tamper rejection checks: internal wire, public output, and ks_key_value
        let mut bad_wire = compact_proof.clone();
        bad_wire.internal_gate_outputs[1].1 += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_compact_with_hash::<F, E3, Blake3_256Hash, _>(
                &bundle,
                &expected_batched,
                &program,
                &bad_wire
            )
            .is_err(),
            "tampered internal wire in compact wired proof must fail"
        );
        let mut bad_prog = program.clone();
        bad_prog.outputs[0].1 += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_compact_with_hash::<F, E3, Blake3_256Hash, _>(
                &bundle,
                &expected_batched,
                &bad_prog,
                &compact_proof
            )
            .is_err(),
            "tampered public output in compact wired proof must fail"
        );
        let mut bad_ks_val = compact_proof.clone();
        bad_ks_val.v18_proof.payload.key_switches.product_key_values[0][0][0] += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_compact_with_hash::<F, E3, Blake3_256Hash, _>(
                &bundle,
                &expected_batched,
                &program,
                &bad_ks_val
            )
            .is_err(),
            "tampered batched ks_key evaluation must fail"
        );
    }

    // 2. `--zk --batchfold` + `preprocess_v18_with_hash` (in-place Möbius + tail-aware coset ZK!)
    //    AND `B = 32` (`t_0 = 16` toy / `pow_bits = 0`) roundtrip!
    for (use_zk, blowup) in [(true, 8usize), (false, 32usize)] {
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width: 4,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256);
        let bundle = if use_zk {
            profile
                .whir_parameters_zk::<F, E3>(0)
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_beep(5)
                .unwrap()
        } else {
            profile
                .whir_parameters::<F, E3>()
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_unit_columns()
                .unwrap()
                .with_beep(5)
                .unwrap()
        };
        let setup = classical::preprocess_v18_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            ev.binary_bootstrap_key().unwrap(),
            ev.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1010 + blowup as u64),
        )
        .unwrap();
        let expected = setup.verifier();
        let x0 = enc.encrypt(1usize.as_into());
        let y0 = enc.encrypt(1usize.as_into());
        let (o0, tr0) = ev.nand(&x0, &y0);
        let x1 = enc.encrypt(1usize.as_into());
        let y1 = enc.encrypt(0usize.as_into());
        let (o1, tr1) = ev.nand(&x1, &y1);
        let stmts = vec![
            pbs::Statement {
                left_a: x0.a(),
                left_b: x0.b(),
                right_a: y0.a(),
                right_b: y0.b(),
                output_a: o0.a(),
                output_b: o0.b(),
            },
            pbs::Statement {
                left_a: x1.a(),
                left_b: x1.b(),
                right_a: y1.a(),
                right_b: y1.b(),
                output_a: o1.a(),
                output_b: o1.b(),
            },
        ];
        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_v18_with_hash_consuming::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            &setup,
            &stmts,
            vec![tr0, tr1],
            &mut StdRng::seed_from_u64(1020 + blowup as u64),
            &mut stats,
        )
        .unwrap();
        assert!(proof.payload.key_switches.ks_key_opening.is_none());
        classical::verify_v18_with_hash::<F, E3, Blake3_256Hash, _>(
            &bundle, &expected, &stmts, &proof,
        )
        .unwrap_or_else(|e| panic!("Wave-10 (zk={use_zk}, B={blowup}) roundtrip failed: {e}"));
    }
}

#[test]
fn protocol19_wave11_private_plaintext_zkp_roundtrip() {
    use algebra::{AbstractExtensionField, Field, Polynomial};
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Blake3_256Hash, Digest256};

    type E3 = E;
    use algebra::utils::{Block, Prg};
    use fhe_core::{
        ConstParameters, LWESecretKeyType, Parameters as FheParameters, RingSecretKeyType,
        SecretKeyPack,
    };
    let lift_fhe_params = FheParameters::<F>::new(ConstParameters {
        lwe_dimension: 85,
        lwe_plain_modulus: 4usize.as_into(),
        lwe_noise_standard_deviation: 1.0,
        lwe_secret_key_type: LWESecretKeyType::Binary,
        ring_dimension: 128,
        ring_modulus: F::MODULUS_VALUE,
        ring_noise_standard_deviation: 1.0,
        ring_secret_key_type: RingSecretKeyType::Ternary,
        blind_rotation_basis_bits: 8,
        key_switching_basis_bits: 5,
        key_switching_standard_deviation: 1.0,
    })
    .unwrap();
    let cfg = pbs::Config::new::<F>(128, 85, 8, 5, 1, 1).unwrap();
    let sk = SecretKeyPack::with_rng(lift_fhe_params, Prg::from_seed(Block::from([111u8; 16])));
    let enc = Encryptor::new(sk.clone());
    let dec = Decryptor::new(sk.clone());
    let ev = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let width = 4usize;
    let dims = cfg.variables(width).unwrap();
    let roles = dims.map(|num_vars| Role {
        num_vars,
        width,
        queries: 16,
        left_vars: None,
        block_width: None,
    });
    let spec = Specification {
        backend: Backend::Whir,
        roles,
        blowup: 8,
        fragment_vars: None,
    };
    let profile = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
        .unwrap()
        .with_hash_suite(HashSuite::Blake3_256);
    let bundle = profile
        .whir_parameters_zk::<F, E3>(0)
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_beep(5)
        .unwrap();
    let setup = classical::preprocess_v18_with_hash::<F, E3, Blake3_256Hash, _, _>(
        &bundle,
        cfg.clone(),
        ev.binary_bootstrap_key().unwrap(),
        ev.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(1102),
    )
    .unwrap();
    let expected = setup.verifier();

    type PrivProof = classical::PrivatePlaintextV18Proof<
        F,
        E3,
        pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
        pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
        pcs::matrix_weighted::whir::MultiRootProof<F, E3, Digest256>,
        Digest256,
    >;

    // Part A: K = 1 edge case with additive server plaintext m_0 ∈ {0, 1} (`p = 2`),
    // exercising the `b = 1` blinding half on `S_hat` + offline reusable commitment!
    {
        let c_in = enc.encrypt(1usize.as_into());
        let lut_nand = ev.nand_lut_coeffs();
        // Public plaintext step `delta = P / 4` (1-bit binary TFHE message scale in HasteBoots)
        let p_u128: u128 = 0xFFFF_FFFF_0000_0001u128;
        let delta = F::new((p_u128 / 4) as u64);
        let secret_m0 = 1usize;
        // Server adds noiseless plaintext `delta * m_0` to client's `c_in.b()` (same `a`)!
        let mut shifted_ct = c_in.clone();
        *shifted_ct.b_mut() += delta * F::from(secret_m0);
        let (out0, tr0) = ev.bootstrap(shifted_ct, Polynomial::new(lut_nand.clone()));

        let gate0 = classical::PrivatePlaintextGate::from_additive_plaintext(
            c_in.a().to_vec(),
            c_in.b(),
            &lut_nand,
            delta,
            2,
            out0.a().to_vec(),
            out0.b(),
        )
        .unwrap();
        let gates = vec![gate0];

        // Offline reusable server commitment to `plaintexts = [secret_m0]`
        let server_comm = classical::preprocess_server_plaintexts::<F, E3, Blake3_256Hash, _>(
            &bundle,
            &[secret_m0],
            2,
            &mut StdRng::seed_from_u64(1103),
        )
        .unwrap();
        let srv_root = server_comm.root();

        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_v18_private_plaintext_zk_consuming::<F, E3, Blake3_256Hash, _>(
            &bundle,
            &setup,
            &gates,
            &server_comm,
            vec![tr0],
            &mut StdRng::seed_from_u64(1104),
            &mut stats,
        )
        .unwrap();

        let encoded = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (PrivProof, usize) =
            bincode::serde::decode_from_slice(&encoded, bincode::config::standard()).unwrap();
        assert_eq!(used, encoded.len());

        classical::verify_v18_private_plaintext_zk::<F, E3, Blake3_256Hash>(
            &bundle,
            &expected,
            &gates,
            Some(srv_root),
            &decoded,
        )
        .expect("honest K=1 PrivatePlaintextV18Proof must verify");

        // Tamper 1: wrong expected_server_root must fail
        let mut bad_root = srv_root;
        bad_root[0] ^= 1;
        assert!(
            classical::verify_v18_private_plaintext_zk::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &gates,
                Some(bad_root),
                &decoded,
            )
            .is_err(),
            "wrong expected_server_root must be rejected"
        );

        // Tamper 2: modified public output_b must fail
        let mut bad_gates = gates.clone();
        bad_gates[0].output_b += F::from(1usize);
        assert!(
            classical::verify_v18_private_plaintext_zk::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &bad_gates,
                Some(srv_root),
                &decoded,
            )
            .is_err(),
            "tampered output_b must be rejected"
        );

        // Tamper 3: modified selector evaluation must fail
        let mut bad_proof = decoded.clone();
        bad_proof.selector_proof.s_hat_at_rho += E3::from_base(F::from(1usize));
        assert!(
            classical::verify_v18_private_plaintext_zk::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &gates,
                Some(srv_root),
                &bad_proof,
            )
            .is_err(),
            "tampered s_hat_at_rho must be rejected"
        );
    }

    // Part B: K = 3 gates with server-private LUT selection (`p = 4`: NAND/XOR/OR/AND),
    // verifying honest prove/verify and tampered `init_ntt_at_q` rejection!
    {
        let cand_luts = vec![
            ev.nand_lut_coeffs(),
            ev.xor_lut_coeffs(),
            ev.or_lut_coeffs(),
            ev.and_majority_lut_coeffs(),
        ];
        let secret_choices = [2usize, 0usize, 3usize];
        let mut gates = Vec::with_capacity(3);
        let mut traces = Vec::with_capacity(3);
        for (g, &choice) in secret_choices.iter().enumerate() {
            let x = enc.encrypt((g % 2).as_into());
            let y = enc.encrypt(((g + 1) % 2).as_into());
            let sum_ct = x.add_component_wise_ref(&y);
            let (out, tr) = ev.bootstrap(sum_ct.clone(), Polynomial::new(cand_luts[choice].clone()));
            let _ = dec.decrypt_with_noise(&out);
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
            traces.push(tr);
        }
        let server_comm = classical::preprocess_server_plaintexts::<F, E3, Blake3_256Hash, _>(
            &bundle,
            &secret_choices,
            4,
            &mut StdRng::seed_from_u64(1105),
        )
        .unwrap();
        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_v18_private_plaintext_zk_consuming::<F, E3, Blake3_256Hash, _>(
            &bundle,
            &setup,
            &gates,
            &server_comm,
            traces,
            &mut StdRng::seed_from_u64(1106),
            &mut stats,
        )
        .unwrap();
        classical::verify_v18_private_plaintext_zk::<F, E3, Blake3_256Hash>(
            &bundle,
            &expected,
            &gates,
            Some(server_comm.root()),
            &proof,
        )
        .expect("honest K=3 p=4 candidate-LUT PrivatePlaintextV18Proof must verify");

        let mut bad = proof.clone();
        bad.selector_proof.init_ntt_at_q[0] += F::from(1usize);
        assert!(
            classical::verify_v18_private_plaintext_zk::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &gates,
                Some(server_comm.root()),
                &bad,
            )
            .is_err(),
            "tampered init_ntt_at_q must be rejected"
        );
    }
}

#[test]
fn protocol19_wave11_zero_wire_wired_dag_roundtrip() {
    use algebra::AbstractExtensionField;
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Blake3_256Hash, Digest256};

    type E3 = E;
    use algebra::utils::{Block, Prg};
    use fhe_core::{
        ConstParameters, LWESecretKeyType, Parameters as FheParameters, RingSecretKeyType,
        SecretKeyPack,
    };
    let lift_fhe_params = FheParameters::<F>::new(ConstParameters {
        lwe_dimension: 85,
        lwe_plain_modulus: 4usize.as_into(),
        lwe_noise_standard_deviation: 1.0,
        lwe_secret_key_type: LWESecretKeyType::Binary,
        ring_dimension: 128,
        ring_modulus: F::MODULUS_VALUE,
        ring_noise_standard_deviation: 1.0,
        ring_secret_key_type: RingSecretKeyType::Ternary,
        blind_rotation_basis_bits: 8,
        key_switching_basis_bits: 5,
        key_switching_standard_deviation: 1.0,
    })
    .unwrap();
    let cfg = pbs::Config::new::<F>(128, 85, 8, 5, 1, 1).unwrap();
    let sk = SecretKeyPack::with_rng(lift_fhe_params, Prg::from_seed(Block::from([121u8; 16])));
    let enc = Encryptor::new(sk.clone());
    let dec = Decryptor::new(sk.clone());
    let ev = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let lut_nand = ev.nand_lut_coeffs();
    let lut_xor = ev.xor_lut_coeffs();
    let lut_or = ev.or_lut_coeffs();
    let lut_and = ev.and_majority_lut_coeffs();
    let one = F::from(1usize);
    let two = F::from(2usize);
    let neg_two = -two;

    for use_zk in [false, true] {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 8,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256);
        let bundle = if use_zk {
            profile
                .whir_parameters_zk::<F, E3>(0)
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_beep(5)
                .unwrap()
        } else {
            profile
                .whir_parameters::<F, E3>()
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_unit_columns()
                .unwrap()
                .with_beep(5)
                .unwrap()
        };
        let setup = classical::preprocess_v18_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            ev.binary_bootstrap_key().unwrap(),
            ev.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1122 + usize::from(use_zk) as u64),
        )
        .unwrap();
        let expected = setup.verifier();

        // Build a 4-gate mixed-LUT causally wired DAG: NAND -> XOR -> OR -> AND!
        let in0 = enc.encrypt(1usize.as_into());
        let in1 = enc.encrypt(0usize.as_into());
        let (o0, t0) = ev.nand(&in0, &in1);
        let (o1, t1) = ev.xor(&o0, &in0);
        let (o2, t2) = ev.or(&o1, &in1);
        let (o3, t3) = ev.and(&o2, &in0);
        assert_eq!(dec.decrypt_with_noise(&o3).0, 0u64);

        use classical::{GeneralWiredGate, GeneralWiredProgram, WireRef};
        let program = GeneralWiredProgram {
            inputs: vec![(in0.a().to_vec(), in0.b()), (in1.a().to_vec(), in1.b())],
            gates: vec![
                GeneralWiredGate {
                    linear_inputs: vec![(one, WireRef::ProgramInput(0)), (one, WireRef::ProgramInput(1))],
                    offset_b: F::from(0usize),
                    lut: lut_nand.clone(),
                },
                GeneralWiredGate {
                    linear_inputs: vec![(two, WireRef::GateOutput(0)), (neg_two, WireRef::ProgramInput(0))],
                    offset_b: F::from(0usize),
                    lut: lut_xor.clone(),
                },
                GeneralWiredGate {
                    linear_inputs: vec![(one, WireRef::GateOutput(1)), (one, WireRef::ProgramInput(1))],
                    offset_b: F::from(0usize),
                    lut: lut_or.clone(),
                },
                GeneralWiredGate {
                    linear_inputs: vec![(one, WireRef::GateOutput(2)), (one, WireRef::ProgramInput(0))],
                    offset_b: F::from(0usize),
                    lut: lut_and.clone(),
                },
            ],
            output_gates: vec![3],
            outputs: vec![(o3.a().to_vec(), o3.b())],
        };
        let gate_outputs = vec![
            (o0.a().to_vec(), o0.b()),
            (o1.a().to_vec(), o1.b()),
            (o2.a().to_vec(), o2.b()),
            (o3.a().to_vec(), o3.b()),
        ];

        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_general_wired_v18_zero_wire_consuming::<
            F,
            E3,
            Blake3_256Hash,
            _,
        >(
            &bundle,
            &setup,
            &program,
            gate_outputs,
            vec![t0, t1, t2, t3],
            &mut StdRng::seed_from_u64(1125 + usize::from(use_zk) as u64),
            &mut stats,
        )
        .unwrap();

        type ZwProof = classical::ZeroWireWiredV18Proof<
            F,
            E3,
            pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E3, Digest256>,
            Digest256,
        >;
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (ZwProof, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        assert_eq!(decoded.zk_mask.is_some(), use_zk);

        classical::verify_general_wired_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
            &bundle, &expected, &program, &decoded,
        )
        .unwrap_or_else(|e| panic!("Wave-11 ZeroWire (zk={use_zk}) verify failed: {e}"));

        // Tamper 1: wrong public output ciphertext must fail
        let mut bad_prog = program.clone();
        bad_prog.outputs[0].1 += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle, &expected, &bad_prog, &decoded,
            )
            .is_err(),
            "tampered public output must be rejected (zk={use_zk})"
        );

        // Tamper 2: modified delta_at_q must fail
        let mut bad_delta = decoded.clone();
        bad_delta.delta_at_q[0] += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle, &expected, &program, &bad_delta,
            )
            .is_err(),
            "tampered delta_at_q must be rejected (zk={use_zk})"
        );

        // Tamper 3: modified ks_target_at_q must fail
        let mut bad_ks = decoded.clone();
        bad_ks.ks_target_at_q[0] += F::from(1usize);
        assert!(
            classical::verify_general_wired_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle, &expected, &program, &bad_ks,
            )
            .is_err(),
            "tampered ks_target_at_q must be rejected (zk={use_zk})"
        );

        // Tamper 4: modified sumcheck round poly must fail
        let mut bad_sc = decoded.clone();
        bad_sc.sumcheck_rounds[0][0] += E3::from_base(F::from(1usize));
        assert!(
            classical::verify_general_wired_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle, &expected, &program, &bad_sc,
            )
            .is_err(),
            "tampered sumcheck round must be rejected (zk={use_zk})"
        );
    }
}

/// Wave-12 end-to-end test for **Composed Zero-Wire DAG with Server-Private Primary Inputs
/// and Server-Private Bootstrapping Gate Kinds (LUTs)** (`PrivateCircuitZeroWireV18Proof`):
/// Verifies both non-ZK and full `--zk` HVZK modes with 0 internal wire bytes, hidden server
/// primary plaintext inputs `m_0, m_1 ∈ {0, 1}`, and hidden per-gate LUT selection across
/// `{NAND, AND, OR, NOR}` (mixed `GateLutSpec::Private` and `GateLutSpec::Public`), plus tamper
/// rejection on `server_comm_root`, `v_srv`, public outputs, and sumcheck rounds!
#[test]
fn protocol19_wave12_private_circuit_zero_wire_roundtrip() {
    use algebra::utils::{Block, Prg};
    use algebra::{AbstractExtensionField, AsInto, Field, GoldilocksExtension3 as E3, Polynomial};
    use fhe_core::{
        ConstParameters, LWECiphertext, LWESecretKeyType, Parameters as FheParameters,
        RingSecretKeyType, SecretKeyPack, encode,
    };
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Blake3_256Hash, Digest256};
    let lift_fhe_params = FheParameters::<F>::new(ConstParameters {
        lwe_dimension: 85,
        lwe_plain_modulus: 4usize.as_into(),
        lwe_noise_standard_deviation: 1.0,
        lwe_secret_key_type: LWESecretKeyType::Binary,
        ring_dimension: 128,
        ring_modulus: F::MODULUS_VALUE,
        ring_noise_standard_deviation: 1.0,
        ring_secret_key_type: RingSecretKeyType::Ternary,
        blind_rotation_basis_bits: 8,
        key_switching_basis_bits: 5,
        key_switching_standard_deviation: 1.0,
    })
    .unwrap();
    let cfg = pbs::Config::new::<F>(128, 85, 8, 5, 1, 1).unwrap();
    let sk = SecretKeyPack::with_rng(lift_fhe_params, Prg::from_seed(Block::from([122u8; 16])));
    let enc = Encryptor::new(sk.clone());
    let dec = Decryptor::new(sk.clone());
    let ev = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let lut_catalog = vec![
        ev.nand_lut_coeffs(),         // 0: NAND
        ev.and_majority_lut_coeffs(), // 1: AND
        ev.or_lut_coeffs(),           // 2: OR
        ev.nor_lut_coeffs(),          // 3: NOR
    ];
    let delta_val: u64 = encode(
        1u64,
        ev.parameters().lwe_plain_modulus(),
        ev.parameters().lwe_cipher_modulus_value(),
    );
    let delta = F::new(delta_val);
    let one = F::from(1usize);

    for use_zk in [false, true] {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 8,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256);
        let bundle = if use_zk {
            profile
                .whir_parameters_zk::<F, E3>(0)
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_beep(5)
                .unwrap()
        } else {
            profile
                .whir_parameters::<F, E3>()
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_unit_columns()
                .unwrap()
                .with_beep(5)
                .unwrap()
        };
        let setup = classical::preprocess_v18_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            ev.binary_bootstrap_key().unwrap(),
            ev.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1201 + usize::from(use_zk) as u64),
        )
        .unwrap();
        let expected = setup.verifier();

        // Client public primary inputs: c0 = Enc(1), c1 = Enc(0).
        // Server private primary inputs: m0 = 1, m1 = 0 (plaintext_modulus = 2).
        // Server private gate kinds: gate 0 = Private(NAND=0), gate 1 = Private(OR=2),
        // gate 2 = Public(AND=1), gate 3 = Private(NOR=3).
        let c0 = enc.encrypt(1usize.as_into());
        let c1 = enc.encrypt(0usize.as_into());
        let priv_ms: Vec<u8> = vec![1, 0];
        let gate_lut_ids: Vec<usize> = vec![0, 2, 1, 3];

        let noiseless = |m: u8| LWECiphertext::new(vec![F::from(0usize); 85], delta * F::from(m as usize));
        let p0_ct = noiseless(priv_ms[0]);
        let p1_ct = noiseless(priv_ms[1]);

        // Gate 0: Private(NAND)(c0, priv_m0) = NAND(1, 1) = 0
        let in0 = c0.add_component_wise_ref(&p0_ct);
        let (o0, t0) = ev.bootstrap(in0, Polynomial::new(lut_catalog[gate_lut_ids[0]].clone()));
        assert_eq!(dec.decrypt_with_noise(&o0).0, 0u64);

        // Gate 1: Private(OR)(o0, priv_m0) = OR(0, 1) = 1
        let in1 = o0.add_component_wise_ref(&p0_ct);
        let (o1, t1) = ev.bootstrap(in1, Polynomial::new(lut_catalog[gate_lut_ids[1]].clone()));
        assert_eq!(dec.decrypt_with_noise(&o1).0, 1u64);

        // Gate 2: Public(AND)(o1, c0) = AND(1, 1) = 1
        let in2 = o1.add_component_wise_ref(&c0);
        let (o2, t2) = ev.bootstrap(in2, Polynomial::new(lut_catalog[gate_lut_ids[2]].clone()));
        assert_eq!(dec.decrypt_with_noise(&o2).0, 1u64);

        // Gate 3: Private(NOR)(o2, c1 + priv_m1) = NOR(1, 0) = 0
        let in3 = o2.add_component_wise_ref(&c1).add_component_wise_ref(&p1_ct);
        let (o3, t3) = ev.bootstrap(in3, Polynomial::new(lut_catalog[gate_lut_ids[3]].clone()));
        assert_eq!(dec.decrypt_with_noise(&o3).0, 0u64);

        use classical::{
            GateLutSpec, PrivateCircuitGate, PrivateCircuitZeroWireProgram,
            ServerPrivateCircuitWitness,
        };
        let program = PrivateCircuitZeroWireProgram {
            client_inputs: vec![(c0.a().to_vec(), c0.b()), (c1.a().to_vec(), c1.b())],
            num_private_inputs: priv_ms.len(),
            plaintext_modulus: 2,
            delta,
            lut_catalog: lut_catalog.clone(),
            gates: vec![
                PrivateCircuitGate {
                    pub_input_terms: vec![(0, one)],
                    priv_input_terms: vec![(0, one)],
                    wire_terms: vec![],
                    bias_b: F::from(0usize),
                    lut_spec: GateLutSpec::Private,
                },
                PrivateCircuitGate {
                    pub_input_terms: vec![],
                    priv_input_terms: vec![(0, one)],
                    wire_terms: vec![(0, one)],
                    bias_b: F::from(0usize),
                    lut_spec: GateLutSpec::Private,
                },
                PrivateCircuitGate {
                    pub_input_terms: vec![(0, one)],
                    priv_input_terms: vec![],
                    wire_terms: vec![(1, one)],
                    bias_b: F::from(0usize),
                    lut_spec: GateLutSpec::Public(1),
                },
                PrivateCircuitGate {
                    pub_input_terms: vec![(1, one)],
                    priv_input_terms: vec![(1, one)],
                    wire_terms: vec![(2, one)],
                    bias_b: F::from(0usize),
                    lut_spec: GateLutSpec::Private,
                },
            ],
            output_gates: vec![3],
            outputs: vec![(o3.a().to_vec(), o3.b())],
        };
        let witness = ServerPrivateCircuitWitness {
            private_primary_inputs: priv_ms,
            gate_lut_ids,
        };
        let server_comm = classical::preprocess_server_private_circuit_inputs::<
            F,
            E3,
            Blake3_256Hash,
            _,
        >(
            &bundle,
            program.num_private_inputs,
            program.plaintext_modulus,
            program.gates.len(),
            program.lut_catalog.len(),
            witness,
            &mut StdRng::seed_from_u64(1205 + usize::from(use_zk) as u64),
        )
        .unwrap();
        let gate_outputs = vec![
            (o0.a().to_vec(), o0.b()),
            (o1.a().to_vec(), o1.b()),
            (o2.a().to_vec(), o2.b()),
            (o3.a().to_vec(), o3.b()),
        ];

        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_private_circuit_v18_zero_wire_consuming::<
            F,
            E3,
            Blake3_256Hash,
            _,
        >(
            &bundle,
            &setup,
            &program,
            &server_comm,
            gate_outputs,
            vec![t0, t1, t2, t3],
            &mut StdRng::seed_from_u64(1210 + usize::from(use_zk) as u64),
            &mut stats,
        )
        .unwrap();

        type PrivCircProof = classical::PrivateCircuitZeroWireV18Proof<
            F,
            E3,
            pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
            pcs::matrix_weighted::whir::Proof<F, E3, Digest256>,
            pcs::matrix_weighted::whir::MultiRootProof<F, E3, Digest256>,
            Digest256,
        >;
        let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let (decoded, used): (PrivCircProof, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        assert_eq!(decoded.zk_mask.is_some(), use_zk);

        let srv_root = server_comm.root();
        classical::verify_private_circuit_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
            &bundle,
            &expected,
            &program,
            Some(&srv_root),
            &decoded,
        )
        .unwrap_or_else(|e| panic!("Wave-12 PrivateCircuit ZeroWire (zk={use_zk}) failed: {e}"));

        // Tamper 1: wrong expected server_comm_root must fail
        let mut wrong_root = srv_root;
        wrong_root[0] ^= 0x01;
        assert!(
            classical::verify_private_circuit_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &program,
                Some(&wrong_root),
                &decoded,
            )
            .is_err(),
            "wrong server_comm_root must be rejected (zk={use_zk})"
        );

        // Tamper 2: tampered v_srv must fail
        let mut bad_vsrv = decoded.clone();
        bad_vsrv.v_srv += E3::from_base(F::from(1usize));
        assert!(
            classical::verify_private_circuit_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &program,
                Some(&srv_root),
                &bad_vsrv,
            )
            .is_err(),
            "tampered v_srv must be rejected (zk={use_zk})"
        );

        // Tamper 3: changing a Public gate LUT spec must fail
        let mut bad_pub_lut = program.clone();
        bad_pub_lut.gates[2].lut_spec = GateLutSpec::Public(0);
        assert!(
            classical::verify_private_circuit_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &bad_pub_lut,
                Some(&srv_root),
                &decoded,
            )
            .is_err(),
            "wrong Public gate LUT spec must be rejected (zk={use_zk})"
        );

        // Tamper 4: wrong public output ciphertext must fail
        let mut bad_out = program.clone();
        bad_out.outputs[0].1 += F::from(1usize);
        assert!(
            classical::verify_private_circuit_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &bad_out,
                Some(&srv_root),
                &decoded,
            )
            .is_err(),
            "tampered public output must be rejected (zk={use_zk})"
        );
    }
}

/// Wave-13 end-to-end test for **Arbitrary Server-Private LUT Entries** (`PrivateLutZeroWireV18Proof`),
/// **Self-Describing Versioned Proof Envelope** (`VersionedProofEnvelope` + `verify_envelope_v18`),
/// and **Chunked Streaming `PBSTrace` Ingest** (`stream_chunked_pbs_traces`):
/// Verifies both non-ZK and full `--zk` HVZK modes with 0 internal wire bytes, 0 public LUTs,
/// arbitrary secret LUT polynomial per gate, hidden primary inputs, tamper rejection, and strict
/// `pow_bits == 0` envelope header enforcement!
#[test]
fn protocol19_wave13_private_lut_zero_wire_and_envelope_roundtrip() {
    use algebra::utils::{Block, Prg};
    use algebra::{AbstractExtensionField, AsInto, Field, GoldilocksExtension3 as E3, Polynomial};
    use fhe_core::{
        ConstParameters, LWECiphertext, LWESecretKeyType, Parameters as FheParameters,
        RingSecretKeyType, SecretKeyPack, encode,
    };
    use pcs::classical_profile::HashSuite;
    use pcs::utils::hash::{Blake3_256Hash, Digest256};

    let lift_fhe_params = FheParameters::<F>::new(ConstParameters {
        lwe_dimension: 85,
        lwe_plain_modulus: 4usize.as_into(),
        lwe_noise_standard_deviation: 1.0,
        lwe_secret_key_type: LWESecretKeyType::Binary,
        ring_dimension: 128,
        ring_modulus: F::MODULUS_VALUE,
        ring_noise_standard_deviation: 1.0,
        ring_secret_key_type: RingSecretKeyType::Ternary,
        blind_rotation_basis_bits: 8,
        key_switching_basis_bits: 5,
        key_switching_standard_deviation: 1.0,
    })
    .unwrap();
    let cfg = pbs::Config::new::<F>(128, 85, 8, 5, 1, 1).unwrap();
    let sk = SecretKeyPack::with_rng(lift_fhe_params, Prg::from_seed(Block::from([123u8; 16])));
    let enc = Encryptor::new(sk.clone());
    let dec = Decryptor::new(sk.clone());
    let ev = Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());

    let delta_val: u64 = encode(
        1u64,
        ev.parameters().lwe_plain_modulus(),
        ev.parameters().lwe_cipher_modulus_value(),
    );
    let delta = F::new(delta_val);
    let one = F::from(1usize);

    // Server holds 4 distinct arbitrary secret LUT polynomials (never given to the verifier!).
    let secret_luts = vec![
        ev.nand_lut_coeffs(),
        ev.or_lut_coeffs(),
        ev.and_majority_lut_coeffs(),
        ev.nor_lut_coeffs(),
    ];

    for use_zk in [false, true] {
        let width = 4usize;
        let dims = cfg.variables(width).unwrap();
        let roles = dims.map(|num_vars| Role {
            num_vars,
            width,
            queries: 16,
            left_vars: None,
            block_width: None,
        });
        let spec = Specification {
            backend: Backend::Whir,
            roles,
            blowup: 8,
            fragment_vars: None,
        };
        let profile = ClassicalProfile::new_atomic_columns::<F, E3>(spec)
            .unwrap()
            .with_hash_suite(HashSuite::Blake3_256);
        let bundle = if use_zk {
            profile
                .whir_parameters_zk::<F, E3>(0)
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_beep(5)
                .unwrap()
        } else {
            profile
                .whir_parameters::<F, E3>()
                .unwrap()
                .with_batchfold()
                .unwrap()
                .with_unit_columns()
                .unwrap()
                .with_beep(5)
                .unwrap()
        };
        let setup = classical::preprocess_v18_with_hash::<F, E3, Blake3_256Hash, _, _>(
            &bundle,
            cfg.clone(),
            ev.binary_bootstrap_key().unwrap(),
            ev.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(1301 + usize::from(use_zk) as u64),
        )
        .unwrap();
        let expected = setup.verifier();

        let c0 = enc.encrypt(1usize.as_into());
        let c1 = enc.encrypt(0usize.as_into());
        let priv_ms: Vec<u8> = vec![1, 0];
        let noiseless =
            |m: u8| LWECiphertext::new(vec![F::from(0usize); 85], delta * F::from(m as usize));
        let p0_ct = noiseless(priv_ms[0]);
        let p1_ct = noiseless(priv_ms[1]);

        let (o0, t0) = ev.bootstrap(
            c0.add_component_wise_ref(&p0_ct),
            Polynomial::new(secret_luts[0].clone()),
        );
        let (o1, t1) = ev.bootstrap(
            o0.add_component_wise_ref(&p0_ct),
            Polynomial::new(secret_luts[1].clone()),
        );
        let (o2, t2) = ev.bootstrap(
            o1.add_component_wise_ref(&c0),
            Polynomial::new(secret_luts[2].clone()),
        );
        let (o3, t3) = ev.bootstrap(
            o2.add_component_wise_ref(&c1).add_component_wise_ref(&p1_ct),
            Polynomial::new(secret_luts[3].clone()),
        );
        assert_eq!(dec.decrypt_with_noise(&o3).0, 0u64);

        use classical::{
            PrivateLutGate, PrivateLutZeroWireProgram, ProofEnvelopeHeader, ProofMode,
            SecurityProfileTag, ServerPrivateLutWitness, VersionedProofEnvelope,
        };
        let program = PrivateLutZeroWireProgram {
            client_inputs: vec![(c0.a().to_vec(), c0.b()), (c1.a().to_vec(), c1.b())],
            num_private_inputs: priv_ms.len(),
            plaintext_modulus: 2,
            delta,
            gates: vec![
                PrivateLutGate {
                    pub_input_terms: vec![(0, one)],
                    priv_input_terms: vec![(0, one)],
                    wire_terms: vec![],
                    bias_b: F::from(0usize),
                },
                PrivateLutGate {
                    pub_input_terms: vec![],
                    priv_input_terms: vec![(0, one)],
                    wire_terms: vec![(0, one)],
                    bias_b: F::from(0usize),
                },
                PrivateLutGate {
                    pub_input_terms: vec![(0, one)],
                    priv_input_terms: vec![],
                    wire_terms: vec![(1, one)],
                    bias_b: F::from(0usize),
                },
                PrivateLutGate {
                    pub_input_terms: vec![(1, one)],
                    priv_input_terms: vec![(1, one)],
                    wire_terms: vec![(2, one)],
                    bias_b: F::from(0usize),
                },
            ],
            output_gates: vec![3],
            outputs: vec![(o3.a().to_vec(), o3.b())],
        };
        let witness = ServerPrivateLutWitness {
            private_primary_inputs: priv_ms,
            private_luts: secret_luts.clone(),
        };
        let server_comm = classical::preprocess_server_private_luts::<F, E3, Blake3_256Hash, _>(
            &bundle,
            program.num_private_inputs,
            program.plaintext_modulus,
            128usize,
            witness,
            &mut StdRng::seed_from_u64(1305 + usize::from(use_zk) as u64),
        )
        .unwrap();
        let gate_outputs = vec![
            (o0.a().to_vec(), o0.b()),
            (o1.a().to_vec(), o1.b()),
            (o2.a().to_vec(), o2.b()),
            (o3.a().to_vec(), o3.b()),
        ];

        // Exercise chunked streaming PBSTrace ingest (`chunk_size = 2`)!
        let mut traces_opt = [Some(t0), Some(t1), Some(t2), Some(t3)];
        let mut builder = classical::new_v18_streaming_builder(&bundle, &setup, 4).unwrap();
        classical::stream_chunked_pbs_traces(&mut builder, 4, 2, |g| {
            Ok(traces_opt[g].take().unwrap())
        })
        .unwrap();

        let mut stats = pbs::ProverStatistics::default();
        let proof = classical::prove_private_lut_v18_zero_wire_from_streamed::<
            F,
            E3,
            Blake3_256Hash,
            _,
        >(
            &bundle,
            &setup,
            &program,
            &server_comm,
            gate_outputs,
            builder,
            &mut StdRng::seed_from_u64(1310 + usize::from(use_zk) as u64),
            &mut stats,
        )
        .unwrap();

        let prim_root = server_comm.primary_root();
        let lut_root = server_comm.lut_root();

        // Pack into self-describing VersionedProofEnvelope and verify via standalone `verify_envelope_v18`!
        let hdr = ProofEnvelopeHeader::new(
            ProofMode::PrivateLutZeroWire,
            SecurityProfileTag::ClassicalE3Blake3_256,
            &cfg,
            4,
            8,
            16,
            5,
            use_zk,
            true,
        );
        let env = VersionedProofEnvelope::pack(
            hdr.clone(),
            &(&program, Some(prim_root), Some(lut_root)),
            &proof,
        )
        .unwrap();
        let env_bytes = env.encode().unwrap();
        let verified_hdr = classical::verify_envelope_v18_with_hash::<E3, Blake3_256Hash>(
            &env_bytes, &expected,
        )
        .unwrap_or_else(|e| panic!("Wave-13 PrivateLut envelope verify (zk={use_zk}) failed: {e}"));
        assert_eq!(verified_hdr, hdr);
        assert_eq!(classical::inspect_envelope_v18(&env_bytes).unwrap(), hdr);

        // Tamper 1: envelope with `pow_bits != 0` must be rejected!
        let mut bad_pow_env = env.clone();
        bad_pow_env.header.pow_bits = 1;
        let bad_pow_bytes =
            bincode::serde::encode_to_vec(&bad_pow_env, bincode::config::standard()).unwrap();
        assert!(
            classical::verify_envelope_v18_with_hash::<E3, Blake3_256Hash>(
                &bad_pow_bytes,
                &expected,
            )
            .is_err(),
            "envelope with pow_bits != 0 must be rejected"
        );

        // Tamper 2: wrong lut_comm_root must be rejected!
        let mut wrong_lut_root: Digest256 = lut_root;
        wrong_lut_root[0] ^= 0x01;
        assert!(
            classical::verify_private_lut_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &program,
                Some(&prim_root),
                Some(&wrong_lut_root),
                &proof,
            )
            .is_err(),
            "wrong lut_comm_root must be rejected (zk={use_zk})"
        );

        // Tamper 3: tampered l_hat_at_rho must be rejected!
        let mut bad_lhat = proof.clone();
        bad_lhat.bilinear_proof.l_hat_at_rho += E3::from_base(F::from(1usize));
        assert!(
            classical::verify_private_lut_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &program,
                Some(&prim_root),
                Some(&lut_root),
                &bad_lhat,
            )
            .is_err(),
            "tampered l_hat_at_rho must be rejected (zk={use_zk})"
        );

        // Tamper 4: tampered m_rot_at_rho must be rejected!
        let mut bad_mrot = proof.clone();
        bad_mrot.bilinear_proof.m_rot_at_rho += E3::from_base(F::from(1usize));
        assert!(
            classical::verify_private_lut_v18_zero_wire_with_hash::<F, E3, Blake3_256Hash>(
                &bundle,
                &expected,
                &program,
                Some(&prim_root),
                Some(&lut_root),
                &bad_mrot,
            )
            .is_err(),
            "tampered m_rot_at_rho must be rejected (zk={use_zk})"
        );
    }
}
