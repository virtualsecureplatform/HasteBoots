use algebra::{
    AsInto, Field, Goldilocks, GoldilocksExtension3, GoldilocksExtension4, GoldilocksExtension6,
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
