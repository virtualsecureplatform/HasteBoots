use algebra::{AbstractExtensionField, Field};
use helper::{FiatShamirTranscript, Transcript};
use num_traits::{Inv, One, Zero};
use pcs::whir;
use snarks::zk_aux::AuxZkProver;

#[test]
fn singleton_leaf_context_depends_on_schedule_and_not_on_role() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    use pcs::utils::hash::{Hash, Shake256Hash};
    use snarks::zk_aux::aux_whir_params;

    let encode = |params: &whir::Parameters<F, E>| {
        let bytes = bincode::serde::encode_to_vec(
            &(
                b"HasteBoots WHIR parameters v1".as_slice(),
                F::MODULUS_VALUE.to_string(),
                E::D,
                params,
            ),
            bincode::config::standard(),
        )
        .unwrap();
        assert_eq!(bytes[0], 29);
        assert_eq!(&bytes[1..30], b"HasteBoots WHIR parameters v1");
        assert_eq!(bytes[30], 20);
        assert_eq!(&bytes[31..51], b"18446744069414584321");
        assert_eq!(bytes[51], 4);
        assert_eq!(bytes[52] as usize, params.num_vars);
        let mut hash = <Shake256Hash as Hash>::new();
        hash.update_hash_value(&bytes);
        assert_eq!(hash.output_reset(), params.context::<Shake256Hash>());
        bytes
    };
    let aux = aux_whir_params::<F, E>(15, 4, 106, 0).unwrap();
    let witness = whir::Parameters::<F, E>::new_zk(14, 4, 106, 0).unwrap();
    let smaller = whir::Parameters::<F, E>::new_zk(13, 4, 106, 0).unwrap();
    // With equal schedules both singleton trees hash WHB1 under the same context.
    assert_eq!(encode(&aux), encode(&witness));
    assert_ne!(encode(&aux), encode(&smaller));
    assert_eq!(aux.folding_factors[0], witness.folding_factors[0]);

    // Eleven variables is the last plain matrix layout. Five lanes
    // round to eight, bringing the base exponent to fourteen.
    for width in 1..=9 {
        let matrix = pcs::matrix_weighted::whir::Parameters::<F, E>::new(11, width, 4, 106)
            .unwrap()
            .with_zk_blinding(true)
            .unwrap();
        let inner = matrix.whir();
        assert_eq!(
            inner.num_vars,
            12 + width.next_power_of_two().ilog2() as usize
        );
        assert_eq!(encode(inner) == encode(&aux), (5..=8).contains(&width));
    }
}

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
    // Force a zero wire claim via cancellation, including lazy representatives.
    let (cancelled, cancelled_eta, cancelled_offset) = prove(-unpadded.mask_claim);
    let zero_claim = cancelled.zk_mask.as_ref().unwrap().mask_claim;
    assert_eq!(zero_claim, E::zero());
    assert!(zero_claim.is_canonical());
    // The verifier absorbs the returned claim. A lazy zero absorbed only
    // on the prover side would change the classical challenge here.
    let replay_eta = whir::verify_shared_multi_root_zk_blinded::<F, E, Sha512, _>(
        &params,
        &mut transcript(),
        std::slice::from_ref(&root),
        &masked,
        cancelled_offset,
        &cancelled,
        |_| Ok(vec![E::one(); 1 << params.final_vars]),
    )
    .unwrap();
    assert_eq!(replay_eta, cancelled_eta);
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

#[test]
fn adaptive_aux_prefix_keeps_prover_and_verifier_in_sync() {
    check_adaptive_prefix(&[1], &[0], false);
}

#[test]
fn adaptive_aux_prefix_with_four_grouped_witness_rows() {
    check_adaptive_prefix(&[4], &[0, 1, 2, 3], false);
}

#[test]
fn adaptive_aux_prefix_with_interleaved_groups() {
    check_adaptive_prefix(&[1, 2, 2, 4], &[8, 2, 3, 0, 5, 4, 7, 1, 6], false);
}

#[test]
fn adaptive_aux_prefix_shares_singleton_leaf_domain() {
    check_adaptive_prefix(&[1, 2], &[2, 0, 1], true);
}

fn distinct_blocks(bytes: &[u8], blocks: usize) -> Vec<usize> {
    assert!(blocks.is_power_of_two());
    assert_eq!(bytes.len() % 8, 0);
    bytes
        .chunks_exact(8)
        .map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap()) as usize % blocks)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

#[cfg(feature = "transcript-audit")]
#[derive(Debug, PartialEq)]
struct AuxDraw {
    tag: &'static [u8],
    input: Vec<u8>,
    bytes: Vec<u8>,
}

#[cfg(feature = "transcript-audit")]
impl AuxDraw {
    fn frame(out: &mut Vec<u8>, kind: u8, tag: &[u8], payload: &[u8]) {
        out.push(kind);
        out.extend_from_slice(&(tag.len() as u64).to_le_bytes());
        out.extend_from_slice(tag);
        out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        out.extend_from_slice(payload);
    }

    fn requests() -> Vec<(&'static [u8], Vec<u8>)> {
        use algebra::Goldilocks as F;
        let tags: &[&[u8]] = &[
            b"AuxZkBatch gamma_lin v1",
            b"AuxZkBatch gate zerocheck r",
            b"AuxZkBatch gate zerocheck rho",
            b"AuxZkBatch gate sc z",
            b"AuxZkBatch root fold gamma v1",
            b"AuxZkBatch stage beta v1",
            b"WHIR shared multi-root eta v1",
        ];
        tags.iter()
            .map(|&tag| {
                let mut request = Vec::new();
                let mut descriptor = (F::MODULUS_VALUE as u128).to_le_bytes().to_vec();
                descriptor.extend_from_slice(&4u64.to_le_bytes());
                Self::frame(&mut request, 4, tag, &descriptor);
                (tag, request)
            })
            .collect()
    }

    // Reconstruct the bytes between two SHAKE requests without invoking Transcript.
    // Keep the raw representatives of the four words in each serialized scalar.
    fn check_gate_chain(
        draws: &[Self],
        context: pcs::utils::hash::Digest512,
        roots: &[pcs::utils::hash::Digest512; 4],
        claims: &[algebra::GoldilocksExtension4],
        batch: &snarks::zk_aux::AuxBatchProof<
            algebra::Goldilocks,
            algebra::GoldilocksExtension4,
            pcs::utils::hash::Digest512,
        >,
    ) {
        use algebra::GoldilocksExtension4 as E;
        use sha3::{
            Shake256,
            digest::{ExtendableOutput, Update, XofReader},
        };
        let scalar = |out: &mut Vec<u8>, value: E| {
            out.push(4);
            for word in value.as_base_slice() {
                let bytes =
                    bincode::serde::encode_to_vec(word, bincode::config::standard()).unwrap();
                assert_eq!(bytes.len(), 8);
                out.extend(bytes);
            }
        };
        // Multiplication table of 1, X, X², X³ modulo X⁴ - 7.
        let mut basis = 4u64.to_le_bytes().to_vec();
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    let v: u128 = if (i + j) % 4 != k {
                        0
                    } else if i + j < 4 {
                        1
                    } else {
                        7
                    };
                    basis.extend_from_slice(&v.to_le_bytes());
                }
            }
        }
        let requests = Self::requests();
        let mut round = 0;
        for pair in draws.windows(2) {
            let (prev, next) = (&pair[0], &pair[1]);
            let mut expected = prev.input.clone();
            let mut consumed = Shake256::default();
            consumed.update(b"HasteBoots consumed field bytes v1");
            consumed.update(&prev.bytes);
            let mut receipt = [0u8; 80];
            receipt[..16].copy_from_slice(&(prev.bytes.len() as u128).to_le_bytes());
            consumed.finalize_xof().read(&mut receipt[16..]);
            Self::frame(&mut expected, 5, prev.tag, &receipt);
            let mut payload = Vec::new();
            match next.tag {
                b"AuxZkBatch gate zerocheck r" if prev.tag == b"AuxZkBatch gamma_lin v1" => {
                    scalar(&mut payload, batch.y_lin_gate);
                    Self::frame(&mut expected, 1, b"AuxZkBatch y_lin_gate v1", &payload);
                }
                b"AuxZkBatch gate zerocheck r" | b"AuxZkBatch gate zerocheck rho" => {}
                b"AuxZkBatch gate sc z" => {
                    let p = &batch.gate_sumcheck[round];
                    assert!(round < 12);
                    payload.push(round as u8);
                    for c in [p.c0, p.c1, p.c2, p.c3] {
                        scalar(&mut payload, c);
                    }
                    Self::frame(&mut expected, 1, b"AuxZkBatch gate sc poly v1", &payload);
                    round += 1;
                }
                b"AuxZkBatch root fold gamma v1" => {
                    for c in batch.gate_terminal {
                        scalar(&mut payload, c);
                    }
                    Self::frame(&mut expected, 1, b"AuxZkBatch gate terminal v1", &payload);
                }
                b"AuxZkBatch stage beta v1" => {
                    assert_eq!(batch.cross_evals.len(), 12);
                    payload.push(12);
                    for &c in &batch.cross_evals {
                        scalar(&mut payload, c);
                    }
                    Self::frame(&mut expected, 1, b"AuxZkBatch cross evals v1", &payload);
                }
                b"WHIR shared multi-root eta v1" => {
                    let proof = &batch.shared_proof;
                    let mask = proof.zk_mask.as_ref().unwrap();
                    payload.extend_from_slice(&context.0);
                    for digests in [roots.as_slice(), proof.tree_roots.as_slice()] {
                        assert_eq!(digests.len(), 4);
                        payload.push(4);
                        for digest in digests {
                            payload.extend_from_slice(&digest.0);
                        }
                    }
                    for group in [&proof.group_indices, &proof.group_sizes] {
                        assert_eq!(group.len(), 4);
                        payload.push(4);
                        for &v in group {
                            assert!(v <= 4);
                            payload.push(v as u8);
                        }
                    }
                    assert_eq!(claims.len(), 4);
                    payload.push(4);
                    for &claim in claims {
                        scalar(&mut payload, claim);
                    }
                    Self::frame(
                        &mut expected,
                        1,
                        b"WHIR shared multi-root instance v2",
                        &payload,
                    );
                    payload.clear();
                    payload.extend_from_slice(&mask.mask_tree_root.0);
                    scalar(&mut payload, mask.mask_claim);
                    Self::frame(&mut expected, 1, b"WHIR shared ZK mask v1", &payload);
                }
                _ => panic!("unexpected gate request"),
            }
            Self::frame(&mut expected, 1, b"typed request kind", b"scalar");
            Self::frame(
                &mut expected,
                1,
                b"field challenge kind",
                b"extension vector",
            );
            Self::frame(&mut expected, 1, b"extension basis", &basis);
            let (_, request) = requests.iter().find(|(tag, _)| *tag == next.tag).unwrap();
            expected.extend_from_slice(request);
            let common = expected
                .iter()
                .zip(&next.input)
                .take_while(|(x, y)| x == y)
                .count();
            assert_eq!(
                (common, expected.len()),
                (next.input.len(), next.input.len()),
                "request mismatch before {}",
                String::from_utf8_lossy(next.tag)
            );
        }
        assert_eq!(round, batch.gate_sumcheck.len());
    }

    fn record(
        log: &mut Vec<Self>,
        requests: &[(&'static [u8], Vec<u8>)],
        input: &[u8],
        offset: u128,
        bytes: &[u8],
    ) {
        for (tag, request) in requests {
            if input.ends_with(request) {
                if offset == 0 {
                    log.push(Self {
                        tag,
                        input: input.to_vec(),
                        bytes: vec![],
                    });
                }
                let draw = log.last_mut().unwrap();
                assert_eq!(draw.input, input);
                assert_eq!(draw.bytes.len() as u128, offset);
                assert_eq!(bytes.len(), 8);
                draw.bytes.extend_from_slice(bytes);
                return;
            }
        }
    }

    fn decode(&self) -> algebra::GoldilocksExtension4 {
        use sha3::{
            Shake256,
            digest::{ExtendableOutput, Update, XofReader},
        };
        let mut sponge = Shake256::default();
        sponge.update(&self.input);
        let mut expected = vec![0; self.bytes.len()];
        sponge.finalize_xof().read(&mut expected);
        assert_eq!(self.bytes, expected);
        Self::coefficients(&expected)
    }

    fn coefficients(bytes: &[u8]) -> algebra::GoldilocksExtension4 {
        use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
        assert_eq!(bytes.len() % 8, 0);
        let mut accepted = Vec::new();
        for word in bytes.chunks_exact(8) {
            assert!(
                accepted.len() < 4,
                "reader continued past the fourth coefficient"
            );
            let value = u64::from_le_bytes(word.try_into().unwrap());
            if value < F::MODULUS_VALUE {
                accepted.push(F::new(value));
            }
        }
        assert_eq!(accepted.len(), 4);
        E::from_base_slice(&accepted)
    }
}

#[cfg(feature = "transcript-audit")]
#[test]
fn auxiliary_draw_decoder_skips_noncanonical_candidates() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    let p = F::MODULUS_VALUE;
    let words = [p, 0, p - 1, u64::MAX, 1, p + 1, 2];
    let bytes = words
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect::<Vec<_>>();
    let expected = E::from_base_slice(&[F::zero(), -F::one(), F::one(), F::new(2)]);
    assert_eq!(AuxDraw::coefficients(&bytes), expected);
}

fn check_adaptive_prefix(groups: &[usize], order: &[usize], shared_context: bool) {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    use helper::classical_transcript::ClassicalTranscript;
    use pcs::utils::hash::{Hash, Shake256Hash};
    use rand::{RngCore, SeedableRng, rngs::StdRng};
    use sha3::{
        Shake256,
        digest::{ExtendableOutput, Update, XofReader},
    };
    use snarks::zk_aux::AuxZkVerifier;

    let width = order.len();
    let mut rng = StdRng::seed_from_u64(314);
    let mut replay = rng.clone();
    let mut prover = AuxZkProver::<F, E, Shake256Hash>::new(15, 4, 106, 0, &mut rng).unwrap();
    let root = prover.aux_mask_root();

    // Reconstruct the calibrated auxiliary commitment independently of the
    // allocator. Cover both sides of an eight-lane boundary and the final leaf.
    let mut source = replay.clone();
    let mut table: Vec<_> = (0..32768).map(|_| F::random(&mut source)).collect();
    table[32264..32268].fill(F::zero());
    let (rebuilt, state) = whir::commit::<F, E, Shake256Hash>(prover.params(), table).unwrap();
    assert_eq!(root, rebuilt.root);
    assert_eq!(prover.params().folding_factors[0], 2);
    let mut auxiliary_openings = Vec::new();
    for i in [0, 7, 8, state.codeword.len() / 4 - 1] {
        let block = &state.codeword[4 * i..4 * i + 4];
        let mut frame = Vec::with_capacity(120);
        frame.extend_from_slice(b"WHB1");
        frame.extend_from_slice(state.context.as_ref());
        frame.extend_from_slice(&0u32.to_le_bytes());
        frame.extend_from_slice(&(i as u64).to_le_bytes());
        frame.extend_from_slice(&4u64.to_le_bytes());
        frame.extend_from_slice(F::FIXED_LE_BYTES.unwrap()(block));
        assert_eq!(frame.len(), 120);
        assert_eq!(
            frame,
            bincode::serde::encode_to_vec(
                &(b"WHB1", state.context, 0u32, i as u64, block),
                bincode::config::standard().with_fixed_int_encoding(),
            )
            .unwrap()
        );

        let mut scalar = <Shake256Hash as Hash>::new();
        scalar.update_hash_value(&frame);
        let leaf = state.tree.tree[i];
        assert_eq!(scalar.output_reset(), leaf);
        let mut sponge = Shake256::default();
        sponge.update(&frame);
        let mut stream = sponge.clone().finalize_xof();
        let mut bytes = [0u8; 137];
        stream.read(&mut bytes[..13]);
        stream.read(&mut bytes[13..61]);
        // This read begins inside the leaf digest and continues past it.
        stream.read(&mut bytes[61..]);
        assert_eq!(&bytes[..64], leaf.as_ref());
        let mut restarted = [0u8; 137];
        sponge.finalize_xof().read(&mut restarted);
        assert_eq!(bytes, restarted);
        auxiliary_openings.push((i, block, bytes));
    }
    // Verification consumes the state. Replay the same allocations for the tampered proof.
    let mut verifiers =
        [(); 2].map(|_| AuxZkVerifier::<F, E, Shake256Hash>::new(15, 4, 106, 0, root).unwrap());
    let transcript = || {
        let mut t = Transcript::<E>::new_classical_extension::<F>(&[38u8; 64]);
        t.append_message(
            b"HasteBoots Protocol-14 HVZK aux_mask root v1",
            &(15u64, root),
        );
        t
    };
    let mut sender = transcript();
    let mut receiver = transcript();
    let mut native =
        ClassicalTranscript::new(b"HasteBoots typed classical extension v1", &[38u8; 64]);
    native
        .challenge_extension::<F, E>(b"typed extension identity", 0)
        .unwrap();
    native
        .append_message(
            b"HasteBoots Protocol-14 HVZK aux_mask root v1",
            &(15u64, root),
        )
        .unwrap();
    // A synthetic allocation policy for the test. Each masked vector enters
    // the transcript before either side chooses the next slice length.
    let length = |t: &mut Transcript<E>| {
        let mut bytes = [0u8; 2];
        t.get_challenge_bytes(b"test auxiliary prefix length", &mut bytes);
        usize::from(u16::from_le_bytes(bytes) % 1024) + 1
    };
    let mut cursor = 0;
    for _ in 0..8 {
        let n = length(&mut sender);
        assert_eq!(n, length(&mut receiver));
        let mut bytes = [0u8; 2];
        native.challenge_bytes(b"test auxiliary prefix length", &mut bytes);
        assert_eq!(n, usize::from(u16::from_le_bytes(bytes) % 1024) + 1);
        let slot = prover.blind_base_vec(&vec![F::one(); n]).unwrap();
        let [checked, replayed] = verifiers
            .each_mut()
            .map(|v| v.register_blinded_base_vec(slot.masked.clone()).unwrap());
        assert_eq!(replayed.offset, cursor);
        assert_eq!(slot.offset, cursor);
        assert_eq!(checked.offset, cursor);
        for &word in &slot.masked {
            assert_eq!(word, F::random(&mut replay) + F::one());
        }
        sender.append_message(b"test masked prefix", &slot.masked);
        receiver.append_message(b"test masked prefix", &checked.masked);
        native
            .append_message(b"test masked prefix", &checked.masked)
            .unwrap();
        cursor += n;
    }
    let mut pads = Vec::with_capacity(width);
    for _ in 0..width {
        let (claim_offset, witness_pad) = prover.alloc_ext().unwrap();
        for verifier in &mut verifiers {
            assert_eq!(verifier.alloc_ext().unwrap(), claim_offset);
        }
        assert_eq!(claim_offset, cursor);
        let prior: [F; 4] = std::array::from_fn(|_| F::random(&mut replay));
        assert_eq!(witness_pad.as_base_slice(), &prior);
        pads.push(witness_pad);
        cursor += 4;
    }
    let (offset, pad) = prover.alloc_ext().unwrap();
    assert_eq!(offset, cursor);
    for verifier in &mut verifiers {
        assert_eq!(verifier.alloc_ext().unwrap(), cursor);
    }
    let expected: [F; 4] = std::array::from_fn(|_| F::random(&mut replay));
    assert_eq!(pad.as_base_slice(), &expected);
    assert_eq!(prover.alloc_base(0).unwrap().0, cursor + 4);
    for verifier in &mut verifiers {
        assert_eq!(verifier.alloc_base(0).unwrap(), cursor + 4);
    }

    // Continue the very same streams through the real shared proof.
    let params = if shared_context {
        whir::Parameters::<F, E>::new_zk(14, 4, 106, 0).unwrap()
    } else {
        whir::Parameters::<F, E>::new_zk(9, 4, 16, 0).unwrap()
    };
    let n = 1 << params.num_vars;
    let mut local = Vec::new();
    for &arity in groups {
        let rows = (0..arity)
            .map(|_| (0..n).map(|_| F::random(&mut rng)).collect())
            .collect();
        let (_, group) = whir::commit_group::<F, E, Shake256Hash>(&params, rows).unwrap();
        local.extend(group);
    }
    // Eta powers follow global order. Merkle leaves use local slot order.
    let refs: Vec<_> = order.iter().map(|&i| &local[i]).collect();
    // Singleton witness leaves and auxiliary leaves both use WHB1.
    assert_eq!(state.context == refs[0].context, shared_context);
    if shared_context {
        let singleton = &local[0];
        assert_eq!(singleton.group_size, 1);
        assert_eq!(singleton.context, state.context);
        assert_eq!(singleton.codeword.len(), state.codeword.len());
        // At each common address the payload is the only varying part
        // of the WHB1 input. Check every address for this seeded run.
        for (aux, witness) in state
            .codeword
            .chunks_exact(4)
            .zip(singleton.codeword.chunks_exact(4))
        {
            assert_ne!(aux, witness);
        }
    }
    let comms: Vec<_> = refs.iter().map(|s| s.commitment()).collect();
    let mut weights: Vec<_> = (0..n).map(|_| E::random(&mut rng)).collect();
    if width > 1 {
        // Keep the masked claims independent of the random padding.
        weights[n / 2..].fill(E::zero());
    }
    let mut seeds = rng.clone();
    let claims: Vec<_> = refs
        .iter()
        .map(|s| E::dot_base(&weights, &s.evals))
        .collect();
    let masked: Vec<_> = claims
        .iter()
        .zip(&pads)
        .map(|(&c, &p)| (c + p).canonicalized())
        .collect();
    let (proof, eta, sigma) = whir::prove_shared_multi_root_zk_blinded::<F, E, Shake256Hash, _>(
        &params,
        &mut sender,
        &refs,
        weights.clone(),
        &claims,
        &masked,
        &pads,
        pad,
        &mut rng,
    )
    .unwrap();
    native
        .append_message(
            b"WHIR shared multi-root instance v2",
            &(
                params.context::<Shake256Hash>(),
                comms.iter().map(|c| c.root).collect::<Vec<_>>(),
                &proof.tree_roots,
                &proof.group_indices,
                &proof.group_sizes,
                &masked,
            ),
        )
        .unwrap();
    let mask = proof.zk_mask.as_ref().unwrap();
    assert!(mask.mask_claim.is_canonical() && sigma.is_canonical());
    native
        .append_message(
            b"WHIR shared ZK mask v1",
            &(mask.mask_tree_root, mask.mask_claim),
        )
        .unwrap();
    native.append_bytes(b"typed request kind", b"scalar");
    let scalar = native
        .challenge_extension::<F, E>(b"WHIR shared multi-root eta v1", 1)
        .unwrap();
    assert_eq!(eta, scalar[0]);

    // Regenerate the four independent mask streams and their grouped commitment.
    let mask_rows: Vec<Vec<F>> = (0..4)
        .map(|_| {
            let mut seed = [0; 32];
            seeds.fill_bytes(&mut seed);
            let mut stream = StdRng::from_seed(seed);
            (0..n).map(|_| F::random(&mut stream)).collect()
        })
        .collect();
    let (_, rebuilt_mask) =
        whir::commit_group::<F, E, Shake256Hash>(&params, mask_rows.clone()).unwrap();
    assert_eq!(rebuilt_mask[0].tree.root, mask.mask_tree_root);
    let block = 1 << params.folding_factors[0];
    assert_eq!(proof.base_multiproofs.len(), groups.len());
    assert_eq!(proof.base_blocks.len(), width);
    assert!(!mask.mask_blocks.is_empty());
    for (i, st) in refs.iter().enumerate() {
        assert_eq!(proof.tree_roots[i], st.tree.root);
        assert_eq!(proof.group_indices[i], st.group_index);
        assert_eq!(proof.group_sizes[i], st.group_size);
        assert_eq!(proof.base_blocks[i].len(), mask.mask_blocks.len());
    }
    let mut addresses = Vec::with_capacity(mask.mask_blocks.len());
    for (j, opening) in mask.mask_blocks.iter().enumerate() {
        let addr = refs[0]
            .codeword
            .chunks_exact(block)
            .position(|v| v == proof.base_blocks[0][j])
            .unwrap();
        addresses.push(addr);
        let range = addr * block..(addr + 1) * block;
        for (st, opened) in refs.iter().zip(&proof.base_blocks) {
            assert_eq!(opened[j], st.codeword[range.clone()]);
        }
        assert_eq!(opening.len(), 4 * block);
        for (st, opened) in rebuilt_mask.iter().zip(opening.chunks_exact(block)) {
            assert_eq!(opened, &st.codeword[range.clone()]);
        }
    }
    assert!(addresses.windows(2).all(|pair| pair[0] < pair[1]));
    // Each tree contributes one proof in first-seen order, even if the
    // first encountered row has a nonzero local slot.
    let mut seen = Vec::new();
    for st in &refs {
        if !seen.contains(&st.tree.root) {
            let expected = st.tree.query_multi(&addresses);
            assert_eq!(
                proof.base_multiproofs[seen.len()].aux_hashes,
                expected.aux_hashes
            );
            seen.push(st.tree.root);
        }
    }
    assert_eq!(seen.len(), groups.len());
    assert_eq!(
        mask.mask_multiproof.aux_hashes,
        rebuilt_mask[0].tree.query_multi(&addresses).aux_hashes
    );
    // Rebuild every tree's leaf bytes in local order at common addresses.
    let mut rest = local.as_slice();
    let mut trees = Vec::new();
    for &arity in groups {
        let (group, tail) = rest.split_at(arity);
        rest = tail;
        trees.push(group);
    }
    assert!(rest.is_empty());
    trees.push(&rebuilt_mask);
    for group in trees {
        let first = &group[0];
        for i in [0, 7, 8, first.codeword.len() / block - 1] {
            let mut frame = if group.len() == 1 { b"WHB1" } else { b"WHG1" }.to_vec();
            frame.extend_from_slice(first.context.as_ref());
            if group.len() == 1 {
                frame.extend_from_slice(&0u32.to_le_bytes());
            }
            frame.extend_from_slice(&(i as u64).to_le_bytes());
            frame.extend_from_slice(&((group.len() * block) as u64).to_le_bytes());
            for st in group {
                let words = &st.codeword[i * block..(i + 1) * block];
                frame.extend_from_slice(F::FIXED_LE_BYTES.unwrap()(words));
            }
            let mut sponge = Shake256::default();
            sponge.update(&frame);
            let mut digest = [0; 64];
            sponge.finalize_xof().read(&mut digest);
            assert_eq!(first.tree.tree[i].as_ref(), &digest);
        }
    }

    // Invert the sumcheck permutation for the actual number of rows.
    assert!(!eta.is_zero());
    let mask_factor = (0..width).fold(E::one(), |v, _| v * eta);
    let inv_factor = E::one() / mask_factor;
    let simulated_mask: Vec<_> = (0..n)
        .map(|i| {
            let words: [F; 4] = std::array::from_fn(|d| mask_rows[d][i]);
            let real_mask = E::from_base_slice(&words);
            let mixed = refs
                .iter()
                .rev()
                .fold(E::zero(), |v, s| v * eta + E::from_base(s.evals[i]));
            let coin = real_mask + inv_factor * mixed;
            assert_eq!(coin - inv_factor * mixed, real_mask);
            coin
        })
        .collect();
    // Recover each opened mask block using just the simulated codeword
    // and the witness blocks disclosed at that same address.
    let simulated_rows = (0..4)
        .map(|d| {
            simulated_mask
                .iter()
                .map(|z| z.as_base_slice()[d])
                .collect()
        })
        .collect();
    let (_, encoded) = whir::commit_group::<F, E, Shake256Hash>(&params, simulated_rows).unwrap();
    for (j, &addr) in addresses.iter().enumerate() {
        for lane in 0..block {
            let words: [F; 4] = std::array::from_fn(|d| encoded[d].codeword[addr * block + lane]);
            let mixed = proof
                .base_blocks
                .iter()
                .rev()
                .fold(E::zero(), |v, row| v * eta + E::from_base(row[j][lane]));
            let recovered = E::from_base_slice(&words) - inv_factor * mixed;
            for (d, &word) in recovered.as_base_slice().iter().enumerate() {
                assert_eq!(word, mask.mask_blocks[j][d * block + lane]);
            }
        }
    }
    // From here the simulation uses only the masked claims, eta, public
    // weights and the coupled coins. Compare the actual wire messages.
    let mut row: Vec<_> = simulated_mask.iter().map(|&z| mask_factor * z).collect();
    let mut target = row
        .iter()
        .zip(&weights)
        .fold(E::zero(), |s, (&f, &w)| s + f * w);
    let masked_target = masked
        .iter()
        .rev()
        .fold(mask.mask_claim, |v, &c| v * eta + c);
    let simulated_offset = (masked_target - target).canonicalized();
    assert_eq!(simulated_offset, sigma);
    let mut replay_alphas = Vec::new();
    let fold = |v: &[E], alpha: E| -> Vec<E> {
        v.chunks_exact(2)
            .map(|a| a[0] + alpha * (a[1] - a[0]))
            .collect()
    };
    let mut w = weights.clone();
    native
        .append_message(b"WHIR shared ZK blinded sigma_otp v1", &simulated_offset)
        .unwrap();
    assert_eq!(proof.initial_sumcheck.len(), params.folding_factors[0]);
    for (step, poly) in proof.initial_sumcheck.iter().enumerate() {
        assert!(poly.c0.is_canonical() && poly.c1.is_canonical() && poly.c2.is_canonical());
        // Compute the linear term directly, independently of sigma.
        let mut coeffs = [E::zero(); 3];
        for (f, g) in row.chunks_exact(2).zip(w.chunks_exact(2)) {
            let df = f[1] - f[0];
            let dg = g[1] - g[0];
            coeffs[0] += f[0] * g[0];
            coeffs[1] += f[0] * dg + df * g[0];
            coeffs[2] += df * dg;
        }
        let coeffs = coeffs.map(Field::canonicalized);
        assert_eq!(coeffs, [poly.c0, poly.c1, poly.c2]);
        assert_eq!(poly.boolean_sum(), target);
        native
            .append_message(b"WHIR sumcheck poly v1", &(0u64, step as u64, coeffs))
            .unwrap();
        native.append_bytes(b"typed request kind", b"scalar");
        let alpha = native
            .challenge_extension::<F, E>(b"WHIR sumcheck alpha v1", 1)
            .unwrap()[0];
        replay_alphas.push(alpha);
        target = coeffs[0] + alpha * (coeffs[1] + alpha * coeffs[2]);
        row = fold(&row, alpha);
        w = fold(&w, alpha);
        assert_eq!(
            target,
            row.iter().zip(&w).fold(E::zero(), |s, (&f, &g)| s + f * g)
        );
    }
    // Replay the first challenge independently of the prover's sorted keys.
    assert_eq!(params.pow_bits, 0);
    if let Some(round) = proof.rounds.first() {
        native
            .append_message(b"WHIR round root v1", &(1u64, round.root))
            .unwrap();
        native.append_bytes(b"typed request kind", b"scalar");
        native
            .challenge_extension::<F, E>(b"WHIR ood point v1", 1)
            .unwrap();
        native
            .append_message(b"WHIR ood eval v1", &(1u64, round.ood_eval))
            .unwrap();
    } else {
        native
            .append_message(b"WHIR final poly v1", &proof.final_poly)
            .unwrap();
    }
    let mut bytes = vec![0; params.queries[0] * 8];
    native.challenge_bytes(b"WHIR coset queries v1", &mut bytes);
    assert_eq!(
        addresses,
        distinct_blocks(&bytes, refs[0].codeword.len() / block)
    );
    // A verifier can revisit an earlier auxiliary opening after it sees
    // the sumcheck challenges. Replay those probes without advancing the
    // transcript. A different payload at the same address has its own stream.
    for alpha in &replay_alphas {
        let selector = F::FIXED_LE_BYTES.unwrap()(alpha.as_base_slice())[0] as usize;
        let (index, opened, before) = &auxiliary_openings[selector % auxiliary_openings.len()];
        let probe = |payload: &[F]| {
            let frame = bincode::serde::encode_to_vec(
                &(b"WHB1", state.context, 0u32, *index as u64, payload),
                bincode::config::standard().with_fixed_int_encoding(),
            )
            .unwrap();
            let mut hash = Shake256::default();
            hash.update(&frame);
            let mut bytes = [0u8; 137];
            hash.finalize_xof().read(&mut bytes);
            bytes
        };
        let mut other = opened.to_vec();
        other[0] = (other[0] + F::one()).canonicalized();
        assert_ne!(&probe(&other)[..64], &before[..64]);
        assert_eq!(&probe(opened), before);
    }
    let checked = whir::verify_shared_multi_root_zk_blinded::<F, E, Shake256Hash, _>(
        &params,
        &mut receiver,
        &comms,
        &masked,
        sigma,
        &proof,
        |alphas| {
            assert!(alphas.starts_with(&replay_alphas));
            Ok(alphas.iter().fold(weights.clone(), |v, &a| fold(&v, a)))
        },
    )
    .unwrap();
    assert_eq!(checked, eta);
    // Finish the same auxiliary session after the witness opening.
    // Both multiplicity registrations consume the next unused slots.
    let aux_params = prover.params().clone();
    let mut tails = rng.clone();
    let mut rebuild = |stage: usize, mut head: Vec<F>| {
        head.resize_with(1 << 15, || F::random(&mut tails));
        let blind = 32264 + 4 * stage;
        head[blind..blind + 4].fill(F::zero());
        whir::commit::<F, E, Shake256Hash>(&aux_params, head).unwrap()
    };
    let mut other_trees = Vec::new();
    let mut mult_claims = [E::zero(); 2];
    let mut pos = cursor + 4;
    for stage in [1, 2] {
        let values = vec![F::one(); 8 * stage];
        let (commitment, offset) = prover.commit_masked_mult(stage, &values, &mut rng).unwrap();
        assert_eq!(offset, pos);
        let mut head = state.evals[pos..pos + values.len() + 4].to_vec();
        for (word, &value) in head.iter_mut().zip(&values) {
            *word = (*word + value).canonicalized();
        }
        pos += head.len();
        let (bound, tree) = rebuild(stage, head);
        assert_eq!(bound.root, commitment);
        other_trees.push(tree);
        let weights = vec![E::one(); values.len()];
        let claim = prover.set_mult_weights(stage, weights.clone()).unwrap();
        mult_claims[stage - 1] = claim;
        for verifier in &mut verifiers {
            assert_eq!(
                verifier
                    .register_masked_mult(stage, commitment, values.len())
                    .unwrap(),
                offset
            );
            verifier
                .set_mult_weights(stage, weights.clone(), claim)
                .unwrap();
        }
    }
    let mut gate = Vec::new();
    // Exercise a fifth gate and padding in the shared-context fixture.
    if shared_context {
        use snarks::zk_aux::AuxExpr;
        let two = E::one() + E::one();
        let mut a = AuxExpr::constant(E::one());
        a.add_raw_aux_ext::<F>(E::one(), 0);
        let b = AuxExpr::constant(two);
        // Gate evaluation reads only auxiliary terms. Reject either invalid operand
        // before reserving a pad or incrementing the gate index on either side.
        let mut invalid = a.clone();
        invalid.gate_terms.push((0, E::one()));
        for (lhs, rhs) in [(&invalid, &b), (&a, &invalid)] {
            assert!(prover.add_mul_gate(lhs.clone(), rhs.clone()).is_err());
            for verifier in &mut verifiers {
                assert!(verifier.add_mul_gate(lhs.clone(), rhs.clone()).is_err());
            }
        }
        let slot = prover.add_mul_gate(a.clone(), b.clone()).unwrap();
        assert_eq!((slot.gate_idx, slot.r_offset), (0, pos));
        let mut linear = AuxExpr::zero();
        linear.add_gate_out::<F>(E::one(), slot);
        linear.add_scaled(-two, &a);
        prover.add_zero_eq(linear.clone());
        for verifier in &mut verifiers {
            let replay = verifier.add_mul_gate(a.clone(), b.clone()).unwrap();
            assert_eq!((replay.gate_idx, replay.r_offset), (0, pos));
            verifier.add_zero_eq(linear.clone());
        }
        let product = (E::one() + E::from_base_slice(&state.evals[..4])) * two;
        assert!(!product.is_zero());
        let masked = product + E::from_base_slice(&state.evals[pos..pos + 4]);
        gate.extend(masked.as_base_slice().iter().map(|&v| v.canonicalized()));
        pos += 4;
    }
    // Three dummy inputs followed by four output pads. Only gate 2 adds u3.
    let mut dummy = state.evals[pos + 12..pos + 28].to_vec();
    for (word, &value) in dummy[8..12].iter_mut().zip(&state.evals[pos + 8..pos + 12]) {
        *word = (*word + value).canonicalized();
    }
    gate.extend(dummy);
    gate.resize(gate.len().next_power_of_two(), F::zero());
    let (gate_root, gate_tree) = rebuild(3, gate);
    other_trees.push(gate_tree);
    let parent = || {
        let mut t = Transcript::<F>::new_classical(&[38u8; 64]);
        t.append_message(b"test completed witness opening", &(root, eta, sigma));
        t
    };
    #[cfg(feature = "transcript-audit")]
    let draws = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    #[cfg(feature = "transcript-audit")]
    let fields = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    #[cfg(feature = "transcript-audit")]
    let audit = {
        let draws = draws.clone();
        let fields = fields.clone();
        let requests = AuxDraw::requests();
        helper::classical_transcript::audit::observe_with_output_chunks(
            |_| {},
            |_| {},
            move |input, offset, bytes| {
                AuxDraw::record(&mut fields.lock().unwrap(), &requests, input, offset, bytes);
                // Match the entire trailing challenge request frame.
                let label = b"WHIR coset queries v1";
                let mut frame = vec![2];
                frame.extend_from_slice(&(label.len() as u64).to_le_bytes());
                frame.extend_from_slice(label);
                frame.extend_from_slice(&8u64.to_le_bytes());
                frame.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                if input.ends_with(&frame) {
                    assert_eq!(offset, 0);
                    let mut sponge = Shake256::default();
                    sponge.update(input);
                    let mut expected = vec![0; bytes.len()];
                    sponge.finalize_xof().read(&mut expected);
                    assert_eq!(expected, bytes);
                    draws.lock().unwrap().push(expected);
                }
            },
        )
        .unwrap()
    };
    let mut batch = prover.finish(&mut parent(), &mut rng).unwrap();
    assert_eq!(batch.aux_mask_root, root);
    assert_eq!(batch.gate_c_root, gate_root.root);
    assert_eq!(batch.shared_proof.base_blocks.len(), 4);
    let opened = &batch.shared_proof.base_blocks[0];
    assert!(!opened.is_empty() && opened.len() <= 106);
    let mut start = 0;
    let mut indices = Vec::with_capacity(opened.len());
    for block in opened {
        let index = state
            .codeword
            .chunks_exact(4)
            .skip(start)
            .position(|words| words == block)
            .unwrap()
            + start;
        indices.push(index);
        start = index + 1;
    }
    assert_eq!(batch.shared_proof.base_multiproofs.len(), 4);
    for (i, st) in std::iter::once(&state).chain(&other_trees).enumerate() {
        assert_eq!(batch.shared_proof.tree_roots[i], st.tree.root);
        assert_eq!(batch.shared_proof.base_blocks[i].len(), indices.len());
        for (&j, words) in indices.iter().zip(&batch.shared_proof.base_blocks[i]) {
            assert_eq!(words, &st.codeword[4 * j..4 * j + 4]);
        }
        assert_eq!(
            batch.shared_proof.base_multiproofs[i].aux_hashes,
            st.tree.query_multi(&indices).aux_hashes
        );
    }
    let [verifier, replayed] = verifiers;
    verifier.verify(&mut parent(), &batch).unwrap();
    #[cfg(feature = "transcript-audit")]
    {
        drop(audit);
        let draws = draws.lock().unwrap();
        let proof = &batch.shared_proof;
        let rounds = proof.rounds.len() + 1;
        assert_eq!(draws.len(), 2 * rounds);
        assert_eq!(draws[..rounds], draws[rounds..]);
        for (i, bytes) in draws[..rounds].iter().enumerate() {
            assert_eq!(bytes.len(), 8 * aux_params.queries[i]);
            let size = 1 << aux_params.folding_factors[i];
            let unique = distinct_blocks(bytes, aux_params.domain_len(i) / size);
            if i == 0 {
                assert_eq!(unique, indices);
                for tree in &proof.base_blocks {
                    assert_eq!(tree.len(), unique.len());
                    assert!(tree.iter().all(|block| block.len() == size));
                }
                assert_eq!(
                    proof.zk_mask.as_ref().unwrap().mask_blocks.len(),
                    unique.len()
                );
            } else {
                let opening = if i + 1 == rounds {
                    proof.final_ext_opening.as_ref()
                } else {
                    proof.rounds[i].ext_opening.as_ref()
                }
                .unwrap();
                assert_eq!(opening.blocks.len(), unique.len());
                assert!(opening.blocks.iter().all(|block| block.len() == size));
            }
        }
    }
    check_cross_evaluations(
        parent(),
        pos,
        shared_context,
        mult_claims,
        [&state, &other_trees[0], &other_trees[1], &other_trees[2]],
        &batch,
        #[cfg(feature = "transcript-audit")]
        &fields.lock().unwrap(),
    );
    batch.shared_proof.base_blocks[0][0][0] += F::one();
    assert!(replayed.verify(&mut parent(), &batch).is_err());
}

// Recompute the dense stage evaluations directly on the four reconstructed
// tables. The optional first gate enforces C = 2 * (1 + aux[0]).
fn check_cross_evaluations(
    mut parent: Transcript<algebra::Goldilocks>,
    pos: usize,
    user_gate: bool,
    mult: [algebra::GoldilocksExtension4; 2],
    tables: [&whir::State<algebra::Goldilocks, pcs::utils::hash::Shake256Hash>; 4],
    batch: &snarks::zk_aux::AuxBatchProof<
        algebra::Goldilocks,
        algebra::GoldilocksExtension4,
        pcs::utils::hash::Digest512,
    >,
    #[cfg(feature = "transcript-audit")] log: &[AuxDraw],
) {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    let roots = tables.map(|st| st.bound_root);
    let first = usize::from(user_gate);
    let gates = first + 4;
    let padded = gates.next_power_of_two();
    let vars = padded.ilog2() as usize;
    let cursor = pos + 28 + 4 * (1 + 3 * vars);
    parent.append_message(
        b"HasteBoots AuxZkBatch finish v1",
        &(
            15u64,
            cursor as u64,
            gates as u64,
            roots[0],
            roots[1],
            roots[2],
            roots[3],
        ),
    );
    let mut child = parent
        .fork_classical_extension::<F, E>(
            b"HasteBoots AuxZkBatch classical child v1",
            b"AuxZkBatch",
        )
        .unwrap();
    child.append_message(
        b"HasteBoots AuxZkBatch mult tilde claims v1",
        &(mult[0], mult[1]),
    );
    let linear: E = child.get_challenge(b"AuxZkBatch gamma_lin v1");
    child.append_message(b"AuxZkBatch y_lin_gate v1", &batch.y_lin_gate);
    assert_eq!(batch.gate_sumcheck.len(), vars);
    let r: Vec<E> = (0..vars)
        .map(|_| child.get_challenge(b"AuxZkBatch gate zerocheck r"))
        .collect();
    let rho: E = child.get_challenge(b"AuxZkBatch gate zerocheck rho");
    let z: Vec<E> = batch
        .gate_sumcheck
        .iter()
        .enumerate()
        .map(|(i, poly)| {
            child.append_message(b"AuxZkBatch gate sc poly v1", &(i as u64, poly));
            child.get_challenge(b"AuxZkBatch gate sc z")
        })
        .collect();
    child.append_message(b"AuxZkBatch gate terminal v1", &batch.gate_terminal);
    let gamma: E = child.get_challenge(b"AuxZkBatch root fold gamma v1");
    let one = E::one();
    let two = one + one;
    let eq = |p: &[E], j: usize| {
        p.iter().enumerate().fold(one, |v, (i, &x)| {
            v * if (j >> i) & 1 == 1 { x } else { one - x }
        })
    };
    let cube = |j: usize| {
        (0..vars)
            .map(|i| if (j >> i) & 1 == 1 { one } else { E::zero() })
            .collect::<Vec<_>>()
    };
    let dot = |p: &[E], values: &[E]| {
        values
            .iter()
            .enumerate()
            .fold(E::zero(), |a, (j, &v)| a + eq(p, j) * v)
    };
    let slot =
        |row: usize, offset: usize| E::from_base_slice(&tables[row].evals[offset..offset + 4]);
    let mask = |row: usize, p: &[E]| {
        let coeff = |j: usize| slot(row, pos + 28 + 4 * j);
        p.iter().enumerate().fold(coeff(0), |v, (j, &x)| {
            let d = 1 + 3 * j;
            v + x * (coeff(d) + x * (coeff(d + 1) + x * coeff(d + 2)))
        })
    };
    let mut av = vec![E::zero(); gates];
    let mut bv = av.clone();
    if user_gate {
        av[0] = one + slot(0, 0);
        bv[0] = two;
    }
    av[first] = slot(0, pos);
    bv[first + 1] = slot(0, pos + 4);
    av[first + 2] = one;
    bv[first + 2] = slot(0, pos + 8);
    let pads = |row: usize| {
        let mut v = Vec::new();
        if user_gate {
            v.push(slot(row, pos - 4));
        }
        v.extend((0..4).map(|j| slot(row, pos + 12 + 4 * j)));
        v
    };
    let cv: Vec<_> = (0..padded).map(|j| slot(3, 4 * j)).collect();
    let rv = pads(0);
    let mut expected_linear = cv[first + 3];
    if user_gate {
        expected_linear += linear * cv[0];
    }
    assert_eq!(batch.y_lin_gate, expected_linear);
    for j in 0..gates {
        assert_eq!(cv[j] - rv[j], av[j] * bv[j]);
    }
    assert!(cv[gates..].iter().all(Zero::is_zero));
    let at = |p: &[E]| [dot(p, &av), dot(p, &bv), dot(p, &cv), dot(p, &rv)];
    assert_eq!(at(&z), batch.gate_terminal);
    let eq_rz = |p: &[E]| {
        r.iter()
            .zip(p)
            .fold(one, |v, (&x, &y)| v * ((one - x) * (one - y) + x * y))
    };
    let masked = |p: &[E]| {
        let [a, b, c, m] = at(p);
        eq_rz(p) * (a * b - (c - m)) + rho * mask(0, p)
    };
    // The honest product gap vanishes on the cube, leaving only the mask.
    let mask_sum = |row| (0..padded).fold(E::zero(), |v, j| v + mask(row, &cube(j)));
    assert!(!rho.is_zero());
    let mut claim = rho * mask_sum(0);
    for (i, poly) in batch.gate_sumcheck.iter().enumerate() {
        assert_eq!(poly.eval(E::zero()) + poly.eval(one), claim);
        // Four distinct samples determine each cubic. Sum the Boolean suffix directly.
        for sample in [E::zero(), one, two, two + one] {
            let expected = (0..(1usize << (vars - i - 1))).fold(E::zero(), |acc, bits| {
                let mut p = z[..i].to_vec();
                p.push(sample);
                p.extend_from_slice(&cube(bits)[..vars - i - 1]);
                acc + masked(&p)
            });
            assert_eq!(poly.eval(sample), expected);
        }
        claim = poly.eval(z[i]);
    }
    assert_eq!(claim, masked(&z));
    let mut cross = Vec::new();
    let mut matrix = [[E::zero(); 4]; 4];
    for (i, st) in tables.iter().enumerate() {
        let ext = |offset: usize| E::from_base_slice(&st.evals[offset..offset + 4]);
        let mult_value = |n: usize| {
            st.evals[..n]
                .iter()
                .fold(ext(n), |a, &v| a + E::from_base(v))
        };
        let mut w0 = -ext(pos + 24);
        let mut w3 = ext(4 * (first + 3));
        let mut wa = eq(&z, first) * ext(pos);
        if user_gate {
            w0 -= linear * (ext(pos - 4) + two * ext(0));
            w3 += linear * ext(0);
            wa += eq(&z, 0) * ext(0);
        }
        let wb = eq(&z, first + 1) * ext(pos + 4) + eq(&z, first + 2) * ext(pos + 8);
        let aux = [w0, wa, wb, dot(&z, &pads(i)), mask(i, &z), mask_sum(i)]
            .into_iter()
            .rev()
            .fold(E::zero(), |a, c| a * gamma + c);
        let gate_value = (0..padded).fold(E::zero(), |v, j| v + eq(&z, j) * ext(4 * j));
        let base = [aux, mult_value(8), mult_value(16), w3 + gamma * gate_value];
        for (s, value) in base.into_iter().enumerate() {
            let slot = ext(32264 + 4 * s);
            matrix[i][s] = value + slot;
            if i == s {
                assert!(slot.is_zero());
            } else {
                cross.push(matrix[i][s]);
            }
        }
    }
    // Recover the auxiliary and gate diagonals using only the transmitted claims.
    let [a, b, c, m] = batch.gate_terminal;
    let public_a = eq(&z, first + 2) + if user_gate { eq(&z, 0) } else { E::zero() };
    let public_b = if user_gate {
        two * eq(&z, 0)
    } else {
        E::zero()
    };
    let lin_aux = (if user_gate { linear * two } else { E::zero() }) - batch.y_lin_gate;
    let current = batch.gate_sumcheck.last().unwrap().eval(z[vars - 1]);
    let initial = batch.gate_sumcheck[0].eval(E::zero()) + batch.gate_sumcheck[0].eval(one);
    let mask_z = (current - eq_rz(&z) * (a * b - (c - m))) * rho.inv();
    let diag0 = [
        lin_aux,
        a - public_a,
        b - public_b,
        m,
        mask_z,
        initial * rho.inv(),
    ]
    .into_iter()
    .rev()
    .fold(E::zero(), |s, v| s * gamma + v);
    assert_eq!(diag0, matrix[0][0]);
    assert_eq!(batch.y_lin_gate + gamma * c, matrix[3][3]);
    assert_eq!(cross, batch.cross_evals);
    assert_eq!([matrix[1][1], matrix[2][2]], mult);
    child.append_message(b"AuxZkBatch cross evals v1", &cross);
    let beta: E = child.get_challenge(b"AuxZkBatch stage beta v1");
    let claims: Vec<_> = matrix
        .iter()
        .map(|row| row.iter().rev().fold(E::zero(), |a, &v| a * beta + v))
        .collect();
    let proof = &batch.shared_proof;
    child.append_message(
        b"WHIR shared multi-root instance v2",
        &(
            tables[0].context,
            roots.to_vec(),
            &proof.tree_roots,
            &proof.group_indices,
            &proof.group_sizes,
            &claims,
        ),
    );
    let mask = proof.zk_mask.as_ref().unwrap();
    child.append_message(
        b"WHIR shared ZK mask v1",
        &(mask.mask_tree_root, mask.mask_claim),
    );
    let eta: E = child.get_challenge(b"WHIR shared multi-root eta v1");
    let target = claims
        .iter()
        .rev()
        .fold(mask.mask_claim, |a, &v| a * eta + v);
    assert_eq!(proof.initial_sumcheck[0].boolean_sum(), target);
    #[cfg(feature = "transcript-audit")]
    {
        let mut challenges: Vec<(&'static [u8], E)> = vec![(b"AuxZkBatch gamma_lin v1", linear)];
        for x in r {
            challenges.push((b"AuxZkBatch gate zerocheck r", x));
        }
        challenges.push((b"AuxZkBatch gate zerocheck rho", rho));
        for x in z {
            challenges.push((b"AuxZkBatch gate sc z", x));
        }
        challenges.push((b"AuxZkBatch root fold gamma v1", gamma));
        challenges.push((b"AuxZkBatch stage beta v1", beta));
        challenges.push((b"WHIR shared multi-root eta v1", eta));
        assert_eq!(log.len(), 2 * challenges.len());
        let (prover, verifier) = log.split_at(challenges.len());
        assert_eq!(prover, verifier);
        for (draw, (tag, challenge)) in prover.iter().zip(challenges) {
            assert_eq!(draw.tag, tag);
            assert_eq!(draw.decode(), challenge);
        }
        AuxDraw::check_gate_chain(prover, tables[0].context, &roots, &claims, batch);
    }
}
