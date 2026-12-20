use super::*;
use crate::v13::{
    fold::{Gate, GateExpr},
    native::Pair,
    rows::PublicKey,
};
use rand::{SeedableRng, rngs::StdRng};
use sha3::digest::{ExtendableOutput, XofReader};

fn hash(data: &[u8]) -> Hash {
    let mut state = Shake256::default();
    state.update(data);
    let mut out = [0; 64];
    state.finalize_xof().read(&mut out);
    out
}

// Rebuild a path using independent framing and no prefix reuse.
fn path<const N: usize>(tree: &OpeningTree<[u64; N], 15>, i: usize, slot: u64, salt: Salt) -> Hash {
    let mut domain = vec![1];
    domain.extend(slot.to_le_bytes());
    domain.extend(salt);
    domain.push(1);
    let mut leaf = domain.clone();
    leaf.extend(if N == 4 { b"WHB1" } else { b"WHG1" });
    leaf.extend(kernel::base_header().1);
    if N == 4 {
        leaf.extend(0u32.to_le_bytes());
    }
    leaf.extend((i as u64).to_le_bytes());
    leaf.extend((N as u64).to_le_bytes());
    for x in tree.block(i).unwrap() {
        leaf.extend(x.to_le_bytes());
    }
    assert_eq!(leaf.len(), if N == 4 { 162 } else { 254 });
    rebuild(tree, &domain, i, hash(&leaf))
}

fn rebuild<T: Copy, const H: usize>(
    tree: &OpeningTree<T, H>,
    domain: &[u8],
    mut i: usize,
    mut current: Hash,
) -> Hash {
    for height in 0..H {
        let sibling = tree.node(height, i ^ 1).unwrap();
        let mut msg = domain.to_vec();
        msg.extend([1, 1 + height as u8]);
        msg.extend(((i / 2) as u32).to_le_bytes());
        for child in if i % 2 == 0 {
            [current, sibling]
        } else {
            [sibling, current]
        } {
            msg.extend(child);
        }
        assert_eq!(msg.len(), 176);
        current = hash(&msg);
        i /= 2;
    }
    current
}

#[test]
fn transform_inputs_preserve_each_coefficient() {
    use transform_input::{Base, Extension, Mask, gather};

    // The same cell and lane must land at the same address whether the
    // source is a flat mask or a slice of quartic cells.
    let cells: Vec<[u64; 4]> = (0..32768u64)
        .map(|i| [i, 3 * i + 1, 7 * i + 11, u64::MAX - i])
        .collect();
    let mask: Box<[u64; 131072]> = cells
        .iter()
        .flatten()
        .copied()
        .collect::<Vec<_>>()
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let base: Box<Auxiliary> = cells
        .iter()
        .map(|x| x[3])
        .collect::<Vec<_>>()
        .into_boxed_slice()
        .try_into()
        .unwrap();

    for lane in 0..4 {
        let expected: Vec<F> = cells.iter().map(|x| F::new(x[lane])).collect();
        assert_eq!(gather::<F, _>(&Mask(&mask), lane), expected);
        for n in [0, 1, 512, 4096, 16384, 32768] {
            assert_eq!(gather::<F, _>(&Extension(&cells[..n]), lane), expected[..n]);
        }
        if lane == 3 {
            assert_eq!(gather::<F, _>(&Base(&base), 0), expected);
        }
    }
}

#[test]
fn standalone_whb1_closed_form() {
    let input: Box<Auxiliary> = (0..32768u64)
        .map(|i| 3 + 5 * (i & 1) + 7 * ((i >> 1) & 1) + 11 * (i >> 14))
        .collect::<Vec<_>>()
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let tree = BaseTree::commit(&Domain::Online(7, [3; 32]).shake(), &input);
    // Generated independently by FormalProof4FHE/scripts/v13-base-vector.py.
    let expected = "0a0971528f20fd29807299c9e3a15e8755d474f02a2efb8f5f42bcb68fb70de155f2354aac217ea2b13aefefbf58bf398fe916faf092215f9d026e8288baaf08";
    let actual: String = tree.root().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(actual, expected);
    for i in [0, 1, 2, 17, 4095, 16384, 32766, 32767] {
        assert_eq!(tree.root(), path(&tree, i, 7, [3; 32]));
    }
    assert_ne!(tree.root(), path(&tree, 0, 8, [3; 32]));
    assert_ne!(tree.root(), path(&tree, 0, 7, [2; 32]));
    assert_eq!(tree.node(15, 0), Some(tree.root()));
    assert_eq!(tree.block(32768), None);
    assert_eq!(tree.node(0, 32768), None);
    assert_eq!(tree.node(15, 1), None);
    assert_eq!(tree.node(16, 0), None);
    assert_eq!(tree.node(usize::MAX, usize::MAX), None);
}

#[test]
fn standalone_whg1_closed_form() {
    let input: Box<[u64; 131072]> = (0..131072u64)
        .map(|k| {
            let (i, l) = (k / 4, k % 4);
            3 + l + 5 * (i & 1) + (7 + l) * ((i >> 1) & 1) + (11 + 2 * l) * (i >> 14)
        })
        .collect::<Vec<_>>()
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let tree = MaskTree::commit_mask(&Domain::Online(7, [3; 32]).shake(), &input);
    // Generated independently by FormalProof4FHE/scripts/v13-base-vector.py.
    let mask_expected = "cda2e3b60077a69afe349328aaefb17a91adca9efee4bbbdd7c132a9391c6db186da50814923f958b9d436bb8f6e3a7303615669bdf8ea708b56f2f878ff6b7a";
    let actual: String = tree.root().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(actual, mask_expected);
    for i in [0, 1, 2, 17, 4095, 16384, 32766, 32767] {
        assert_eq!(tree.root(), path(&tree, i, 7, [3; 32]));
    }
    assert_ne!(tree.root(), path(&tree, 0, 8, [3; 32]));
    assert_ne!(tree.root(), path(&tree, 0, 7, [2; 32]));
    assert_eq!(tree.node(15, 0), Some(tree.root()));
    assert_eq!(tree.block(32768), None);
    assert_eq!(tree.node(0, 32768), None);
    assert_eq!(tree.node(15, 1), None);
    assert_eq!(tree.node(16, 0), None);
}

// Independent enumeration using the seven header fields, then four
// child fields and three products at every inner node.
fn initial_gates() -> Vec<Gate> {
    fn operand(pos: usize) -> GateExpr {
        let terms = (0..4)
            .map(|j| {
                let mut coefficient = [0; 4];
                coefficient[j] = 0xffff_ffff_0000_0000;
                (pos + j, coefficient)
            })
            .collect();
        GateExpr {
            constant: [0; 4],
            terms,
        }
    }
    let mut gates = Vec::new();
    for (off, width, slots, layers) in [(0, 1534, 18, 20), (21504, 255, 13, 10)] {
        let masks: usize = (1..=layers).map(|depth| 4 * (1 + 3 * depth)).sum();
        let mut header = off + width + 4 + masks;
        let mut next = header + 28 * slots;
        for _ in 0..slots {
            for (a, b) in [(0, 3), (1, 2), (2, 3), (5, 6), (4, 5)] {
                gates.push(Gate {
                    a: operand(header + 4 * a),
                    b: operand(header + 4 * b),
                    offset: next,
                });
                next += 4;
            }
            header += 28;
        }
        for _ in 0..layers {
            for _ in 0..slots {
                let base = next;
                next += 16;
                for (a, b) in [(0, 3), (1, 2), (2, 3)] {
                    gates.push(Gate {
                        a: operand(base + 4 * a),
                        b: operand(base + 4 * b),
                        offset: next,
                    });
                    next += 4;
                }
            }
        }
    }
    assert_eq!(gates.len(), 1625);
    while gates.len() < 1745 {
        let zero = || GateExpr {
            constant: [0; 4],
            terms: vec![],
        };
        gates.push(Gate {
            a: zero(),
            b: zero(),
            offset: 4 * gates.len(),
        });
    }
    gates
}

#[test]
fn initial_commitment_matches_expanded_template() {
    use rand::Rng;
    let mut rng = StdRng::seed_from_u64(1297);
    let gates = initial_gates();
    for edge in [false, true] {
        let mut aux: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        for (i, x) in aux.iter_mut().enumerate() {
            *x = if edge {
                [0, 1, 0xffff_ffff_0000_0000, 0xffff_ffff][i % 4]
            } else {
                rng.random_range(0..0xffff_ffff_0000_0001)
            };
        }
        let mut expanded: Box<Auxiliary> = vec![1; 32768].into_boxed_slice().try_into().unwrap();
        let mut compact: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        assert!(fold::gate_row(&aux, &gates, &mut expanded));
        assert!(fold::initial_gate_row(&aux, &mut compact));
        for (i, (a, b)) in expanded.iter().zip(compact.iter()).enumerate() {
            assert_eq!(a, b, "initial gate word {i}");
        }
        assert_eq!(&compact[6500..6980], &aux[6500..6980]);
        for i in 0..4 {
            assert_eq!(compact[32276 + i], (-F::new(aux[32264 + i])).value());
        }
    }
}

#[test]
#[ignore = "full PBS trace, all base trees, comparison proofs and terminal stages"]
fn prepared_from_one_job() {
    let empty = || [vec![F::new(0); 1024], vec![F::new(0); 1024]];
    let key = PublicKey::new(vec![empty(); 728 * 16], vec![empty(); 13]).unwrap();
    let pair = Pair::new(std::array::from_fn(|i| i as u64 * 13579)).unwrap();
    let trace = key.stage_trace(&pair);
    let mut rng = StdRng::seed_from_u64(397);
    let start = std::time::Instant::now();
    let job = trace.prepare(7, [3; 32], &mut rng).unwrap();
    eprintln!("committed comparisons in {:?}", start.elapsed());
    assert_eq!(job.registration(), (7, [3; 32]));
    assert!(std::ptr::eq(job.trace(), &trace));
    let roots = job.roots();
    for (i, t) in job.trees().iter().enumerate() {
        let d = &job.descriptors()[i];
        assert_eq!((d.tree, d.slot, d.count), (roots[i], 0, 1));
        assert_eq!(roots[i], path(t, 32767 - i, 7, [3; 32]));
        // At physical index zero, x=1 evaluates the last Boolean entry.
        assert_eq!(t.block(0).unwrap()[0], job.rows()[i][32767]);
        assert!(!roots[..i].contains(&roots[i]));
    }
    let (left, right) = trace.multiplicities(job.coins()).unwrap();
    for (j, raw, off, len, start) in [(1, left, 0, 1534, 32268), (2, right, 21504, 255, 32272)] {
        for k in 0..32768 {
            let expected = if (start..start + 4).contains(&k) {
                let i = len + (k - start);
                (F::new(job.rows()[0][off + i]) - F::new(raw[i])).value()
            } else {
                raw[k]
            };
            assert_eq!(job.rows()[j][k], expected);
        }
    }
    let mut product: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
    assert!(fold::gate_row(
        job.rows()[0],
        &initial_gates(),
        &mut product
    ));
    assert_eq!(job.rows()[3], &*product);
    let branches = job.comparisons();
    assert_eq!(branches.record.starts(), 702);
    assert!(branches.record.commands() <= 4178);
    assert!(branches.record.rate_blocks() <= 482181);
    assert!(branches.record.replies().len() <= 47576);
    use crate::utils::hash::Digest512;
    let digests = |i: usize| Digest512(std::array::from_fn(|j| (i + 11 * j) as u8));
    let packet = Packet {
        blind: std::array::from_fn(digests),
        switch: std::array::from_fn(|i| digests(24 + i)),
        rotation: std::array::from_fn(|i| digests(42 + i)),
        switching: std::array::from_fn(|i| digests(65 + i)),
        plan: std::array::from_fn(|i| digests(100 + i)),
    };
    let (words, acc) = key.evaluate_with_accumulator(&pair);
    let output = ClaimedOutput::new(words).unwrap();
    let mut public = packet.public_frames(&pair, &output, &acc).unwrap();
    let recorded = job.record(&packet).unwrap();
    assert_eq!(
        recorded.rotation_sources(),
        &(std::array::from_fn(|i| i), 0)
    );
    assert_eq!(
        recorded.switching_sources(),
        &(std::array::from_fn(|i| i), 0)
    );
    let stages = recorded.stages();
    assert_eq!(recorded.output(), &output);
    assert_eq!(recorded.prepared().roots(), roots);
    let mut payload = roots.concat();
    payload.extend_from_slice(recorded.prepared().comparisons().record.replies());
    payload.extend_from_slice(stages.record.replies());
    crate::v13::replay::append(&mut public, &payload).unwrap();
    assert_eq!(public, recorded.prefix());
    let (got, roots2) = kernel::open_replay(&public, &public[..39437]).unwrap();
    assert_eq!(roots2, roots);
    assert_eq!(
        crate::v13::replay::read(got)
            .unwrap()
            .flatten()
            .copied()
            .collect::<Vec<_>>(),
        payload
    );
    assert_eq!(
        (stages.rotation.1.len(), stages.switching.1.len()),
        (190, 29)
    );
    assert_eq!(stages.record.starts(), 438);
    assert!(stages.record.commands() <= 2628);
    assert!(stages.record.replies().len() <= 29784);

    // Populate the independent template by traversing messages, without
    // mapping a flat gate index back to a layer or a slot.
    let mut expanded = initial_gates();
    let mut cursor = 0;
    let b = recorded.prepared().comparisons();
    for branch in [&b.rotation, &b.switching] {
        let t = &branch.registered;
        for (i, x) in t.evals.iter().enumerate() {
            let all = [x[0], x[1], x[2], x[3], t.sums[i], t.dens[i], t.invs[i]];
            for (l, r) in [(0, 3), (1, 2), (2, 3), (5, 6), (4, 5)] {
                expanded[cursor].a.constant = all[l];
                expanded[cursor].b.constant = all[r];
                cursor += 1;
            }
        }
        for layer in &branch.layers {
            for x in &layer.children {
                for (l, r) in [(0, 3), (1, 2), (2, 3)] {
                    expanded[cursor].a.constant = x[l];
                    expanded[cursor].b.constant = x[r];
                    cursor += 1;
                }
            }
        }
    }
    assert_eq!(cursor, 1625);
    let l = installed_view(&b.rotation);
    let r = installed_view(&b.switching);
    for bad in [
        fold::installed::Branch {
            sums: &l.sums[..17],
            ..l
        },
        fold::installed::Branch {
            layers: &l.layers[..19],
            ..l
        },
        r,
    ] {
        assert!(fold::installed::build(bad, r).is_none());
    }
    let mut short = crate::v13::gate::LayerProof {
        alpha: [0; 4],
        polys: vec![],
        rho: vec![],
        children: vec![],
        mu: [0; 4],
    };
    // Exercise a missing final child in an otherwise correct branch.
    let mut layers = (0..9)
        .map(|_| crate::v13::gate::LayerProof {
            alpha: [0; 4],
            polys: vec![],
            rho: vec![],
            children: vec![[[0; 4]; 4]; 13],
            mu: [0; 4],
        })
        .collect::<Vec<_>>();
    short.children.resize(12, [[0; 4]; 4]);
    layers.push(short);
    assert!(
        fold::installed::build(
            l,
            fold::installed::Branch {
                layers: &layers,
                ..r
            }
        )
        .is_none()
    );
    let installed = recorded.install().unwrap();
    assert_eq!(installed.recorded().prefix(), public);
    assert_eq!(installed.recorded().prepared().roots(), roots);
    assert_eq!(installed.gates().len(), 1745);
    for (index, (actual, expect)) in installed.gates().iter().zip(&expanded).enumerate() {
        assert_eq!(actual.offset, expect.offset, "product {index}");
        for (x, y) in [(&actual.a, &expect.a), (&actual.b, &expect.b)] {
            assert_eq!(x.constant, y.constant, "factor {index}");
            assert_eq!(x.terms, y.terms, "masks {index}");
        }
    }
    let aux = installed.rows()[0];
    assert!(fold::gate_row(aux, &expanded, &mut product));
    assert_eq!(installed.rows()[3], &*product);
    let f = installed.finish();
    assert_eq!((f.padded, f.cursor, f.gates), (15, 0, 1745));
    assert_eq!([f.aux, f.rotation, f.switching], roots[..3]);
    assert_ne!(f.gate_c, roots[3]);
    assert_eq!(f.gate_c, path(installed.trees()[3], 17283, 7, [3; 32]));
    assert_eq!(
        installed.descriptors().map(|d| (d.tree, d.slot, d.count)),
        [f.aux, f.rotation, f.switching, f.gate_c].map(|tree| (tree, 0, 1))
    );
    for i in 0..3 {
        assert!(std::ptr::eq(
            installed.trees()[i],
            &installed.recorded().prepared().trees()[i]
        ));
    }

    let gate = installed.begin_gate().unwrap();
    assert_eq!(gate.installed().recorded().prefix(), public);
    let [_, br, ks, _] = gate.installed().rows();
    let (left, right) = gate.weights();
    let dot = |row: &Auxiliary, weights: &[[u64; 4]], blind: usize| {
        std::array::from_fn(|k| {
            weights
                .iter()
                .enumerate()
                .fold(
                    F::new(row[weights.len() + k]) + F::new(row[blind + k]),
                    |acc, (i, w)| acc + F::new(row[i]) * F::new(w[k]),
                )
                .value()
        })
    };
    assert_eq!(gate.claims(), [dot(br, left, 32268), dot(ks, right, 32272)]);
    let mut domain = vec![1];
    domain.extend(7u64.to_le_bytes());
    domain.extend([3; 32]);
    domain.push(1);
    let digest = |input: &[u8]| hash(&[domain.as_slice(), input].concat());

    // Independent framing of the registered parent and its detached child.
    let mut key = public.clone();
    let tag = b"HasteBoots AuxZkBatch finish v1";
    key.push(1);
    key.extend((tag.len() as u64).to_le_bytes());
    key.extend(tag);
    key.extend(261u64.to_le_bytes());
    key.extend([15, 0, 251]);
    key.extend(1745u16.to_le_bytes());
    for root in [f.aux, f.rotation, f.switching, f.gate_c] {
        key.extend(root);
    }
    key.extend(include_bytes!("../../ask.bin"));
    let mut child = include_bytes!("../../child.bin").to_vec();
    child.extend(digest(&key));
    child.extend(include_bytes!("../../identity.bin"));
    child.extend(include_bytes!("../../receipt.bin"));
    child.extend(digest(b"HasteBoots consumed field bytes v1"));
    assert_eq!(child.len(), 1716);
    let label = b"HasteBoots AuxZkBatch mult tilde claims v1";
    child.push(1);
    child.extend((label.len() as u64).to_le_bytes());
    child.extend(label);
    child.extend(66u64.to_le_bytes());
    for cell in gate.claims() {
        child.push(4);
        for w in cell {
            child.extend(w.to_le_bytes());
        }
    }
    assert_eq!(child.len(), 1841);
    use crate::v13::{
        kernel::{Collector, PhaseMachine, PhaseQuery, ReplayStep},
        replay,
    };
    let draw = |child: Vec<u8>, tag: &[u8], expected: [u64; 4], trials: &mut usize| {
        let mut requests = replay::scalar_request(child.clone(), tag, 9).unwrap();
        let mut reader = replay::scalar_replay(child, tag.to_vec(), 9).unwrap();
        while let Some((pending, q)) = requests.next() {
            let bytes = match q {
                PhaseQuery::Start(_) => Vec::new(),
                PhaseQuery::Read(msg, offset, n) => {
                    if n == 8 {
                        *trials += 1;
                    }
                    let mut state = Shake256::default();
                    state.update(&domain);
                    state.update(&msg);
                    let mut bytes = vec![0; offset + n];
                    state.finalize_xof().read(&mut bytes);
                    bytes.split_off(offset)
                }
                PhaseQuery::Hash(_) => panic!("unexpected hash"),
            };
            let ReplayStep::Need(next, n) = reader.step() else {
                panic!("early end")
            };
            assert_eq!(n, bytes.len());
            requests = pending.resume(&bytes);
            reader = next.resume(bytes);
        }
        let ReplayStep::Done(Some(value)) = reader.step() else {
            panic!("missing scalar")
        };
        assert_eq!(value.words, expected);
        value.input
    };
    let mut trials = 0;
    child = draw(
        child,
        b"AuxZkBatch gamma_lin v1",
        gate.linear(),
        &mut trials,
    );
    assert_eq!(gate.trials(), trials);
    assert!((4..=9).contains(&trials));
    assert_eq!(child.len(), 3183);
    assert_eq!(gate.transcript(), child);
    check_gate_ledger(&gate);
    let gate_start = child.clone();
    let linear_trials = trials;

    let mut table: Box<fold::GateTable> = vec![[[u64::MAX; 4]; 4]; 2048]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let y = gate.y();
    let proof = gate.prove(&mut table).unwrap();
    let body = proof.proof();
    let (r, rho, z) = proof.challenges();
    assert_eq!(body.y, y);
    let frame = |input: &mut Vec<u8>, tag: &[u8], j: Option<u8>, values: &[[u64; 4]]| {
        input.push(1);
        input.extend((tag.len() as u64).to_le_bytes());
        input.extend(tag);
        input.extend(((33 * values.len() + j.is_some() as usize) as u64).to_le_bytes());
        input.extend(j);
        for v in values {
            input.push(4);
            for c in v {
                input.extend(c.to_le_bytes());
            }
        }
    };
    frame(&mut child, b"AuxZkBatch y_lin_gate v1", None, &[body.y]);
    for &point in r {
        child = draw(child, b"AuxZkBatch gate zerocheck r", point, &mut trials);
    }
    child = draw(child, b"AuxZkBatch gate zerocheck rho", *rho, &mut trials);
    assert_ne!(*rho, [0; 4]);
    for (j, poly) in body.polys.iter().enumerate() {
        frame(
            &mut child,
            b"AuxZkBatch gate sc poly v1",
            Some(j as u8),
            poly,
        );
        child = draw(child, b"AuxZkBatch gate sc z", z[j], &mut trials);
    }
    frame(&mut child, b"AuxZkBatch gate terminal v1", None, &body.sent);
    assert_eq!(child.len(), 36269);
    let mut gate_oracle = Shake256::default();
    gate_oracle.update(&domain);
    let replay_gate = |g: &crate::v13::body::Gate| {
        kernel::whir_gate(
            &gate_oracle,
            &crate::v13::gate::Arithmetic,
            include_bytes!("../../scalar.bin"),
            gate_start.clone(),
            g,
        )
    };
    let received = replay_gate(body).unwrap();
    assert_eq!(received.checked.post, child);
    assert_eq!(received.r, *r);
    assert_eq!(received.rho, *rho);
    assert_eq!(received.checked.alphas, *z);
    assert_eq!(
        received.seeds + received.checked.trials + linear_trials,
        trials
    );
    assert_eq!(
        received.initial,
        fold::gate_add(
            body.polys[0][0],
            fold::gate_next(&body.polys[0], [1, 0, 0, 0])
        )
    );
    assert_eq!(
        received.checked.claim,
        fold::gate_next(&body.polys[10], z[10])
    );
    let mut tampered = crate::v13::body::Gate {
        y: body.y,
        polys: body.polys,
        sent: body.sent,
    };
    for i in 0..11 {
        tampered.polys[i][1][2] ^= 1;
        assert!(replay_gate(&tampered).is_none());
        tampered.polys[i][1][2] ^= 1;
    }
    // The terminal message only changes the next transcript at this
    // point. The public matrix binds its values later.
    tampered.sent[1][0] ^= 1;
    let altered = replay_gate(&tampered).unwrap();
    assert_ne!(altered.checked.post, child);
    assert_eq!(altered.checked.claim, received.checked.claim);
    child = draw(
        child,
        b"AuxZkBatch root fold gamma v1",
        proof.root(),
        &mut trials,
    );
    assert_eq!(child.len(), 37623);
    assert_eq!(proof.transcript(), child);
    assert_eq!(proof.trials(), trials);
    assert!((100..=225).contains(&trials));
    check_gate_rounds(&proof);
    check_aux_gkr(&proof);
    check_terminal(&proof);
    check_stage_masks(&proof);
    check_lifts(&proof);
    check_auxiliary(&proof);
    assert_eq!(proof.multiplicity_column().unwrap().len(), 1921);
    {
        use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
        let v = proof.pbs_coefficient().unwrap();
        assert_eq!(
            K::from_base_fn(|i| F::new(v[i])),
            pbs_direct(proof.linear(), &proof.installed().ledger_angles())
        );
    }
    let big = || -> Box<[[u64; 4]; 32768]> {
        vec![[u64::MAX; 4]; 32768]
            .into_boxed_slice()
            .try_into()
            .unwrap()
    };
    let (mut aux_out, mut gate_out) = (big(), big());
    // Independent reference values for the verifier's three public
    // constants. Recover the first from the honest ledger equation.
    let expected_constants = {
        let row = proof.installed().rows()[0];
        let first = proof
            .auxiliary_column()
            .unwrap()
            .into_iter()
            .fold(proof.proof().y, |acc, (i, w)| {
                fold::gate_add(acc, fold::gate_scale(w, row[i]))
            });
        // fold_columns installs the independent auxiliary blind after
        // folding the sparse terms, with coefficient one.
        let first = fold::gate_add(first, row[32264..32268].try_into().unwrap());
        let mut a = [0; 4];
        let mut b = [0; 4];
        for (gate, &w) in proof
            .installed()
            .gates()
            .iter()
            .zip(proof.terminal_weights())
        {
            a = crate::v13::veil::gate_product(w, gate.a.constant, a);
            b = crate::v13::veil::gate_product(w, gate.b.constant, b);
        }
        assert_eq!(
            fold::factor_constants(proof.installed().gates(), proof.terminal_weights()),
            Some((a, b))
        );
        [fold::gate_difference([0; 4], first), a, b]
    };
    let (mut ca, mut cg) = (big(), big());
    let checked = fold::response_columns(
        proof.installed().gates(),
        &proof.challenges().2,
        proof.root(),
        expected_constants[0],
        proof.auxiliary_column().unwrap(),
        proof.gate_column().to_vec(),
        &mut ca,
        &mut cg,
    )
    .unwrap();
    assert_eq!(checked, expected_constants);
    {
        let [aux, _, _, gate] = proof.installed().rows();
        let aux_terms = proof.auxiliary_column().unwrap();
        let gate_terms = proof.gate_column().to_vec();
        let (c, a, g) =
            fold::ledger::retained_constant(aux, gate, aux_terms.clone(), gate_terms.clone())
                .unwrap();
        assert_eq!(c, expected_constants[0]);
        assert_eq!(a, aux_terms);
        assert_eq!(g, gate_terms);
        let out_of_bounds = || vec![(32768, [1, 0, 0, 0])];
        assert!(fold::ledger::retained_constant(aux, gate, out_of_bounds(), Vec::new()).is_none());
        assert!(fold::ledger::retained_constant(aux, gate, Vec::new(), out_of_bounds()).is_none());
    }
    {
        // This pass isolates both public columns and the two factor
        // constants. Test the independent indexed ledger separately.
        let (br, ks) = proof.lookup_weights();
        let (mut ua, mut ug) = (big(), big());
        let src = proof.installed().public_circuit(br, ks, &[]).unwrap();
        // Only lin, z and the folding challenge are inputs to the
        // builder. Leave the later receipt and counters empty.
        let (r, rho, z) = *proof.challenges();
        let data = kernel::WhirBatch {
            post: Vec::new(),
            lin: proof.linear(),
            fold: proof.root(),
            beta: [0; 4],
            r,
            rho,
            z,
            initial: [0; 4],
            terminal: [0; 4],
            trials: 0,
        };
        let c = kernel::WhirColumns::columns(&src, &data, &mut ua, &mut ug).unwrap();
        assert_eq!(c, [[0; 4], checked[1], checked[2]]);
        assert_eq!(&ua[..], &ca[..]);
        assert_eq!(&ug[..], &cg[..]);
        let [aux, _, _, gate] = proof.installed().rows();
        let retained = fold::ledger::RetainedCircuit {
            circuit: src,
            aux,
            gate,
        };
        ua.fill([u64::MAX; 4]);
        ug.fill([u64::MAX; 4]);
        let now = std::time::Instant::now();
        let actual = kernel::WhirColumns::columns(&retained, &data, &mut ua, &mut ug).unwrap();
        eprintln!(
            "Reconstructed verifier columns from retained rows in {:?}",
            now.elapsed()
        );
        assert_eq!(actual, checked);
        assert_eq!(&ua[..], &ca[..]);
        assert_eq!(&ug[..], &cg[..]);
        let cached = fold::ledger::ledger_at(data.lin, &retained).unwrap();
        let gates = retained.circuit.gates;
        for i in 0..4 {
            let mut changed = data.lin;
            changed[i] ^= 1;
            assert!(
                fold::ledger::cached_columns(
                    changed, &data.z, data.fold, gates, &cached, &mut ua, &mut ug,
                )
                .is_none()
            );
        }
        ua.fill([u64::MAX; 4]);
        ug.fill([u64::MAX; 4]);
        let now = std::time::Instant::now();
        let cached_at = fold::ledger::cached_columns(
            data.lin, &data.z, data.fold, gates, &cached, &mut ua, &mut ug,
        )
        .unwrap();
        eprintln!(
            "Cached verifier columns in {:?}, {} auxiliary and {} product coefficients",
            now.elapsed(),
            cached.aux.len(),
            cached.gate.len()
        );
        assert_eq!(cached_at, checked);
        assert_eq!(&ua[..], &ca[..]);
        assert_eq!(&ug[..], &cg[..]);
        // Both later challenges still select the candidate's columns.
        let mut another = data;
        another.z[3][2] ^= 1;
        another.fold[1] ^= 1;
        let changed = fold::ledger::cached_columns(
            another.lin,
            &another.z,
            another.fold,
            gates,
            &cached,
            &mut ua,
            &mut ug,
        );
        let (mut va, mut vg) = (big(), big());
        let fresh = kernel::WhirColumns::columns(&retained, &another, &mut va, &mut vg);
        assert!(fresh.is_some());
        assert_eq!(changed, fresh);
        assert_eq!(&ua[..], &va[..]);
        assert_eq!(&ug[..], &vg[..]);
    }
    let draws = [proof.linear(), proof.root()];
    let opened = proof
        .open(crate::v13::gate::Matrix {
            aux_out: &mut aux_out,
            gate_out: &mut gate_out,
        })
        .unwrap();
    let stage = opened.stage();
    assert_eq!(stage.batching[..2], draws);
    check_cross(&opened);
    frame(
        &mut child,
        b"AuxZkBatch cross evals v1",
        Some(12),
        &stage.cross,
    );
    child = draw(
        child,
        b"AuxZkBatch stage beta v1",
        stage.batching[2],
        &mut trials,
    );
    assert_eq!(child.len(), 39406);
    assert_eq!(stage.post, child);
    assert_eq!(stage.trials, trials);
    assert!((104..=234).contains(&trials));
    let expected_mult = stage.claims;
    let expected_beta_post = stage.post.clone();
    let expected_draws = stage.batching;
    let expected_points = stage.challenges;
    let expected_trials = stage.trials;
    struct Saved {
        a: Box<[[u64; 4]; 32768]>,
        g: Box<[[u64; 4]; 32768]>,
        c: [[u64; 4]; 3],
    }
    impl kernel::WhirColumns for Saved {
        fn columns(
            &self,
            _: &kernel::WhirBatch,
            a: &mut [[u64; 4]; 32768],
            g: &mut [[u64; 4]; 32768],
        ) -> Option<[[u64; 4]; 3]> {
            a.copy_from_slice(self.a.as_slice());
            g.copy_from_slice(self.g.as_slice());
            Some(self.c)
        }
    }
    let mut saved = Saved {
        a: ca,
        g: cg,
        c: checked,
    };
    let (a, g) = opened.folded();
    assert_eq!(saved.a.as_slice(), a);
    assert_eq!(saved.g.as_slice(), g);
    let (l, r) = opened.lookup_weights();
    let (short_br, short_ks) = (*l, *r);
    let committed = check_batched(opened);
    let batch = committed.batch();
    let field = |cell: &[u64; 4], data: &mut Vec<u8>| {
        data.push(4);
        for word in cell {
            data.extend(word.to_le_bytes());
        }
    };
    let mut payload = kernel::base_header().1.to_vec();
    for _ in 0..2 {
        payload.push(4);
        for root in [f.aux, f.rotation, f.switching, f.gate_c] {
            payload.extend(root);
        }
    }
    payload.extend([4, 0, 0, 0, 0, 4, 1, 1, 1, 1, 4]);
    for claim in batch.row_claims() {
        field(claim, &mut payload);
    }
    assert_eq!(payload.len(), 721);
    let mask_root = committed.mask_tree().root();
    let mut hidden = committed.mask_tree().root().to_vec();
    field(&batch.mask_claim(), &mut hidden);
    assert_eq!(hidden.len(), 97);
    for (label, data) in [
        (b"WHIR shared multi-root instance v2".as_slice(), payload),
        (b"WHIR shared ZK mask v1".as_slice(), hidden),
    ] {
        child.push(1);
        child.extend((label.len() as u64).to_le_bytes());
        child.extend(label);
        child.extend((data.len() as u64).to_le_bytes());
        child.extend(data);
    }
    assert_eq!(child.len(), 40314);
    let shared = committed.sample_eta().unwrap();
    child = draw(
        child,
        b"WHIR shared multi-root eta v1",
        shared.eta(),
        &mut trials,
    );
    assert_eq!(child.len(), 41668);
    let stage = shared.committed().batch().stage();
    assert_eq!(child, stage.post);
    assert_eq!(trials, stage.trials);
    assert!((108..=243).contains(&trials));
    let mixed = shared.mix().unwrap();
    let batch = mixed.shared().committed().batch();
    let rows = batch.installed().rows();
    let coins = batch.installed().recorded().prepared().coins();
    let ext = |x: &[u64; 4]| {
        use algebra::{AbstractExtensionField, GoldilocksExtension4};
        GoldilocksExtension4::from_base_fn(|j| F::new(x[j]))
    };
    let verify_eta = mixed.shared().eta();
    let eta = ext(&verify_eta);
    let mut dot = ext(&[0; 4]);
    for (i, cell) in mixed.polynomial().iter().enumerate() {
        let expected = rows
            .iter()
            .rev()
            .fold(ext(&coins.final_mask(i).unwrap()), |acc, row| {
                eta * acc + ext(&[row[i], 0, 0, 0])
            });
        assert_eq!(ext(cell), expected, "mixed coefficient {i}");
        dot += expected * ext(&batch.weights()[i]);
    }
    assert_eq!(ext(&mixed.sigma()), dot);
    let mut coeff: Vec<_> = mixed.polynomial().iter().map(ext).collect();
    let mut weights: Vec<_> = batch.weights().iter().map(ext).collect();
    let mut deferred_weights: Box<[[u64; 4]; 32768]> = batch
        .weights()
        .to_vec()
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let coeff_ptr = mixed.polynomial().as_ptr();
    let weight_ptr = batch.weights().as_ptr();
    let mut verifier_oracle = Shake256::default();
    verifier_oracle.update(&domain);
    let math = crate::v13::gate::Arithmetic;
    let descriptor = include_bytes!("../../scalar.bin");
    let initial = (child.clone(), trials, mixed.sigma());
    let folded = mixed.first_fold().unwrap();
    let read = kernel::whir_checks(
        &verifier_oracle,
        &math,
        descriptor,
        0,
        folded.checks(),
        initial.0.clone(),
        initial.2,
    )
    .unwrap();
    assert_eq!(read.post, folded.transcript());
    assert_eq!(&read.alphas, folded.points());
    assert_eq!(read.claim, folded.claim());
    assert_eq!(read.trials + initial.1, folded.trials());
    for (j, (poly, &point)) in folded.checks().iter().zip(folded.points()).enumerate() {
        // Compute all three coefficients independently of the running claim.
        let mut expected = [ext(&[0; 4]); 3];
        for (c, w) in coeff.chunks_exact(2).zip(weights.chunks_exact(2)) {
            let (a, b) = (c[1] - c[0], w[1] - w[0]);
            expected[0] += c[0] * w[0];
            expected[1] += a * w[0] + b * c[0];
            expected[2] += a * b;
        }
        assert_eq!(poly.map(|c| ext(&c)), expected);
        let mut data = vec![0, j as u8];
        for c in poly {
            field(c, &mut data);
        }
        let label = b"WHIR sumcheck poly v1";
        child.push(1);
        child.extend((label.len() as u64).to_le_bytes());
        child.extend(label);
        child.extend((data.len() as u64).to_le_bytes());
        child.extend(data);
        child = draw(child, b"WHIR sumcheck alpha v1", point, &mut trials);
        let z = ext(&point);
        for row in [&mut coeff, &mut weights] {
            for i in 0..row.len() / 2 {
                row[i] = row[2 * i] + z * (row[2 * i + 1] - row[2 * i]);
            }
            row.truncate(row.len() / 2);
        }
    }
    assert_eq!(child.len(), 44626);
    assert_eq!(child, folded.transcript());
    assert_eq!(trials, folded.trials());
    assert!((116..=261).contains(&trials));
    let (c, w) = folded.folded();
    assert_eq!((c.as_ptr(), w.as_ptr()), (coeff_ptr, weight_ptr));
    assert_eq!(c.iter().map(ext).collect::<Vec<_>>(), coeff);
    assert_eq!(w.iter().map(ext).collect::<Vec<_>>(), weights);
    let value = coeff
        .iter()
        .zip(&weights)
        .fold(ext(&[0; 4]), |acc, (&a, &b)| acc + a * b);
    assert_eq!(ext(&folded.claim()), value);
    let before = (child.clone(), trials);
    let checks = *folded.checks();
    let root = folded.commit();
    assert_eq!(root.folded().transcript(), child);
    check_extension(root.tree(), &domain, 1, &coeff);
    let digest = root.tree().root();
    let label = b"WHIR round root v1";
    child.push(1);
    child.extend((label.len() as u64).to_le_bytes());
    child.extend(label);
    child.extend(65u64.to_le_bytes());
    child.push(1);
    child.extend(digest);
    let evaluated = root.evaluate().unwrap();
    assert_eq!(evaluated.tree().root(), digest);
    child = draw(child, b"WHIR ood point v1", evaluated.point(), &mut trials);
    let (c, w) = evaluated.folded();
    assert_eq!((c.as_ptr(), w.as_ptr()), (coeff_ptr, weight_ptr));
    assert_eq!(c.iter().map(ext).collect::<Vec<_>>(), coeff);
    assert_eq!(w.iter().map(ext).collect::<Vec<_>>(), weights);
    // Direct Boolean basis dot product, independent of the folding order.
    let one = ext(&[1, 0, 0, 0]);
    let mut point = ext(&evaluated.point());
    let mut basis = vec![one];
    for _ in 0..13 {
        let len = basis.len();
        for i in 0..len {
            let t = basis[i] * point;
            basis.push(t);
            basis[i] -= t;
        }
        point *= point;
    }
    let want = coeff
        .iter()
        .zip(&basis)
        .fold(ext(&[0; 4]), |acc, (&x, &v)| acc + x * v);
    assert_eq!(ext(&evaluated.value()), want);
    frame(
        &mut child,
        b"WHIR ood eval v1",
        Some(1),
        &[evaluated.value()],
    );
    assert_eq!(child.len(), 46123);
    assert_eq!(child, evaluated.transcript());
    assert_eq!(trials, evaluated.trials());
    assert!((120..=270).contains(&trials));
    let (z, ood) = (evaluated.point(), evaluated.value());
    let mined = evaluated.mine().unwrap();
    let seed = challenge_bytes(&mut child, &domain, b"WHIR PoW seed v1", 32);
    assert_eq!(seed, mined.seed());
    assert_eq!(child, mined.transcript());
    assert_eq!(child.len(), 46229);
    assert!(mined.nonce() < 267 * (1 << 18));
    let mut pow = [domain.as_slice(), b"WHIR-POW-v2", &seed, &[0; 8]].concat();
    for id in 0..=mined.nonce() {
        pow[85..].copy_from_slice(&id.to_le_bytes());
        let d = hash(&pow);
        assert_eq!(d[0] == 0 && d[1] == 0 && d[2] < 64, id == mined.nonce());
    }
    let nonce = mined.nonce();
    let expected = positions(&mut child, &domain, nonce, 15, 106);
    let reply = mined.draw().unwrap();
    assert_eq!(reply.ordered().as_slice(), expected);
    let mut responses = [Vec::new(), Vec::new(), Vec::new()];
    for (i, &pos) in expected.iter().enumerate() {
        let (x, y) = reply.response(i).unwrap();
        let mut point = domain_point(pos, 15);
        assert_eq!(x, point.value());
        let mut v = coeff.clone();
        while v.len() > 1 {
            for j in 0..v.len() / 2 {
                v[j] = v[2 * j] + (v[2 * j + 1] - v[2 * j]) * point;
            }
            point *= point;
            v.truncate(v.len() / 2);
        }
        assert_eq!(ext(&y), v[0]);
        responses[0].push(v[0]);
    }
    assert!(reply.response(expected.len()).is_none());
    child = draw(child, b"WHIR shift gamma v1", reply.gamma(), &mut trials);
    assert_eq!(child, reply.transcript());
    assert_eq!(trials, reply.trials());
    assert!((124..=279).contains(&trials));
    assert_eq!(
        child.len(),
        48529
            + bincode::encode_to_vec(nonce, bincode::config::standard())
                .unwrap()
                .len()
    );
    check_exchange::<2, 848, 106>(
        &verifier_oracle,
        before.0,
        1,
        &crate::v13::body::Stage {
            checks,
            next_root: digest,
            ood,
            nonce,
        },
        15,
        z,
        &expected,
        reply.gamma(),
        trials - before.1,
        &child,
    );
    let gamma = ext(&reply.gamma());
    let mut power = gamma;
    for (w, v) in weights.iter_mut().zip(basis) {
        *w += gamma * v;
    }
    for &pos in &expected {
        power *= gamma;
        let mut point = domain_point(pos, 15);
        let mut powers = Vec::new();
        for _ in 0..13 {
            powers.push(point);
            point *= point;
        }
        let mut weights_at_point = vec![F::new(1)];
        for z in powers.into_iter().rev() {
            weights_at_point = weights_at_point
                .into_iter()
                .flat_map(|v| [v * (F::new(1) - z), v * z])
                .collect();
        }
        for (w, v) in weights.iter_mut().zip(weights_at_point) {
            *w += power * v;
        }
    }
    let shifted = reply.shift().unwrap();
    assert_eq!(shifted.transcript(), child);
    let (c, w) = shifted.folded();
    assert_eq!((c.as_ptr(), w.as_ptr()), (coeff_ptr, weight_ptr));
    assert_eq!(c.iter().map(ext).collect::<Vec<_>>(), coeff);
    assert_eq!(w.iter().map(ext).collect::<Vec<_>>(), weights);
    let sigma = coeff
        .iter()
        .zip(&weights)
        .fold(ext(&[0; 4]), |acc, (&a, &b)| acc + a * b);
    assert_eq!(ext(&shifted.claim()), sigma);
    let rounds = shifted.remaining_shifts().unwrap();
    let second = rounds.second();
    let third = rounds.third();
    assert_eq!(second.stage.next_root, second.tree.root());
    assert_eq!(third.stage.next_root, third.tree.root());
    let mut encoded = bincode::encode_to_vec(nonce, bincode::config::standard())
        .unwrap()
        .len();
    let mut verifier_starts = Vec::new();
    for (round, stage, alphas, z, ordered, gamma, bits) in [
        (
            1u8,
            &second.stage,
            second.alphas,
            second.point,
            second.ordered.as_slice(),
            second.gamma,
            13,
        ),
        (
            2u8,
            &third.stage,
            third.alphas,
            third.point,
            third.ordered.as_slice(),
            third.gamma,
            12,
        ),
    ] {
        let claim = coeff
            .iter()
            .zip(&weights)
            .fold(ext(&[0; 4]), |s, (&a, &b)| s + a * b);
        let value = {
            use algebra::AbstractExtensionField;
            std::array::from_fn(|j| claim.as_base_slice()[j].value())
        };
        let read = kernel::whir_checks(
            &verifier_oracle,
            &math,
            descriptor,
            round,
            &stage.checks,
            child.clone(),
            value,
        )
        .unwrap();
        verifier_starts.push((child.clone(), value));
        let before_checks = trials;
        for (j, (poly, alpha)) in stage.checks.iter().zip(alphas).enumerate() {
            let mut expected = [ext(&[0; 4]); 3];
            for (c, w) in coeff.chunks_exact(2).zip(weights.chunks_exact(2)) {
                let (a, b) = (c[1] - c[0], w[1] - w[0]);
                expected[0] += c[0] * w[0];
                expected[1] += a * w[0] + b * c[0];
                expected[2] += a * b;
            }
            assert_eq!(poly.map(|c| ext(&c)), expected);
            let mut data = vec![round, j as u8];
            for c in poly {
                field(c, &mut data);
            }
            let label = b"WHIR sumcheck poly v1";
            child.push(1);
            child.extend((label.len() as u64).to_le_bytes());
            child.extend(label);
            child.extend((data.len() as u64).to_le_bytes());
            child.extend(data);
            child = draw(child, b"WHIR sumcheck alpha v1", alpha, &mut trials);
            let a = ext(&alpha);
            for v in [&mut coeff, &mut weights] {
                for i in 0..v.len() / 2 {
                    v[i] = v[2 * i] * (one - a) + v[2 * i + 1] * a;
                }
                v.truncate(v.len() / 2);
            }
        }
        let before = (child.clone(), trials);
        assert_eq!(read.post, child);
        assert_eq!(read.alphas, alphas);
        assert_eq!(read.trials + before_checks, trials);
        assert_eq!(
            ext(&read.claim),
            coeff
                .iter()
                .zip(&weights)
                .fold(ext(&[0; 4]), |s, (&a, &b)| s + a * b)
        );
        let dest = round + 1;
        if round == 1 {
            check_extension(&second.tree, &domain, 2, &coeff);
        } else {
            check_extension(&third.tree, &domain, 3, &coeff);
        }
        let label = b"WHIR round root v1";
        child.push(1);
        child.extend((label.len() as u64).to_le_bytes());
        child.extend(label);
        child.extend(65u64.to_le_bytes());
        child.push(dest);
        child.extend(stage.next_root);
        child = draw(child, b"WHIR ood point v1", z, &mut trials);
        frame(&mut child, b"WHIR ood eval v1", Some(dest), &[stage.ood]);
        let seed = challenge_bytes(&mut child, &domain, b"WHIR PoW seed v1", 32);
        let mut pow = [domain.as_slice(), b"WHIR-POW-v2", &seed, &[0; 8]].concat();
        assert!(stage.nonce < 267 * (1 << 18));
        for id in 0..=stage.nonce {
            pow[85..].copy_from_slice(&id.to_le_bytes());
            let digest = hash(&pow);
            assert_eq!(
                digest[0] == 0 && digest[1] == 0 && digest[2] < 64,
                id == stage.nonce
            );
        }
        assert_eq!(
            ordered,
            positions(&mut child, &domain, stage.nonce, bits, ordered.len())
        );
        encoded += bincode::encode_to_vec(stage.nonce, bincode::config::standard())
            .unwrap()
            .len();
        child = draw(child, b"WHIR shift gamma v1", gamma, &mut trials);
        if round == 1 {
            check_exchange::<3, 624, 78>(
                &verifier_oracle,
                before.0,
                dest,
                stage,
                13,
                z,
                ordered,
                gamma,
                trials - before.1,
                &child,
            );
        } else {
            check_exchange::<3, 376, 47>(
                &verifier_oracle,
                before.0,
                dest,
                stage,
                12,
                z,
                ordered,
                gamma,
                trials - before.1,
                &child,
            );
        }
        assert_eq!(
            child.len(),
            encoded + if round == 1 { 56645 } else { 64513 }
        );
        let mut power = one;
        for (index, mut point) in std::iter::once(ext(&z))
            .chain(
                ordered
                    .iter()
                    .map(|&i| ext(&[domain_point(i, bits as u32).value(), 0, 0, 0])),
            )
            .enumerate()
        {
            let mut basis = vec![one];
            while basis.len() < coeff.len() {
                for j in 0..basis.len() {
                    let v = basis[j] * point;
                    basis.push(v);
                    basis[j] -= v;
                }
                point *= point;
            }
            let y = coeff
                .iter()
                .zip(&basis)
                .fold(ext(&[0; 4]), |acc, (&a, &b)| acc + a * b);
            if index == 0 {
                assert_eq!(ext(&stage.ood), y);
            } else {
                responses[round as usize].push(y);
            }
            power *= ext(&gamma);
            for (w, v) in weights.iter_mut().zip(basis) {
                *w += power * v;
            }
        }
    }
    assert_eq!(child, rounds.transcript());
    assert_eq!(trials, rounds.trials());
    assert!((164..=369).contains(&trials));
    let (c, w) = rounds.folded();
    assert_eq!((c.as_ptr(), w.as_ptr()), (coeff_ptr, weight_ptr));
    assert_eq!(coeff.len(), 128);
    assert_eq!(c.iter().map(ext).collect::<Vec<_>>(), coeff);
    assert_eq!(w.iter().map(ext).collect::<Vec<_>>(), weights);
    let sigma = coeff
        .iter()
        .zip(&weights)
        .fold(ext(&[0; 4]), |acc, (&a, &b)| acc + a * b);
    assert_eq!(ext(&rounds.claim()), sigma);
    let first_indices = expected;
    let (second_indices, third_indices) = (second.ordered, third.ordered);
    let (second_root, third_root) = (second.tree.root(), third.tree.root());
    let final_start = child.clone();
    let final_claim = rounds.claim();
    let finished = rounds.finish().unwrap();
    let (poly, alpha) = finished.terminal();
    let mut expected = [ext(&[0; 4]); 3];
    for (c, w) in coeff.chunks_exact(2).zip(weights.chunks_exact(2)) {
        let (a, b) = (c[1] - c[0], w[1] - w[0]);
        expected[0] += c[0] * w[0];
        expected[1] += a * w[0] + b * c[0];
        expected[2] += a * b;
    }
    assert_eq!(poly.map(|c| ext(&c)), expected);
    assert_eq!(
        expected[0] + expected.iter().copied().fold(ext(&[0; 4]), |x, y| x + y),
        sigma
    );
    let read = kernel::whir_checks(
        &verifier_oracle,
        &math,
        descriptor,
        3,
        &[*poly],
        child.clone(),
        final_claim,
    )
    .unwrap();
    assert_eq!(read.alphas, [alpha]);
    assert_eq!(read.claim, finished.claim());
    assert_eq!(read.trials + trials, finished.trials());
    assert_eq!(read.post, finished.transcript()[..read.post.len()]);
    let label = b"WHIR sumcheck poly v1";
    child.push(1);
    child.extend((label.len() as u64).to_le_bytes());
    child.extend(label);
    child.extend(101u64.to_le_bytes());
    child.extend([3, 0]);
    for c in poly {
        field(c, &mut child);
    }
    child = draw(child, b"WHIR sumcheck alpha v1", alpha, &mut trials);
    let a = ext(&alpha);
    for v in [&mut coeff, &mut weights] {
        for i in 0..64 {
            v[i] = v[2 * i] * (one - a) + v[2 * i + 1] * a;
        }
        v.truncate(64);
    }
    let (c, w) = finished.folded();
    assert_eq!((c.as_ptr(), w.as_ptr()), (coeff_ptr, weight_ptr));
    assert_eq!(c.iter().map(ext).collect::<Vec<_>>(), coeff);
    assert_eq!(w.iter().map(ext).collect::<Vec<_>>(), weights);
    let sigma = coeff
        .iter()
        .zip(&weights)
        .fold(ext(&[0; 4]), |acc, (&a, &b)| acc + a * b);
    assert_eq!(expected[0] + a * (expected[1] + a * expected[2]), sigma);
    assert_eq!(ext(&finished.claim()), sigma);
    frame(&mut child, b"WHIR final poly v1", Some(64), c);
    let before_final = child.clone();
    let seed = challenge_bytes(&mut child, &domain, b"WHIR PoW seed v1", 32);
    let mut pow = [domain.as_slice(), b"WHIR-POW-v2", &seed, &[0; 8]].concat();
    let nonce = finished.nonce();
    assert!(nonce < 267 * (1 << 18));
    for id in 0..=nonce {
        pow[85..].copy_from_slice(&id.to_le_bytes());
        let digest = hash(&pow);
        assert_eq!(
            digest[0] == 0 && digest[1] == 0 && digest[2] < 64,
            id == nonce
        );
    }
    assert_eq!(
        finished.ordered().as_slice(),
        positions(&mut child, &domain, nonce, 13, 34)
    );
    encoded += bincode::encode_to_vec(nonce, bincode::config::standard())
        .unwrap()
        .len();
    assert_eq!(child.len(), 68636 + encoded);
    assert_eq!(child, finished.transcript());
    let (post, ids) =
        kernel::whir_draw::<_, 272, 34>(&verifier_oracle, before_final, nonce, 8191).unwrap();
    assert_eq!(child, post);
    assert_eq!(finished.ordered(), &ids);
    let ids_for_comparison = ids;
    assert_eq!(trials, finished.trials());
    assert!((168..=378).contains(&trials));
    let (mut base, a, b, c) = finished.openings();
    let mut hasher = Shake256::default();
    hasher.update(&domain);
    let roots = [f.aux, f.rotation, f.switching, f.gate_c];
    let mut ids = first_indices.to_vec();
    ids.sort_unstable();
    ids.dedup();
    let valid = |proof: &crate::v13::body::Base| {
        kernel::whir_base(&hasher, &roots, &mask_root, &ids, proof)
    };
    assert!(valid(&base));
    for row in 0..4 {
        base.rows[row][0][3] ^= 1;
        assert!(!valid(&base));
        base.rows[row][0][3] ^= 1;
        let item = base.rows[row].pop().unwrap();
        assert!(!valid(&base));
        base.rows[row].push(item);
    }
    base.masks[0][15] ^= 1;
    assert!(!valid(&base));
    base.masks[0][15] ^= 1;
    base.paths.push(Vec::new());
    assert!(!valid(&base));
    base.paths.pop();
    assert!(valid(&base));
    assert_eq!(base.paths.len(), 4);
    for (j, root) in [f.aux, f.rotation, f.switching, f.gate_c]
        .into_iter()
        .enumerate()
    {
        check_opened(
            &domain,
            &first_indices,
            15,
            &base.rows[j],
            &base.paths[j],
            root,
            raw_leaf,
        );
    }
    check_opened(
        &domain,
        &first_indices,
        15,
        &base.masks,
        &base.mask_path,
        mask_root,
        raw_leaf,
    );
    opened_extension(&domain, &second_indices, 13, 1, &a, digest);
    opened_extension(&domain, &third_indices, 12, 2, &b, second_root);
    opened_extension(&domain, finished.ordered(), 13, 3, &c, third_root);
    use crate::v13::body::{Body, Fields};
    let saved_terminal = *poly;
    let saved_poly = finished.folded().0.to_vec();
    let terminal_weights: [[u64; 4]; 64] = finished.folded().1.try_into().unwrap();
    let mut request = finished.into_request().unwrap();
    // Reproduce the registered decoder from an independent execution
    // of this deterministic fixture. Live proving uses fresh coins.
    {
        let mut fixture = StdRng::seed_from_u64(397);
        let decoder = trace
            .prepare(7, [3; 32], &mut fixture)
            .unwrap()
            .record(&packet)
            .unwrap()
            .install()
            .unwrap();
        let start = std::time::Instant::now();
        let report = decoder.verify_response(&request).unwrap();
        eprintln!(
            "Installed response including reconstruction in {:?}",
            start.elapsed()
        );
        assert!((104..=243).contains(&report.prefix));
        type Candidate = crate::v13::native::RegisteredRequest<crate::v13::body::Fields>;
        let exercise = |request: &mut Candidate, verify: &dyn Fn(&Candidate) -> bool| {
            let mut wrong = *output.words();
            wrong[728] = if wrong[728] == 0 { 1 } else { 0 };
            request.output = ClaimedOutput::new(wrong).unwrap();
            assert!(!verify(request));
            request.output = output.clone();
            request.proof.prefix[39437] ^= 1;
            assert!(!verify(request));
            request.proof.prefix[39437] ^= 1;
            request.proof.body.gates.y[0] ^= 1;
            assert!(!verify(request));
            request.proof.body.gates.y[0] ^= 1;
            request.proof.body.cross[3][0] ^= 1;
            assert!(!verify(request));
            request.proof.body.cross[3][0] ^= 1;
            request.proof.body.proof.last.poly[1][2] ^= 1;
            assert!(!verify(request));
            request.proof.body.proof.last.poly[1][2] ^= 1;
            assert!(verify(request));
        };
        exercise(&mut request, &|q| decoder.verify_response(q).is_some());
        let start = std::time::Instant::now();
        let frozen = decoder.into_verifier().unwrap();
        eprintln!(
            "Prepared verifier from installed job in {:?}",
            start.elapsed()
        );
        assert_eq!(frozen.registration(), (7, [3; 32]));
        let mut elapsed = Vec::new();
        for _ in 0..5 {
            let start = std::time::Instant::now();
            let repeat = frozen.verify_response(&request).unwrap();
            elapsed.push(start.elapsed());
            assert_eq!(repeat.prefix, report.prefix);
            assert_eq!(repeat.rounds.checks, report.rounds.checks);
            assert_eq!(repeat.rounds.exchange, report.rounds.exchange);
            assert_eq!(repeat.rounds.distinct, report.rounds.distinct);
        }
        elapsed.sort_unstable();
        eprintln!(
            "Prepared verifier response, median of five {:?}",
            elapsed[2]
        );
        exercise(&mut request, &|q| frozen.verify_response(q).is_some());
    }
    assert_eq!(request.output, output);
    let fields = request.proof;
    assert_eq!(fields.prefix, public);
    let body = &fields.body;
    assert_eq!(body.flags, 0);
    let verify_batch = |left, right| {
        kernel::whir_batch(
            &verifier_oracle,
            &math,
            descriptor,
            &crate::v13::gate::FORK,
            fields.prefix.clone(),
            &f,
            &left,
            &right,
            body,
        )
    };
    let checked_batch = verify_batch(expected_mult[0], expected_mult[1]).unwrap();
    assert_eq!(checked_batch.trials, expected_trials);
    assert_eq!(checked_batch.post, expected_beta_post);
    assert_eq!(
        [checked_batch.lin, checked_batch.fold, checked_batch.beta],
        expected_draws
    );
    assert_eq!(
        (checked_batch.r, checked_batch.rho, checked_batch.z),
        expected_points
    );
    assert_eq!(checked_batch.initial, received.initial);
    assert_eq!(checked_batch.terminal, received.checked.claim);
    let verify_initial = |x, constants| {
        kernel::whir_instance(
            &verifier_oracle,
            &math,
            descriptor,
            &f,
            x,
            body,
            &constants,
            expected_mult[0],
            expected_mult[1],
        )
        .unwrap()
    };
    let ready = verify_initial(checked_batch, expected_constants);
    assert_eq!(ready.post, initial.0);
    assert_eq!(ready.sigma, initial.2);
    assert_eq!(ready.eta, verify_eta);
    assert_eq!(ready.trials, initial.1);
    for i in 0..3 {
        let mut changed = expected_constants;
        changed[i][1] ^= 1;
        let x = verify_batch(expected_mult[0], expected_mult[1]).unwrap();
        let other = verify_initial(x, changed);
        assert_ne!(ready.eta, other.eta);
        assert_ne!(ready.sigma, other.sigma);
    }
    let mut wrong_mult = expected_mult;
    wrong_mult[1][2] ^= 1;
    assert!(verify_batch(wrong_mult[0], wrong_mult[1]).is_none());
    assert_eq!(body.root, mask_root);
    assert_eq!(body.proof.initial.next_root, digest);
    assert_eq!(body.proof.second.next_root, second_root);
    assert_eq!(body.proof.third.next_root, third_root);
    assert_eq!(body.proof.terminal, saved_terminal);
    assert_eq!(body.proof.last.poly.as_slice(), saved_poly);
    assert_eq!(body.proof.last.nonce, nonce);
    assert_eq!(body.proof.first_path.mask_path, base.mask_path);
    assert_eq!(body.proof.second_path.path, a.path);
    assert_eq!(body.proof.third_path.path, b.path);
    assert_eq!(body.proof.last.opening.path, c.path);

    let p = &body.proof;
    let first = |base: &crate::v13::body::Base| {
        kernel::whir_first::<_, _, _, 848, 106>(
            &verifier_oracle,
            &math,
            descriptor,
            &p.initial,
            initial.0.clone(),
            initial.2,
            &roots,
            &mask_root,
            base,
        )
    };
    let first_out = first(&p.first_path).unwrap();
    assert_eq!(first_out.reply.ordered.as_slice(), first_indices.as_slice());
    assert_eq!(first_out.unique, ids);
    assert_eq!(first_out.reply.post, verifier_starts[0].0);
    let base_claim =
        kernel::whir_base_claim(&math, &first_out, verify_eta, p.initial.ood, &p.first_path)
            .unwrap();
    assert_eq!(base_claim, verifier_starts[0].1);
    base.mask_path.push([0; 64]);
    assert!(first(&base).is_none());
    let later = |root, path: &crate::v13::body::Opening<8>| {
        kernel::whir_later::<_, _, _, 624, 78>(
            &verifier_oracle,
            &math,
            descriptor,
            1,
            &p.second,
            first_out.reply.post.clone(),
            base_claim,
            8191,
            &root,
            13,
            path,
        )
    };
    let middle = later(digest, &p.second_path).unwrap();
    assert_eq!(middle.reply.ordered, second_indices);
    assert_eq!(middle.reply.post, verifier_starts[1].0);
    let second_claim =
        kernel::whir_later_claim(&math, &middle, 13, p.second.ood, &p.second_path).unwrap();
    assert_eq!(second_claim, verifier_starts[1].1);
    assert!(later(second_root, &p.second_path).is_none());
    assert!(later(digest, &p.third_path).is_none());
    let saved_middle = kernel::whir_save(&middle.reply);
    let last = kernel::whir_later::<_, _, _, 376, 47>(
        &verifier_oracle,
        &math,
        descriptor,
        2,
        &p.third,
        middle.reply.post,
        second_claim,
        4095,
        &second_root,
        12,
        &p.third_path,
    )
    .unwrap();
    assert_eq!(last.reply.ordered, third_indices);
    assert_eq!(last.reply.post, final_start);
    let last_claim =
        kernel::whir_later_claim(&math, &last, 12, p.third.ood, &p.third_path).unwrap();
    assert_eq!(last_claim, final_claim);
    let started = kernel::whir_start(
        &verifier_oracle,
        &math,
        descriptor,
        initial.0.clone(),
        initial.2,
        &roots,
        &mask_root,
        verify_eta,
        p,
    )
    .unwrap();
    assert_eq!(started.claim, base_claim);
    assert_eq!(started.post, first_out.reply.post);
    assert_eq!(started.carry.distinct, ids.len());
    assert_eq!(started.carry.alphas, first_out.alphas);
    assert_eq!(started.carry.checks, first_out.check_trials);
    assert_eq!(started.carry.exchange, first_out.reply.trials);
    let continued = kernel::whir_advance::<_, _, _, 624, 78>(
        &verifier_oracle,
        &math,
        descriptor,
        1,
        &p.second,
        started.post,
        started.claim,
        8191,
        &p.initial.next_root,
        13,
        &p.second_path,
    )
    .unwrap();
    assert_eq!(continued.claim, second_claim);
    assert_eq!(continued.post, verifier_starts[1].0);
    assert_eq!(continued.carry.distinct, middle.unique.len());
    assert_eq!(continued.carry.alphas, middle.alphas);
    let advanced = kernel::whir_advance::<_, _, _, 376, 47>(
        &verifier_oracle,
        &math,
        descriptor,
        2,
        &p.third,
        continued.post,
        continued.claim,
        4095,
        &p.second.next_root,
        12,
        &p.third_path,
    )
    .unwrap();
    assert_eq!(advanced.claim, final_claim);
    assert_eq!(advanced.post, final_start);
    assert_eq!(advanced.carry.distinct, last.unique.len());
    assert_eq!(advanced.carry.alphas, last.alphas);
    let powers = kernel::whir_powers(&math, verify_eta);
    for (&pos, expected) in first_indices.iter().zip(&responses[0]) {
        let slot = first_out.unique.binary_search(&pos).unwrap();
        let block = kernel::whir_mix_leaf(&math, &powers, &p.first_path, slot);
        let got = kernel::whir_fold(&math, block, 15, pos, &first_out.alphas).unwrap();
        assert_eq!(ext(&got), *expected);
    }
    for (stage, ids, opening, order, alphas, bits) in [
        (
            1,
            &middle.unique,
            &p.second_path,
            second_indices.as_slice(),
            &middle.alphas,
            13,
        ),
        (
            2,
            &last.unique,
            &p.third_path,
            third_indices.as_slice(),
            &last.alphas,
            12,
        ),
    ] {
        assert_eq!(order.len(), responses[stage].len());
        for (&pos, expected) in order.iter().zip(&responses[stage]) {
            let slot = ids.binary_search(&pos).unwrap();
            let got = kernel::whir_fold(&math, opening.blocks[slot], bits, pos, alphas).unwrap();
            assert_eq!(ext(&got), *expected);
        }
    }

    let open_last = |last: &crate::v13::body::Final| {
        kernel::whir_open_last(&verifier_oracle, read.post.clone(), &third_root, last)
    };
    let mut distinct = ids_for_comparison.to_vec();
    distinct.sort_unstable();
    distinct.dedup();
    assert_eq!(open_last(&p.last).unwrap(), distinct);
    let finished_ok = |alpha, weights: &[[u64; 4]; 64], claim| {
        kernel::whir_finish(
            &verifier_oracle,
            &math,
            read.post.clone(),
            &third_root,
            &p.last,
            alpha,
            weights,
            claim,
        )
    };
    let alpha = read.alphas[0];
    let all = kernel::whir_alphas(&first_out.alphas, &middle.alphas, &last.alphas, alpha);
    let first_saved = kernel::whir_save(&first_out.reply);
    let last_saved = kernel::whir_save(&last.reply);
    let rebuild = |w: &mut [[u64; 4]; 32768]| {
        kernel::whir_rebuild(&math, w, &all, &first_saved, &saved_middle, &last_saved).unwrap()
    };
    let original = deferred_weights.clone();
    let rebuilt = rebuild(&mut deferred_weights);
    assert_eq!(rebuilt, terminal_weights);
    // Compare with folding the full weights after each shift. Time just
    // the two weight routines on identical inputs. No timing threshold.
    let stages = [
        (
            2,
            15,
            first_out.reply.ordered.as_slice(),
            first_out.reply.point,
            first_out.reply.gamma,
        ),
        (
            5,
            13,
            middle.reply.ordered.as_slice(),
            middle.reply.point,
            middle.reply.gamma,
        ),
        (
            8,
            12,
            last.reply.ordered.as_slice(),
            last.reply.point,
            last.reply.gamma,
        ),
    ];
    let eager = |w: &mut [[u64; 4]; 32768]| {
        use crate::v13::fold::opening::{bind, coset_point, shift_one};
        use kernel::WhirField;
        for (offset, &a) in all.iter().enumerate() {
            let size = 32768 >> (offset + 1);
            assert!(bind(w, size, a));
            for (start, bits, positions, point, gamma) in stages {
                if start == offset + 1 {
                    let mut power = gamma;
                    shift_one(w, size, power, point, false);
                    for &id in positions {
                        let z = coset_point(id, bits).unwrap();
                        power = math.mac(power, gamma, [0; 4]);
                        shift_one(w, size, power, [z, 0, 0, 0], true);
                    }
                }
            }
        }
        kernel::whir_weights64(w)
    };
    let mut times = [[std::time::Duration::ZERO; 7]; 2];
    for trial in 0..7 {
        for which in [trial % 2, 1 - trial % 2] {
            deferred_weights.copy_from_slice(&original[..]);
            let now = std::time::Instant::now();
            let result = if which == 0 {
                eager(&mut deferred_weights)
            } else {
                rebuild(&mut deferred_weights)
            };
            times[which][trial] = now.elapsed();
            assert_eq!(result, terminal_weights);
        }
    }
    times[0].sort();
    times[1].sort();
    eprintln!(
        "WHIR public weights, median of seven, sequential {:?}, deferred {:?}",
        times[0][3], times[1][3]
    );

    let checked = kernel::whir_last(
        &verifier_oracle,
        &math,
        descriptor,
        advanced.post,
        advanced.claim,
        p,
    )
    .unwrap();
    assert_eq!(checked.alphas, read.alphas);
    assert_eq!(checked.post, read.post);
    assert_eq!(checked.claim, read.claim);
    deferred_weights.copy_from_slice(&original[..]);
    let stats = kernel::whir_close(
        &verifier_oracle,
        &math,
        p,
        &mut deferred_weights,
        &started.carry,
        &continued.carry,
        &advanced.carry,
        checked,
    )
    .unwrap();
    assert_eq!(
        stats.checks,
        [
            first_out.check_trials,
            middle.check_trials,
            last.check_trials,
            read.trials
        ]
    );
    assert_eq!(
        stats.exchange,
        [
            first_out.reply.trials,
            middle.reply.trials,
            last.reply.trials
        ]
    );
    assert_eq!(
        stats.distinct,
        [
            first_out.unique.len(),
            middle.unique.len(),
            last.unique.len()
        ]
    );
    assert_eq!(&deferred_weights[..64], terminal_weights.as_slice());
    assert!(finished_ok(alpha, &rebuilt, read.claim));
    assert!(finished_ok(alpha, &terminal_weights, read.claim));
    let mut bad = alpha;
    bad[1] ^= 1;
    assert!(!finished_ok(bad, &terminal_weights, read.claim));
    bad = read.claim;
    bad[3] ^= 1;
    assert!(!finished_ok(alpha, &terminal_weights, bad));
    let mut wrong_weights = terminal_weights;
    wrong_weights[63][1] ^= 1;
    assert!(!finished_ok(alpha, &wrong_weights, read.claim));
    let mut altered = crate::v13::body::Final {
        poly: p.last.poly,
        nonce: p.last.nonce,
        opening: c,
    };
    altered.opening.path.push([0; 64]);
    assert!(open_last(&altered).is_none());
    altered.opening.path.pop();
    altered.opening.blocks[0][1][3] ^= 1;
    assert!(open_last(&altered).is_none());
    altered.opening.blocks[0][1][3] ^= 1;
    altered.poly[18][3] ^= 1;
    assert!(open_last(&altered).is_none());
    let batch_roots = [f.aux, f.gate_c];
    let encoded = body.batch_bytes(&batch_roots);
    // Compare the entire history, without accepting a shorter prefix
    // or an extra frame, and include every submitted output limb.
    {
        let mut provided = *output.words();
        let mut probe = Fields {
            prefix: public.clone(),
            body: Body::from_batch_bytes(&encoded, &batch_roots, body.flags).unwrap(),
        };
        let matches =
            |p: &[u64; 729], q: &Fields| kernel::whir_matches(output.words(), &public, p, q);
        assert!(matches(&provided, &probe));
        for i in 0..729 {
            provided[i] ^= 1;
            assert!(!matches(&provided, &probe));
            provided[i] ^= 1;
        }
        for i in [0, 39436, 39437, public.len() - 1] {
            probe.prefix[i] ^= 1;
            assert!(!matches(&provided, &probe));
            probe.prefix[i] ^= 1;
        }
        probe.prefix.push(0);
        assert!(!matches(&provided, &probe));
        probe.prefix.truncate(public.len() - 1);
        assert!(!matches(&provided, &probe));
    }
    let parsed = Body::from_batch_bytes(&encoded, &batch_roots, body.flags).unwrap();
    assert_eq!(parsed.to_bytes(), body.to_bytes());
    let ordered_roots = kernel::whir_roots(&f);
    assert_eq!(ordered_roots, roots);
    assert!(kernel::whir_layout(&ordered_roots, body));
    let mut changed_layout = parsed;
    for i in 0..4 {
        changed_layout.groups[i].count = 2;
        assert!(!kernel::whir_layout(&ordered_roots, &changed_layout));
        changed_layout.groups[i].count = 1;
        changed_layout.groups[i].slot = 1;
        assert!(!kernel::whir_layout(&ordered_roots, &changed_layout));
        changed_layout.groups[i].slot = 0;
        changed_layout.groups[i].tree[1] ^= 1;
        assert!(!kernel::whir_layout(&ordered_roots, &changed_layout));
        changed_layout.groups[i].tree[1] ^= 1;
    }
    assert!(kernel::whir_layout(&ordered_roots, &changed_layout));
    let h = changed_layout.proof.first_path.paths.pop().unwrap();
    assert!(!kernel::whir_layout(&ordered_roots, &changed_layout));
    changed_layout.proof.first_path.paths.push(h);
    changed_layout.proof.first_path.paths.push(Vec::new());
    assert!(!kernel::whir_layout(&ordered_roots, &changed_layout));
    let mut verify =
        |post, claim, eta, roots: &[_; 4], mask, proof: &crate::v13::body::Proof, bad_weight| {
            deferred_weights.copy_from_slice(&original[..]);
            if bad_weight {
                deferred_weights[0][0] ^= 1;
            }
            kernel::whir_verify(
                &verifier_oracle,
                &math,
                descriptor,
                post,
                claim,
                roots,
                &mask,
                eta,
                proof,
                &mut deferred_weights,
            )
        };
    let mut whole = |proof: &crate::v13::body::Proof| {
        verify(
            initial.0.clone(),
            initial.2,
            verify_eta,
            &roots,
            mask_root,
            proof,
            false,
        )
    };
    let now = std::time::Instant::now();
    let all_stats = whole(p).unwrap();
    eprintln!("WHIR continuation {:?}", now.elapsed());
    assert_eq!(stats.checks, all_stats.checks);
    assert_eq!(stats.exchange, all_stats.exchange);
    assert_eq!(stats.distinct, all_stats.distinct);
    let mut respond = |submitted: &Body, source: &Saved| {
        kernel::whir_respond(
            &verifier_oracle,
            &math,
            descriptor,
            &crate::v13::gate::FORK,
            fields.prefix.clone(),
            &f,
            submitted,
            expected_mult[0],
            expected_mult[1],
            &short_br,
            &short_ks,
            source,
            &mut aux_out,
            &mut gate_out,
        )
    };
    let now = std::time::Instant::now();
    let report = respond(body, &saved).unwrap();
    eprintln!("WHIR response with precomputed columns {:?}", now.elapsed());
    assert_eq!(report.prefix, initial.1);
    assert_eq!(report.rounds.checks, all_stats.checks);
    assert_eq!(report.rounds.exchange, all_stats.exchange);
    assert_eq!(report.rounds.distinct, all_stats.distinct);
    assert!(respond(&changed_layout, &saved).is_none());
    changed_layout.proof.first_path.paths.pop();
    assert!(respond(&changed_layout, &saved).is_some());
    changed_layout.cross[5][0] ^= 1;
    assert!(respond(&changed_layout, &saved).is_none());
    changed_layout.cross[5][0] ^= 1;
    changed_layout.mask[1] ^= 1;
    assert!(respond(&changed_layout, &saved).is_none());
    changed_layout.mask[1] ^= 1;
    changed_layout.proof.last.poly[1][3] ^= 1;
    assert!(respond(&changed_layout, &saved).is_none());
    saved.a[0][0] ^= 1;
    assert!(respond(body, &saved).is_none());
    saved.a[0][0] ^= 1;
    saved.g[123][1] ^= 1;
    assert!(respond(body, &saved).is_none());
    let mut changed = Body::from_batch_bytes(&encoded, &batch_roots, body.flags)
        .unwrap()
        .proof;
    assert!(whole(&changed).is_some());
    changed.last.opening.path.push([0; 64]);
    assert!(whole(&changed).is_none());
    changed.last.opening.path.pop();
    changed.third_path.blocks[0][4][3] ^= 1;
    assert!(whole(&changed).is_none());
    changed.third_path.blocks[0][4][3] ^= 1;
    changed.second.ood[1] ^= 1;
    assert!(whole(&changed).is_none());
    let mut wrong_claim = initial.2;
    wrong_claim[0] ^= 1;
    let mut wrong_eta = verify_eta;
    wrong_eta[0] ^= 1;
    let mut wrong_roots = roots;
    wrong_roots[3][0] ^= 1;
    let mut wrong_mask = mask_root;
    wrong_mask[0] ^= 1;
    let mut wrong_post = initial.0.clone();
    wrong_post.push(0);
    for (post, claim, eta, commitments, mask, bad_weight) in [
        (
            &initial.0,
            wrong_claim,
            verify_eta,
            &roots,
            mask_root,
            false,
        ),
        (&initial.0, initial.2, wrong_eta, &roots, mask_root, false),
        (
            &initial.0,
            initial.2,
            verify_eta,
            &wrong_roots,
            mask_root,
            false,
        ),
        (&initial.0, initial.2, verify_eta, &roots, wrong_mask, false),
        (&wrong_post, initial.2, verify_eta, &roots, mask_root, false),
        (&initial.0, initial.2, verify_eta, &roots, mask_root, true),
    ] {
        assert!(verify(post.clone(), claim, eta, commitments, mask, p, bad_weight).is_none());
    }

    let bytes = fields.to_bytes().unwrap();
    assert_eq!(bytes.len(), fields.encoded_len());
    assert_eq!(
        Fields::from_bytes(&bytes).unwrap().to_bytes().unwrap(),
        bytes
    );
    eprintln!(
        "registered fields {} bytes, batch {} bytes, prior {} bytes",
        bytes.len(),
        encoded.len(),
        fields.prefix.len()
    );
}

fn positions(
    post: &mut Vec<u8>,
    domain: &[u8],
    nonce: u64,
    bits: usize,
    count: usize,
) -> Vec<usize> {
    let encoding = bincode::encode_to_vec(nonce, bincode::config::standard()).unwrap();
    let label = b"WHIR PoW nonce v1";
    post.push(1);
    post.extend((label.len() as u64).to_le_bytes());
    post.extend(label);
    post.extend((encoding.len() as u64).to_le_bytes());
    post.extend(encoding);
    challenge_bytes(post, domain, b"WHIR coset queries v1", 8 * count)
        .chunks_exact(8)
        .map(|x| (u64::from_le_bytes(x.try_into().unwrap()) % (1 << bits)) as usize)
        .collect()
}

#[test]
fn nonce_width_and_repeated_positions() {
    let state = Domain::Online(7, [3; 32]).shake();
    let mut domain = vec![1];
    domain.extend(7u64.to_le_bytes());
    domain.extend([3; 32]);
    domain.push(1);
    for n in [
        0,
        250,
        251,
        65535,
        65536,
        u32::MAX as u64,
        1 << 32,
        u64::MAX,
    ] {
        let mut post = vec![42; 96];
        let (got, bytes) = kernel::whir_queries::<_, 24>(&state, post.clone(), n);
        let expected = positions(&mut post, &domain, n, 13, 3);
        assert_eq!(post, got);
        assert_eq!(
            kernel::whir_positions::<24, 3>(&bytes, 8191)
                .unwrap()
                .as_slice(),
            expected
        );
    }
    let words = [0x9abcu64, u64::MAX, 0x9abc, 0];
    let raw = words.map(u64::to_le_bytes);
    let bytes: &[u8; 32] = raw.as_flattened().try_into().unwrap();
    assert_eq!(
        kernel::whir_positions::<32, 4>(bytes, 4095).unwrap(),
        [0xabc, 4095, 0xabc, 0]
    );
    assert!(kernel::whir_positions::<32, 3>(bytes, 4095).is_none());
}

fn challenge_bytes(post: &mut Vec<u8>, domain: &[u8], label: &[u8], count: usize) -> Vec<u8> {
    let mut absorb = |kind, bytes: &[u8]| {
        post.push(kind);
        post.extend((label.len() as u64).to_le_bytes());
        post.extend(label);
        post.extend((bytes.len() as u64).to_le_bytes());
        post.extend(bytes);
        if kind == 2 {
            let mut state = Shake256::default();
            state.update(domain);
            state.update(post);
            let mut data = vec![0; count];
            state.finalize_xof().read(&mut data);
            Some(data)
        } else {
            None
        }
    };
    let output = absorb(2, &(count as u64).to_le_bytes()).unwrap();
    absorb(3, &output);
    output
}

#[test]
fn bounded_pow_search_stops_on_the_first_hit() {
    use std::cell::Cell;
    struct Sequence {
        hit: u64,
        next: Cell<u64>,
    }
    impl kernel::ForkOracle for Sequence {
        fn read64(&self, input: &[u8]) -> Hash {
            let id = self.next.get();
            self.next.set(id + 1);
            assert_eq!(&input[..11], b"WHIR-POW-v2");
            assert_eq!(&input[11..43], &[0x91; 32]);
            assert_eq!(&input[43..], &id.to_le_bytes());
            let mut d = [0; 64];
            if id == self.hit {
                d[2] = 63;
            } else {
                match id % 3 {
                    0 => d[0] = 1,
                    1 => d[1] = 1,
                    _ => d[2] = 64,
                }
            }
            d
        }
        fn start(&self, _: &[u8]) {
            panic!("expected one hash per trial");
        }
    }
    for (hit, limit) in [(0, 0), (0, 1), (1, 1), (1, 2), (256, 512), (512, 4096)] {
        let stream = Sequence {
            hit,
            next: Cell::new(0),
        };
        let got = kernel::whir_mine(&stream, &[0x91; 32], limit);
        assert_eq!(got, (hit < limit).then_some(hit));
        assert_eq!(stream.next.get(), (hit + 1).min(limit));
    }
}

fn check_extension<const W: usize, const H: usize>(
    tree: &ExtensionTree<W, H>,
    domain: &[u8],
    round: u32,
    coeff: &[algebra::GoldilocksExtension4],
) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let bits = H as u32 + W.ilog2();
    let mut root = F::new(1753635133440165772);
    for _ in bits..32 {
        root *= root;
    }
    for i in [0, 713, (1 << H) - 1] {
        let mut leaf = domain.to_vec();
        leaf.extend(b"WHE1");
        leaf.extend(kernel::base_header().1);
        leaf.extend(round.to_le_bytes());
        leaf.extend((i as u64).to_le_bytes());
        leaf.extend((W as u64).to_le_bytes());
        for (j, cell) in tree.block(i).unwrap().into_iter().enumerate() {
            leaf.extend(4u64.to_le_bytes());
            for x in cell {
                leaf.extend(x.to_le_bytes());
            }
            let mut point = F::new(1);
            for bit in 0..bits {
                point *= point;
                if (W * i + j) & (1 << bit) != 0 {
                    point *= root;
                }
            }
            let mut v = coeff.to_vec();
            while v.len() > 1 {
                for k in 0..v.len() / 2 {
                    v[k] = v[2 * k] + (v[2 * k + 1] - v[2 * k]) * point;
                }
                v.truncate(v.len() / 2);
                point *= point;
            }
            assert_eq!(K::from_base_fn(|l| F::new(cell[l])), v[0]);
        }
        assert_eq!(leaf.len(), 42 + 88 + W * 40);
        assert_eq!(tree.root(), rebuild(tree, domain, i, hash(&leaf)));
    }
    assert!(tree.block(1 << H).is_none());
}

fn check_batched<'a, 'm>(
    opened: crate::v13::gate::Opened<'a, 'm>,
) -> crate::v13::gate::Committed<'a, 'm> {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |w: &[u64]| K::from_base_fn(|j| F::new(w[j]));
    let (a, g) = opened.folded();
    let (br, ks) = opened.lookup_weights();
    let beta = ext(&opened.stage().batching[2]);
    let coins = opened.installed().recorded().prepared().coins();
    let unit = |k| K::from_base_fn(|j| F::new((k == j) as u64));
    let zero = ext(&[0; 4]);
    let mut values = vec![zero; 32768];
    let mut claim = zero;
    for (i, value) in values.iter_mut().enumerate() {
        let short = |col: &[[u64; 4]], blind: usize| {
            if let Some(cell) = col.get(i) {
                ext(cell)
            } else if i < col.len() + 4 {
                unit(i - col.len())
            } else if (blind..blind + 4).contains(&i) {
                unit(i - blind)
            } else {
                zero
            }
        };
        *value =
            ext(&a[i]) + beta * (short(br, 32268) + beta * (short(ks, 32272) + beta * ext(&g[i])));
        claim += ext(&coins.final_mask(i).unwrap()) * *value;
    }
    let mut public: Box<[[u64; 4]; 32768]> =
        a.as_slice().to_vec().into_boxed_slice().try_into().unwrap();
    fold::opening::public_weights(opened.stage().batching[2], &mut public, br, ks, g);
    let ptr = a.as_ptr();
    let batched = opened.batch().unwrap();
    assert_eq!(&*public, batched.weights());
    assert_eq!(ptr, batched.weights().as_ptr());
    assert_eq!(claim, ext(&batched.mask_claim()));
    for (row, claim) in batched
        .installed()
        .rows()
        .into_iter()
        .zip(batched.row_claims())
    {
        let got = row
            .iter()
            .zip(&values)
            .fold(zero, |a, (&v, &k)| a + k * F::new(v));
        assert_eq!(got, ext(claim));
    }
    for (i, (w, want)) in batched.weights().iter().zip(values).enumerate() {
        assert_eq!(ext(w), want, "weight {i}");
    }
    let committed = batched.commit_mask();
    let job = committed.batch().installed().recorded().prepared();
    let (slot, salt) = job.registration();
    let tree = committed.mask_tree();
    // Evaluate a non-sparse random mask directly at each coset point.
    let mut root = F::new(1753635133440165772);
    for _ in 0..15 {
        root *= root;
    }
    for i in [0usize, 713, 32767] {
        assert_eq!(tree.root(), path(tree, i, slot, salt));
        let block = tree.block(i).unwrap();
        for j in 0..4 {
            let mut point = F::new(1);
            for bit in 0..17 {
                point *= point;
                if (4 * i + j) & (1 << bit) != 0 {
                    point *= root;
                }
            }
            for lane in 0..4 {
                let mut v: Vec<_> = (0..32768)
                    .map(|k| F::new(job.coins().final_mask(k).unwrap()[lane]))
                    .collect();
                let mut x = point;
                while v.len() > 1 {
                    for k in 0..v.len() / 2 {
                        v[k] = v[2 * k] + x * (v[2 * k + 1] - v[2 * k]);
                    }
                    v.truncate(v.len() / 2);
                    x *= x;
                }
                assert_eq!(v[0].value(), block[4 * lane + j]);
            }
        }
    }
    committed
}

// Direct matrix multiplication with explicit base-field pads and blinds.
fn check_cross(opened: &crate::v13::gate::Opened<'_, '_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |w: &[u64]| K::from_base_fn(|j| F::new(w[j]));
    let (aux, gate) = opened.folded();
    let (br, ks) = opened.lookup_weights();
    let rows = opened.installed().rows();
    let columns: [&[[u64; 4]]; 4] = [aux, br, ks, gate];
    let mut k = 0;
    for (i, row) in rows.into_iter().enumerate() {
        for (j, col) in columns.into_iter().enumerate() {
            let mut value = ext(&[0; 4]);
            for (&x, w) in row.iter().zip(col) {
                value += ext(w) * F::new(x);
            }
            if j == 1 || j == 2 {
                value += ext(&row[col.len()..]) + ext(&row[32264 + 4 * j..]);
                if i == j {
                    assert_eq!(value, ext(&opened.stage().claims[j - 1]));
                }
            }
            if i != j {
                assert_eq!(value, ext(&opened.stage().cross[k]), "row {i} col {j}");
                k += 1;
            }
        }
    }
    assert_eq!(k, 12);
}

// Compute the coefficient at every auxiliary word from the original
// end point equations and absolute indices. Use no sparse layout helpers.
fn check_aux_gkr(proof: &crate::v13::gate::GateProof<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let field = |w: &[u64]| K::from_base_fn(|i| F::new(w[i]));
    let zero = field(&[0; 4]);
    let one = field(&[1, 0, 0, 0]);
    let pow = |mut x: K, mut n: usize| {
        let mut p = one;
        while n != 0 {
            if n & 1 != 0 {
                p *= x;
            }
            x *= x;
            n >>= 1;
        }
        p
    };
    let pair = proof.installed().recorded().prepared().comparisons();
    let br = &pair.rotation;
    let ks = &pair.switching;
    let run = |raw, rot: &[_]| {
        fold::ledger::aux_comparisons(raw, br.first, br.zk, rot, ks.first, ks.zk, &ks.layers)
    };
    for raw in [[0; 4], [1, 0, 0, 0], [3, 9, 7, 4], proof.linear()] {
        let z = field(&raw);
        let mut want = vec![zero; 32264];
        let mut pad = |off: usize, w: K| {
            for j in 0..4 {
                let mut unit = [0; 4];
                unit[j] = 1;
                want[off + j] += w * field(&unit);
            }
        };
        for (side, eq, width, top, prod, inner, mask) in [
            (br, 0, 18, 4138, 4642, 5002, 1538),
            (ks, 1 << 18, 13, 22463, 22827, 23087, 21763),
        ] {
            for i in 0..width {
                let e = eq + 3 * i + 1;
                pad(top + 28 * i + 20, pow(z, e));
                for (u, w) in [
                    pow(z, e + 2),
                    pow(z, e + 2),
                    -pow(z, e),
                    -pow(z, e + 1),
                    -pow(z, e + 2),
                ]
                .into_iter()
                .enumerate()
                {
                    pad(prod + 20 * i + 4 * u, w);
                }
            }
            let mut coords = vec![side.first];
            for (j, layer) in side.layers.iter().enumerate() {
                let a = pow(z, eq + 3 * width + 2 * j + 1);
                let b = pow(z, eq + 3 * width + 2 * j + 2);
                let mut equality = one;
                for (u, v) in coords.iter().zip(&layer.rho) {
                    let (x, y) = (field(u), field(v));
                    equality *= x * y + (one - x) * (one - y);
                }
                let prev = if j == 0 {
                    top
                } else {
                    inner + 28 * (j - 1) * width
                };
                let mu = field(&coords[0]);
                for i in 0..width {
                    let p = pow(field(&layer.alpha), 2 * i);
                    let q = pow(field(&layer.alpha), 2 * i + 1);
                    for (u, w) in [p * (one - mu), p * mu, q * (one - mu), q * mu]
                        .into_iter()
                        .enumerate()
                    {
                        pad(prev + 28 * i + 4 * u, -a * w);
                    }
                    for (u, w) in [p, p, q].into_iter().enumerate() {
                        pad(inner + 28 * (j * width + i) + 16 + 4 * u, -b * equality * w);
                    }
                }
                for u in 0..(1 + 3 * (j + 1)) {
                    let start = pow(one + one, if u == 0 { j + 1 } else { j });
                    let end = if u == 0 {
                        one
                    } else {
                        pow(field(&layer.rho[(u - 1) / 3]), (u - 1) % 3 + 1)
                    };
                    pad(
                        mask + 4 * j + 6 * j * (j + 1) + 4 * u,
                        field(&side.zk) * (a * start + b * end),
                    );
                }
                coords.clear();
                coords.push(layer.mu);
                coords.extend_from_slice(&layer.rho);
            }
        }
        let words = run(raw, &br.layers).unwrap();
        assert_eq!(words.len(), 17764);
        let mut got = vec![zero; want.len()];
        for (i, w) in &words {
            got[*i] += field(w);
        }
        assert_eq!(got, want);
        if raw == proof.linear() {
            assert_eq!(words, proof.comparison_column().unwrap());
        }
    }
    assert!(run([1; 4], &br.layers[1..]).is_none());
}

fn pbs_direct(raw: [u64; 4], angles: &[usize; 728]) -> algebra::GoldilocksExtension4 {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |words: [u64; 4]| K::from_base_fn(|i| F::new(words[i]));
    let one = ext([1, 0, 0, 0]);
    let z = ext(raw);
    let mut coeff = ext([0; 4]);
    let mut p = one;
    for _ in 0..262332 {
        p *= z;
    }
    // Scan the equations in order, with the sign from each source address.
    for (j, &e) in angles.iter().enumerate() {
        for i in 0..2048 {
            if j != 0 && (2048 + i % 1024 - e) % 2048 >= 1024 {
                coeff += p + p;
            }
            p *= z;
        }
        for _ in 0..2048 {
            if j == 0 {
                coeff -= p;
            }
            p *= z;
        }
    }
    for _ in 0..1024 {
        coeff += p;
        p *= z;
    }
    for _ in 0..728 {
        p *= z;
    }
    coeff - p
}

#[test]
fn first_source_by_digest() {
    for period in [1, 2, 5, 13, 25] {
        let roots: [[u8; 64]; 25] = std::array::from_fn(|i| {
            let mut h = [0; 64];
            // Distinct only in the last byte to force the entire comparison.
            h[63] = (i % period) as u8;
            h
        });
        let (indices, count) = kernel::root_layout(&roots);
        assert_eq!(count, 4 * (25 - period));
        assert_eq!(indices, std::array::from_fn(|i| i % period));
    }
    let roots = [[4; 64], [3; 64], [4; 64], [4; 64], [1; 64], [3; 64]];
    assert_eq!(kernel::root_layout(&roots), ([0, 1, 0, 0, 4, 1], 12));
}

#[test]
fn multiplicity_shifts() {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |a: &[u64; 4]| K::from_base_fn(|j| F::new(a[j]));
    let one = ext(&[1, 0, 0, 0]);
    let power = |x: K, n| (0..n).fold(one, |p, _| p * x);
    let left = std::array::from_fn(|i| [1, i as u64, 73, (i + 1) as u64]);
    let right = std::array::from_fn(|i| [0, 13, (i + 1) as u64, 0]);
    let dl = [5, 13, 6, 4];
    let dr = [1, 37, 9, 0];
    let run = |z, l, r| fold::ledger::multiplicities(z, &left, &right, dl, dr, l, r);
    let br = [1, 1, 1, 1, 2, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 3];
    let ks = [1, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 5];
    for (z, l, r) in [
        ([0; 4], 0, 0),
        ([1, 0, 0, 0], 68, 96),
        ([11, 19, 109, 0], 8, 24),
        ([7, 0, 18, 23], 68, 96),
    ] {
        let actual = run(z, l, r).unwrap();
        assert_eq!(actual.len(), 1921);
        let mut expected = Vec::new();
        for (first, start, exponent, delta, tags, words) in [
            (4138, 0, 131 + l, dl, &br[..], &left[..]),
            (22463, 21504, 262230 + r, dr, &ks[..], &right[..]),
        ] {
            let p = power(ext(&z), exponent);
            let basis = |j: usize| {
                let mut u = [0; 4];
                u[j] = 1;
                ext(&u)
            };
            for (i, &tag) in tags.iter().enumerate() {
                for j in 0..4 {
                    expected.push((
                        first + 28 * i + 16 + j,
                        -p * power(ext(&delta), tag) * basis(j),
                    ));
                }
            }
            for (i, w) in words.iter().enumerate() {
                expected.push((start + i, p * ext(w)));
            }
            for j in 0..4 {
                expected.push((start + words.len() + j, p * basis(j)));
            }
        }
        for ((i, w), (j, v)) in expected.iter().zip(&actual) {
            assert_eq!((*i, *w), (*j, ext(v)));
        }
    }
    assert!(run([7; 4], usize::MAX, 0).is_none());
    assert!(run([7; 4], 0, 101).is_none());
}

// Recover the coefficients by evaluating each lane of the registered
// terminal equations. Change only the source identities to exercise
// both the empty and the longest possible alias prefix.
fn check_terminal(proof: &crate::v13::gate::GateProof<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let field = |w: &[u64; 4]| K::from_base_fn(|i| F::new(w[i]));
    let zero = field(&[0; 4]);
    let one = field(&[1, 0, 0, 0]);
    let pair = proof.installed().recorded().prepared().comparisons();
    let br = &pair.rotation;
    let ks = &pair.switching;
    let run = |z, l: &[usize; 18], r: &[usize; 25], draws: &[_], layers: &[_]| {
        fold::ledger::terminals(z, l, r, draws, &ks.registered.pairs, &br.layers, layers)
    };
    for (raw, period) in [
        ([0; 4], 3),
        ([1, 0, 0, 0], 1),
        ([33, 14, 7, 4], 1),
        ([12, 6, 0, 14], 5),
        (proof.linear(), 25),
    ] {
        let z = field(&raw);
        let roots = |i: usize| [(i % period) as u8; 64];
        let (l, lc) = kernel::root_layout(&std::array::from_fn(roots));
        let (r, rc) = kernel::root_layout(&std::array::from_fn(roots));
        let out = run(raw, &l, &r, &br.registered.pairs, &ks.layers).unwrap();
        assert_eq!(out.len(), 780 + 2 * (lc + rc));
        if period == 25 {
            assert_eq!(out, proof.terminal_column().unwrap());
        }
        let mut want = vec![zero; 32264];
        for (side, start, width, depth, base, keys, tags) in [
            (
                br,
                0,
                18,
                20,
                15082,
                18,
                &[0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, 1, 1, 1, 1, 2][..],
            ),
            (
                ks,
                1 << 18,
                13,
                10,
                26727,
                25,
                &[0, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4][..],
            ),
        ] {
            let mut p = (0..start + 3 * width + 2 * depth + 1).fold(one, |x, _| x * z);
            for i in 0..keys {
                let first = (0..=i).find(|&j| roots(i) == roots(j)).unwrap();
                if first != i {
                    for k in 0..4 {
                        want[base + 4 * i + k] -= p;
                        want[base + 4 * first + k] += p;
                        p *= z;
                    }
                }
            }
            let mu = field(&side.layers[depth - 1].mu);
            let mut pad = |off: usize, w: K| {
                for j in 0..4 {
                    let mut unit = [0; 4];
                    unit[j] = 1;
                    want[off + j] += w * field(&unit);
                }
            };
            for (i, &g) in tags.iter().enumerate() {
                let prev = base - 28 * (width - i);
                for bit in 0..2 {
                    pad(prev + 8 * bit, -p * (one - mu));
                    pad(prev + 8 * bit + 4, -p * mu);
                    if bit == 0 {
                        p *= z;
                    }
                }
                let y = field(&side.registered.pairs[g].0);
                let mut source = |pos: usize, scale| pad(base + 4 * pos, p * scale);
                if depth == 20 {
                    let shift = 8 * (i / 9);
                    match i % 9 {
                        j @ 0..=3 => {
                            source(shift + j, one);
                            source(16 + i / 9, y);
                        }
                        j @ 4..=7 => source(shift + j, one),
                        _ => {
                            for j in 4..8 {
                                source(shift + j, -one);
                            }
                            source(16 + i / 9, one);
                        }
                    }
                } else {
                    source(i, one);
                    match i {
                        0 => source(13, y),
                        12 => source(24, y),
                        _ => {
                            source(12 + i, y);
                            source(13 + i, y * y);
                        }
                    }
                }
                p *= z;
            }
        }
        let mut got = vec![zero; 32264];
        for (i, w) in out {
            got[i] += field(&w);
        }
        for (i, (v, w)) in got.iter().zip(&want).enumerate() {
            assert_eq!(v, w, "terminal coefficient {i} with period {period}");
        }
        assert!(run(raw, &l, &r, &br.registered.pairs[..2], &ks.layers).is_none());
        assert!(run(raw, &l, &r, &br.registered.pairs, &ks.layers[..9]).is_none());
    }
}

fn check_auxiliary(proof: &crate::v13::gate::GateProof<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |w: [u64; 4]| K::from_base_fn(|j| F::new(w[j]));
    let unit = |k| K::from_base_fn(|j| F::new((j == k) as u64));
    let aux = proof.auxiliary_column().unwrap();
    let aliases = proof.installed().recorded().rotation_sources().1;
    assert_eq!(aux.len() + 2 * aliases, 21813);
    assert!(aux.iter().all(|&(i, _)| i < 32264));
    assert_eq!(proof.installed().gates().last().unwrap().offset, 6976);
    let mut rest = aux.as_slice();
    let compare = proof.comparison_column().unwrap();
    rest = rest.strip_prefix(compare.as_slice()).unwrap();
    for (i, &(offset, w)) in rest[..4].iter().enumerate() {
        assert_eq!(offset, i);
        assert_eq!(ext(w), ext(proof.pbs_coefficient().unwrap()) * unit(i));
    }
    rest = &rest[4..];
    for expected in [
        proof.multiplicity_column().unwrap(),
        proof.terminal_column().unwrap(),
        proof.stage_mask_column().unwrap(),
        proof.lift_column().unwrap(),
    ] {
        rest = rest.strip_prefix(expected.as_slice()).unwrap();
    }
    assert_eq!(rest.len(), 4);
    for (i, &(offset, w)) in rest.iter().enumerate() {
        assert_eq!(offset, 6976 + i);
        assert_eq!(ext(w), -unit(i));
    }
}

// Independently fold the high coordinates on each base-field unit vector.
// Repeated roots can be interleaved with later first occurrences.
fn check_lifts(proof: &crate::v13::gate::GateProof<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |w: [u64; 4]| K::from_base_fn(|j| F::new(w[j]));
    let zero = ext([0; 4]);
    let one = ext([1, 0, 0, 0]);
    let unit = |k| K::from_base_fn(|j| F::new((k == j) as u64));
    let job = proof.installed().recorded();
    let layers = &job.prepared().comparisons().rotation.layers;
    let rho = &layers[19].rho;
    for (raw, pattern) in [
        ([0; 4], 0),
        ([1, 0, 0, 0], 1),
        ([1, 4, 8, 9], 1),
        ([0, 8, 12, 5], 2),
        (proof.linear(), 3),
    ] {
        let roots = |i: usize| {
            let id = match pattern {
                0 => i % 5,
                1 => 0,
                2 => (i * i + i / 5) % 19,
                _ => i,
            };
            [id as u8; 64]
        };
        let left = kernel::root_layout(&std::array::from_fn(roots));
        let right = kernel::root_layout(&std::array::from_fn(roots));
        let got = fold::ledger::lifts(raw, &left, &right, layers).unwrap();
        if pattern == 3 {
            assert_eq!(got, proof.lift_column().unwrap());
        }
        let z = ext(raw);
        let mut expected = Vec::new();
        for (top, base, stop, ids) in [
            (true, 15082, 204, left.0.as_slice()),
            (false, 26727, 262331, right.0.as_slice()),
        ] {
            let rows = ids.iter().enumerate().filter(|(i, j)| *i == **j).count();
            let mut p = (0..stop - 4 * rows).fold(one, |w, _| w * z);
            for (i, &first) in ids.iter().enumerate() {
                if i != first {
                    continue;
                }
                let mut powers = [zero; 4];
                for (j, w) in powers.iter_mut().enumerate() {
                    *w = p;
                    expected.push((base + 4 * i + j, -p));
                    p *= z;
                }
                let off = if top {
                    29000 + 12 * i + if i < 16 { 0 } else { 528 }
                } else {
                    30000 + 4 * i
                };
                for row in 0..if top { 3 } else { 1 } {
                    for k in 0..4 {
                        let mut table = [zero; 8];
                        table[row] = unit(k);
                        table[row + 4] = unit(k);
                        if top {
                            for (shift, &x) in rho[17..20].iter().enumerate() {
                                let t = ext(x);
                                for j in 0..(4 >> shift) {
                                    let lo = table[2 * j];
                                    let hi = table[2 * j + 1];
                                    table[j] = lo + (hi - lo) * t;
                                }
                            }
                        }
                        let mut value = zero;
                        for (w, b) in powers.iter().zip(table[0].as_base_slice()) {
                            value += *w * ext([b.value(), 0, 0, 0]);
                        }
                        expected.push((off + row * 4 + k, value));
                    }
                }
            }
        }
        assert_eq!(got.len(), expected.len());
        for ((i, v), (j, w)) in got.into_iter().zip(expected) {
            assert_eq!((i, ext(v)), (j, w));
        }
    }
    let run = |l, r, data: &[_]| fold::ledger::lifts(proof.linear(), l, r, data);
    let l = job.rotation_sources();
    let r = job.switching_sources();
    assert!(run(l, r, &layers[..19]).is_none());
    let excessive_left = (l.0, 73);
    let excessive_right = (r.0, 101);
    assert!(run(&excessive_left, r, layers).is_none());
    assert!(run(l, &excessive_right, layers).is_none());
    let short = std::array::from_fn::<_, 20, _>(|i| fold::chain::LayerProof {
        alpha: layers[i].alpha,
        polys: Vec::new(),
        rho: layers[i].rho.iter().take(19).copied().collect(),
        children: Vec::new(),
        mu: layers[i].mu,
    });
    assert!(run(l, r, &short).is_none());
}

fn check_stage_masks(proof: &crate::v13::gate::GateProof<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let field = |w: &[u64]| K::from_base_fn(|i| F::new(w[i]));
    let one = field(&[1, 0, 0, 0]);
    let samples = proof.installed().recorded().stages();
    let left = &samples.rotation.1[..188];
    let right = &samples.switching.1[..27];
    for raw in [[0; 4], [1, 0, 0, 0], [0, 5, 8, 2], proof.linear()] {
        let got = fold::ledger::stage_masks(raw, left, right).unwrap();
        assert_eq!(got.len(), 852);
        if raw == proof.linear() {
            assert_eq!(got, proof.stage_mask_column().unwrap());
        }
        let mut expected = Vec::new();
        for (draws, base, index) in [(left, 29000, 203), (right, 30000, 262330)] {
            let z = field(&raw);
            let p = (0..=index).fold(one, |acc, _| acc * z);
            let end = base + 4 * (draws.len() - 2);
            for j in 0..4 {
                let mut unit = [0; 4];
                unit[j] = 1;
                expected.push((end + j, p * field(&unit)));
            }
            for (i, row) in draws[2..].iter().enumerate() {
                let g = field(&draws[0]);
                for (j, v) in [one, g, g * g, g * g * g].into_iter().enumerate() {
                    expected.push((base + 4 * i + j, p * (field(row) * v)));
                }
            }
        }
        assert_eq!(expected.len(), got.len());
        for ((i, v), (j, w)) in got.iter().zip(expected) {
            assert_eq!((*i, field(v)), (j, w));
        }
    }
    let mut copy = left.to_vec();
    copy[1] = vec![12, 34, 56, 78];
    assert_eq!(
        fold::ledger::stage_masks(proof.linear(), &copy, right),
        proof.stage_mask_column()
    );
    assert!(fold::ledger::stage_masks(proof.linear(), &samples.rotation.1, right).is_none());
    assert!(fold::ledger::stage_masks(proof.linear(), left, &right[..26]).is_none());
}

#[test]
fn pbs_rotation_boundaries() {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let shifts = [0u128, 1, 1023, 1024, 1025, 2047, 77, 1966];
    let q = 18446744069414584321u128;
    let mut pair = [0u64; 1458];
    for i in 0..728 {
        // Exercise normalization and rounding after modular addition.
        pair[i] = (q - 1) as u64;
        pair[729 + i] = (1 + q * shifts[i % shifts.len()] / 2048) as u64;
    }
    let angles = kernel::ledger_angles(&pair);
    for (i, &angle) in angles.iter().enumerate() {
        assert_eq!(angle, shifts[i % shifts.len()] as usize);
    }
    for z in [[0; 4], [1, 0, 0, 0], [17, 29, 7, 11]] {
        let v = fold::ledger::pbs(z, &angles).unwrap();
        assert_eq!(K::from_base_fn(|i| F::new(v[i])), pbs_direct(z, &angles));
    }
    let mut bad = angles;
    bad[1] = 2048;
    assert!(fold::ledger::pbs([1; 4], &bad).is_none());
}

fn check_gate_rounds(proof: &crate::v13::gate::GateProof<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |words: &[u64]| K::from_base_fn(|i| F::new(words[i]));
    let zero = ext(&[0; 4]);
    let one = ext(&[1, 0, 0, 0]);
    let [aux, _, _, row] = proof.installed().rows();
    let (r, rho, z) = proof.challenges();
    let rho = ext(rho);
    let blind = |i| ext(&aux[28000 + 4 * i..]);
    let mut total = blind(0);
    for i in 0..34 {
        total += blind(i);
    }
    let mut claim = total * rho * ext(&[1024, 0, 0, 0]);
    let mut mask = blind(0);
    let mut eq = one;
    for (i, poly) in proof.proof().polys.iter().enumerate() {
        let [a, b, c, d] = poly.map(|v| ext(&v));
        assert_eq!(claim, a + (a + b + c + d));
        let x = ext(&z[i]);
        claim = ((d * x + c) * x + b) * x + a;
        mask += x * (blind(1 + 3 * i) + x * (blind(2 + 3 * i) + x * blind(3 + 3 * i)));
        let u = ext(&r[i]);
        eq *= u * x + (one - u) * (one - x);
    }
    let affine = |e: &GateExpr| {
        e.terms.iter().fold(ext(&e.constant), |acc, (i, c)| {
            acc + ext(c) * ext(&[aux[*i], 0, 0, 0])
        })
    };
    let mut expected = [zero; 4];
    for (i, words) in proof.terminal_weights().iter().enumerate() {
        let mut weight = one;
        for (j, v) in z.iter().enumerate() {
            weight *= if i & (1 << j) == 0 {
                one - ext(v)
            } else {
                ext(v)
            };
        }
        assert_eq!(ext(words), weight);
        if let Some(g) = proof.installed().gates().get(i) {
            expected[0] += weight * affine(&g.a);
            expected[1] += weight * affine(&g.b);
            expected[3] += weight * ext(&aux[g.offset..]);
        }
        expected[2] += weight * ext(&row[4 * i..]);
    }
    assert_eq!(proof.proof().sent.map(|v| ext(&v)), expected);
    let [a, b, c, d] = expected;
    assert_eq!(claim, eq * (a * b - (c - d)) + rho * mask);
}

fn check_gate_ledger(gate: &crate::v13::gate::GateStart<'_>) {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let as_k = |w: &[u64]| K::from_base_fn(|i| F::new(w[i]));
    let zero = as_k(&[0; 4]);
    let one = as_k(&[1, 0, 0, 0]);
    let pair = gate.installed().recorded().prepared().comparisons();
    let row = gate.installed().rows()[3];
    let expected = |z: K| {
        // Index directly by absolute equation ordinal and gate number.
        let power = |mut x: K, mut n: usize| {
            let mut y = one;
            while n != 0 {
                if n & 1 != 0 {
                    y *= x;
                }
                x *= x;
                n >>= 1;
            }
            y
        };
        let mut coeff = vec![zero; 1745];
        coeff[1744] = one;
        for (branch, equation, base, width) in [
            (&pair.rotation, 0, 0, 18),
            (&pair.switching, 1 << 18, 1170, 13),
        ] {
            for i in 0..width {
                let e = equation + 3 * i + 1;
                let term = power(z, e + 2);
                let g = base + 5 * i;
                coeff[g..g + 5].copy_from_slice(&[
                    -term,
                    -term,
                    power(z, e),
                    power(z, e + 1),
                    term,
                ]);
            }
            let mut point = vec![branch.first];
            for (j, layer) in branch.layers.iter().enumerate() {
                assert_eq!(layer.rho.len(), point.len());
                let mut equality = one;
                for (a, b) in point.iter().zip(&layer.rho) {
                    let (a, b) = (as_k(a), as_k(b));
                    equality *= a * b + (one - a) * (one - b);
                }
                let term = power(z, equation + 3 * width + 2 * j + 2) * equality;
                for i in 0..width {
                    let g = base + 5 * width + 3 * (j * width + i);
                    let p = term * power(as_k(&layer.alpha), 2 * i);
                    let q = term * power(as_k(&layer.alpha), 2 * i + 1);
                    coeff[g..g + 3].copy_from_slice(&[p, p, q]);
                }
                point.clear();
                point.push(layer.mu);
                point.extend_from_slice(&layer.rho);
            }
        }
        coeff
    };
    let column = |z| {
        fold::ledger::column(
            z,
            pair.rotation.first,
            &pair.rotation.layers,
            pair.switching.first,
            &pair.switching.layers,
        )
        .unwrap()
    };
    for z in [[0; 4], [1, 0, 0, 0], gate.linear()] {
        let coeff = expected(as_k(&z));
        let mut y = as_k(&row[32276..]);
        for (i, w) in coeff.iter().enumerate() {
            y += *w * as_k(&row[4 * i..]);
        }
        let (word, sparse) = fold::ledger::claim(row, column(z)).unwrap();
        assert_eq!(as_k(&word), y);
        assert_eq!(sparse.len(), 6504);
        let mut seen = vec![false; 4 * 1745];
        for &(i, v) in &sparse {
            assert!(!seen[i]);
            seen[i] = true;
            let mut basis = [0; 4];
            basis[i % 4] = 1;
            assert_eq!(as_k(&v), coeff[i / 4] * as_k(&basis));
        }
        assert!(
            seen.iter()
                .enumerate()
                .all(|(i, &v)| v == (i / 4 < 1625 || i / 4 == 1744))
        );
        if z == gate.linear() {
            assert_eq!(gate.y(), word);
            assert_eq!(gate.gate_column(), sparse);
        }
    }
}

#[test]
fn direct_record_agrees_at_split_boundary() {
    use crate::v13::replay;
    let roots = std::array::from_fn(|i| std::array::from_fn(|j| (61 * i + j) as u8));
    let comparisons: Vec<_> = (0..47577).map(|i| (i * 31) as u8).collect();
    let stages: Vec<_> = (0..29785).map(|i| (i * 23) as u8).collect();
    let prior = vec![99; 39437];
    let emit = |n: usize, m: usize| {
        kernel::append_record(prior.clone(), &roots, &comparisons[..n], &stages[..m])
    };
    for (n, m) in [
        (33696, 21024),
        (47576, 17703),
        (47576, 17704),
        (47576, 17705),
        (47576, 29784),
    ] {
        let mut payload = roots.concat();
        payload.extend_from_slice(&comparisons[..n]);
        payload.extend_from_slice(&stages[..m]);
        let mut wire = prior.clone();
        replay::append(&mut wire, &payload).unwrap();
        let compact = emit(n, m).unwrap();
        assert_eq!(compact, wire);
        let (frames, rs) = kernel::open_replay(&compact, &prior).unwrap();
        assert_eq!(rs, roots);
        let chunks: Vec<_> = replay::read(frames).unwrap().collect();
        assert_eq!(chunks.len(), if payload.len() <= 65536 { 1 } else { 2 });
        assert_eq!(chunks.concat(), payload);
        assert_eq!(frames.len(), replay::encoded_len(256 + n + m).unwrap());
    }
    assert!(emit(47577, 29784).is_none());
    assert!(emit(47576, 29785).is_none());
    for n in [39436, 39438] {
        assert!(kernel::append_record(vec![0; n], &roots, &[], &[]).is_none());
    }
}

fn domain_point(i: usize, bits: u32) -> F {
    let mut point = F::new(1);
    let mut root = F::new(1753635133440165772);
    let mut exp = (i.reverse_bits() >> (usize::BITS - bits)) << (32 - bits);
    while exp != 0 {
        if exp & 1 == 1 {
            point *= root;
        }
        root *= root;
        exp >>= 1;
    }
    point
}

#[test]
fn nested_domain_symbols() {
    let row: Vec<_> = (0..4096u64)
        .map(|i| std::array::from_fn::<_, 8, _>(|j| [8 * i + j as u64, 0, 0, 0]))
        .collect();
    for bits in [12, 13, 15] {
        for i in 0..1 << bits {
            let (x, y) = fold::opening::response(&row, bits, i).unwrap();
            assert_eq!(x, domain_point(i, bits as u32).value());
            assert_eq!(y[0], i as u64);
        }
        assert!(fold::opening::response(&row, bits, 1 << bits).is_none());
    }
    assert!(fold::opening::response(&row, 33, 0).is_none());
    assert!(fold::opening::response::<8>(&[], 15, 0).is_none());
    assert!(fold::opening::response::<0>(&[], 12, 1).is_none());
}

#[test]
fn repeated_shift_powers() {
    let mut weights: Box<[[u64; 4]; 32768]> =
        vec![[0; 4]; 32768].into_boxed_slice().try_into().unwrap();
    let base = |x| [x, 0, 0, 0];
    let cells = [[base(7), base(11)]];
    // At position zero the domain point is one. Each repeated draw
    // contributes a separate power. The OOD point zero hits the low cell.
    let claim = fold::opening::shift(
        &mut weights,
        2,
        base(5),
        base(3),
        base(0),
        base(2),
        &cells,
        1,
        &[0, 0, 0],
    );
    assert_eq!(weights[0], base(3));
    assert_eq!(weights[1], base(9 + 27 + 81));
    assert_eq!(claim, Some(base(5 + 3 * 2 + (9 + 27 + 81) * 7)));
    for size in [0, 8193] {
        assert!(
            fold::opening::shift(
                &mut weights,
                size,
                base(0),
                base(1),
                base(1),
                base(1),
                &cells,
                1,
                &[0],
            )
            .is_none()
        );
    }
}

fn check_opened<T>(
    domain: &[u8],
    indices: &[usize],
    height: usize,
    blocks: &[T],
    path: &[Hash],
    expected: Hash,
    encode: impl Fn(&mut Vec<u8>, usize, &T),
) {
    use std::collections::{BTreeMap, BTreeSet};
    let mut proof = path.iter();
    let slots: BTreeSet<_> = indices.iter().copied().collect();
    assert_eq!(blocks.len(), slots.len());
    let mut map: BTreeMap<usize, Hash> = slots
        .into_iter()
        .zip(blocks)
        .map(|(i, block)| {
            let mut leaf = domain.to_vec();
            encode(&mut leaf, i, block);
            (i, hash(&leaf))
        })
        .collect();
    let mut oracle = Shake256::default();
    oracle.update(domain);
    let leaves = map.iter().map(|(&i, &hash)| (i, hash)).collect();
    assert!(kernel::whir_tree(
        &oracle,
        &expected,
        height,
        leaves,
        &path.to_vec()
    ));
    for level in 1..=height {
        let parents: BTreeSet<_> = map.keys().map(|i| i / 2).collect();
        map = parents
            .into_iter()
            .map(|p| {
                let mut msg = domain.to_vec();
                msg.extend([1, level as u8]);
                msg.extend((p as u32).to_le_bytes());
                for i in [2 * p, 2 * p + 1] {
                    msg.extend(
                        map.get(&i)
                            .unwrap_or_else(|| proof.next().expect("missing sibling")),
                    );
                }
                (p, hash(&msg))
            })
            .collect();
    }
    assert!(proof.next().is_none());
    assert_eq!(map, BTreeMap::from([(0, expected)]));
}

fn raw_leaf<const N: usize>(msg: &mut Vec<u8>, i: usize, cells: &[u64; N]) {
    msg.extend(if N == 4 { b"WHB1" } else { b"WHG1" });
    msg.extend(kernel::base_header().1);
    if N == 4 {
        msg.extend(0u32.to_le_bytes());
    }
    msg.extend((i as u64).to_le_bytes());
    msg.extend((N as u64).to_le_bytes());
    for x in cells {
        msg.extend(x.to_le_bytes());
    }
}

fn opened_extension<const W: usize>(
    domain: &[u8],
    indices: &[usize],
    height: usize,
    round: u32,
    proof: &crate::v13::body::Opening<W>,
    expected: Hash,
) {
    let mut hasher = Shake256::default();
    hasher.update(domain);
    let mut ids = indices.to_vec();
    ids.sort_unstable();
    ids.dedup();
    assert!(kernel::whir_authenticate(
        &hasher,
        &expected,
        height,
        round as u8,
        &ids,
        &proof.blocks,
        &proof.path
    ));
    assert!(!kernel::whir_authenticate(
        &hasher,
        &expected,
        height,
        (round + 1) as u8,
        &ids,
        &proof.blocks,
        &proof.path
    ));
    let mut other = proof.blocks.clone();
    other[0][W - 1][3] ^= 1;
    assert!(!kernel::whir_authenticate(
        &hasher,
        &expected,
        height,
        round as u8,
        &ids,
        &other,
        &proof.path
    ));
    other.pop();
    assert!(!kernel::whir_authenticate(
        &hasher,
        &expected,
        height,
        round as u8,
        &ids,
        &other,
        &proof.path
    ));
    check_opened(
        domain,
        indices,
        height,
        &proof.blocks,
        &proof.path,
        expected,
        |msg, i, block| {
            msg.extend(b"WHE1");
            msg.extend(kernel::base_header().1);
            msg.extend(round.to_le_bytes());
            msg.extend((i as u64).to_le_bytes());
            msg.extend((W as u64).to_le_bytes());
            for cell in block {
                msg.extend(4u64.to_le_bytes());
                for x in cell {
                    msg.extend(x.to_le_bytes());
                }
            }
        },
    );
}

#[test]
fn compact_paths() {
    use std::collections::BTreeSet;
    for selected in 1..256 {
        let wanted: BTreeSet<_> = (0..8).filter(|i| selected & (1 << i) != 0).collect();
        let mut draws = wanted.iter().rev().cycle().copied();
        let ordered = std::array::from_fn::<_, 16, _>(|_| draws.next().unwrap());
        let unique = kernel::whir_unique(&ordered);
        assert_eq!(unique, wanted.iter().copied().collect::<Vec<_>>());
        let mut current = wanted;
        let plan = kernel::whir_path(unique, 3);
        assert_eq!(plan.len(), 3);
        for siblings in plan {
            let missing = current
                .iter()
                .map(|&i| i ^ 1)
                .filter(|i| !current.contains(i))
                .collect::<Vec<_>>();
            assert_eq!(siblings, missing);
            current = current.into_iter().map(|i| i / 2).collect();
        }
        assert_eq!(current, BTreeSet::from([0]));
    }
    assert_eq!(
        kernel::whir_unique(&[6, 1, 7, 3, 4, 6, 1, 0, 7, 5]),
        vec![0, 1, 3, 4, 5, 6, 7]
    );
}

// Check every subset against independently constructed levels. Incomplete
// levels must not trigger any partial hash work.
#[test]
fn verifier_tree_reads() {
    use std::cell::Cell;
    use std::collections::BTreeSet;
    struct Count(Cell<usize>);
    impl kernel::ForkOracle for Count {
        fn read64(&self, input: &[u8]) -> Hash {
            assert_eq!(input.len(), 134);
            self.0.set(self.0.get() + 1);
            hash(input)
        }
        fn start(&self, _: &[u8]) {
            panic!("authentication never starts a stream");
        }
    }
    let mut layers = vec![(0u8..8).map(|b| [b; 64]).collect::<Vec<_>>()];
    for lvl in 1..=3 {
        let next = layers[lvl - 1]
            .chunks_exact(2)
            .enumerate()
            .map(|(j, pair)| {
                let mut msg = vec![1, lvl as u8];
                msg.extend((j as u32).to_le_bytes());
                msg.extend(pair[0]);
                msg.extend(pair[1]);
                hash(&msg)
            })
            .collect();
        layers.push(next);
    }
    let root = layers[3][0];
    for selected in 1..256 {
        let mut wanted: BTreeSet<_> = (0..8).filter(|i| selected & (1 << i) != 0).collect();
        let leaves: Vec<_> = wanted.iter().map(|&i| (i, layers[0][i])).collect();
        let mut calls = 0;
        let mut path = Vec::new();
        let counter = Count(Cell::new(0));
        let run = |proof: &Vec<_>, count: usize| {
            counter.0.set(0);
            let valid = kernel::whir_tree(&counter, &root, 3, leaves.clone(), proof);
            assert_eq!(counter.0.get(), count);
            valid
        };
        for level in &layers[..3] {
            for &i in &wanted {
                if !wanted.contains(&(i ^ 1)) {
                    assert!(!run(&path, calls));
                    path.push(level[i ^ 1]);
                }
            }
            wanted = wanted.into_iter().map(|i| i / 2).collect();
            calls += wanted.len();
        }
        assert!(run(&path, calls));
        for i in 0..path.len() {
            path[i][0] ^= 1;
            assert!(!run(&path, calls));
            path[i][0] ^= 1;
        }
        path.push([0; 64]);
        assert!(!run(&path, calls));
    }
}

// Compare the verifier exchange with the prover and independent byte replay.
fn check_exchange<const K: usize, const N: usize, const T: usize>(
    oracle: &Shake256,
    start: Vec<u8>,
    dest: u8,
    stage: &crate::v13::body::Stage<K>,
    bits: u32,
    point: [u64; 4],
    ordered: &[usize],
    gamma: [u64; 4],
    trials: usize,
    post: &[u8],
) {
    let out = kernel::whir_exchange::<_, _, K, N, T>(
        oracle,
        start,
        include_bytes!("../../scalar.bin"),
        dest,
        stage,
        (1 << bits) - 1,
    )
    .unwrap();
    assert_eq!(out.point, point);
    assert_eq!(out.ordered.as_slice(), ordered);
    assert_eq!(out.gamma, gamma);
    assert_eq!(out.trials, trials);
    assert_eq!(out.post, post);
}

#[test]
fn verifier_checks_one_nonce_before_drawing() {
    use std::cell::RefCell;
    struct Stream(bool, RefCell<Vec<usize>>);
    impl kernel::ChallengeOracle for Stream {
        fn bytes<const N: usize>(&self, _: &[u8]) -> [u8; N] {
            self.1.borrow_mut().push(N);
            [0x91; N]
        }
    }
    impl kernel::ForkOracle for Stream {
        fn read64(&self, input: &[u8]) -> Hash {
            self.1.borrow_mut().push(64);
            assert_eq!(&input[..11], b"WHIR-POW-v2");
            assert_eq!(&input[11..43], &[0x91; 32]);
            assert_eq!(&input[43..], &u64::MAX.to_le_bytes());
            let mut d = [0; 64];
            d[2] = if self.0 { 63 } else { 64 };
            d
        }
        fn start(&self, _: &[u8]) {
            panic!("one hash per nonce");
        }
    }
    for pass in [false, true] {
        let stream = Stream(pass, RefCell::new(Vec::new()));
        let run = kernel::whir_draw::<_, 24, 3>(&stream, vec![7; 32], u64::MAX, 8191);
        assert_eq!(run.is_some(), pass);
        if let Some((_, ids)) = run {
            assert_eq!(ids, [0x1191; 3]);
            assert_eq!(stream.1.into_inner(), [32, 64, 24]);
        } else {
            assert_eq!(stream.1.into_inner(), [32, 64]);
        }
    }
}

#[test]
fn quadratic_wire_and_retry_paths() {
    let math = crate::v13::gate::Arithmetic;
    let descriptor = include_bytes!("../../scalar.bin");
    struct Count(std::cell::Cell<usize>);
    impl kernel::LiveXof<()> for Count {
        fn open(&self, _: &[u8], _: &[u8; 34]) {}
        fn trial(&self, _: &mut ()) -> [u8; 8] {
            self.0.set(self.0.get() + 1);
            [255; 8]
        }
        fn absorb(&self, _: &mut (), _: &[u8; 8]) {}
        fn digest(&self, _: ()) -> Hash {
            panic!("no digest after retry exhaustion");
        }
    }
    let count = Count(std::cell::Cell::new(0));
    let empty = [[[0; 4]; 3]; 1];
    for j in 0..4 {
        let mut wrong = [0; 4];
        wrong[j] = 1;
        assert!(kernel::whir_checks(&count, &math, descriptor, 0, &empty, vec![], wrong).is_none());
    }
    assert_eq!(count.0.get(), 0);
    assert!(kernel::whir_checks(&count, &math, descriptor, 0, &empty, vec![], [0; 4]).is_none());
    assert_eq!(count.0.get(), 9);
    let oracle = Domain::Online(7, [3; 32]).shake();
    let run = |poly: [[[u64; 4]; 3]; 1]| {
        kernel::whir_checks(&oracle, &math, descriptor, 0, &poly, vec![], [0; 4]).unwrap()
    };
    let first = run(empty);
    let mut other = empty;
    other[0][2][3] = 0xffff_ffff_0000_0001;
    let second = run(other);
    assert_eq!(first.claim, [0; 4]);
    assert_eq!(second.claim, [0; 4]);
    assert_ne!(first.post, second.post);
    assert_ne!(first.alphas, second.alphas);
}

#[test]
fn terminal_field_boundaries() {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};

    const P: u64 = 0xffff_ffff_0000_0001;
    let math = crate::v13::gate::Arithmetic;
    let ext = |x: [u64; 4]| K::from_base_fn(|i| F::new(x[i] % P));
    let base = |x| ext([x, 0, 0, 0]);
    let words = |x: K| std::array::from_fn(|i| x.as_base_slice()[i].value());
    let edges = [0, 1, 2, 0xffff_ffff, P - 1, P, P + 1, u64::MAX];
    let data = |i: usize| std::array::from_fn(|j| edges[(i + 3 * j) % edges.len()]);
    let row = std::array::from_fn(|i| data(i ^ (i >> 3)));
    let weights = std::array::from_fn(|i| data(i * i + i + 2));
    let dot = row
        .iter()
        .zip(&weights)
        .fold(base(0), |s, (&a, &b)| s + ext(a) * ext(b));
    let mut claim = words(dot);
    assert!(kernel::whir_dot64(&math, &row, &weights, claim));
    claim[1] ^= 1;
    assert!(!kernel::whir_dot64(&math, &row, &weights, claim));

    for (j, point) in edges.into_iter().enumerate() {
        // Evaluate from the full multilinear basis, independently of the in-place fold.
        let mut x = base(point);
        let mut basis = vec![base(1)];
        for _ in 0..6 {
            for i in 0..basis.len() {
                let a = basis[i];
                basis[i] = a * (base(1) - x);
                basis.push(a * x);
            }
            x *= x;
        }
        let expected = basis
            .iter()
            .zip(row)
            .fold(base(0), |a, (&w, c)| a + w * ext(c));
        assert_eq!(kernel::whir_eval64(&math, row, point), words(expected));
        for i in 0..8 {
            let (a, b, alpha) = (data(i), data(i + 3), data(j + 2));
            let folded = kernel::whir_pair(&math, a, b, alpha, point);
            let slope = (ext(a) - ext(b)) * base(point);
            assert_eq!(base(2) * ext(folded), ext(a) + ext(b) + ext(alpha) * slope);
        }
    }
}

#[test]
fn opened_block_width_and_domain_bounds() {
    let math = crate::v13::gate::Arithmetic;
    let row = [[u64::MAX; 4]; 8];
    let alphas = [[u64::MAX; 4]; 3];
    let run = |bits, i| kernel::whir_fold(&math, row, bits, i, &alphas);
    assert!(run(15, 32767).is_some());
    assert!(run(15, 32768).is_none());
    assert!(run(16, 0).is_none());
    assert!(run(usize::MAX, 0).is_none());
    assert!(run(0, usize::MAX).is_none());
    assert!(kernel::whir_fold(&math, row, 15, 0, &[[0; 4]; 2]).is_none());
    assert!(kernel::whir_fold(&math, row, 15, 0, &[[0; 4]; 65]).is_none());
    for bits in [12, 13, 14, 15, 16, 17] {
        for i in [0, 1, 2, 17, (1 << bits) - 1] {
            let x = crate::v13::fold::opening::coset_point(i, bits).unwrap();
            let y = crate::v13::fold::opening::inverse_point(i, bits).unwrap();
            assert_eq!(x, domain_point(i, bits as u32).value());
            assert_eq!((F::new(x) * F::new(y)).value(), 1);
        }
    }
}

#[test]
fn shifted_claim_keeps_duplicate_draws_in_order() {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};

    const P: u64 = 0xffff_ffff_0000_0001;
    let math = crate::v13::gate::Arithmetic;
    let ext = |x: [u64; 4]| K::from_base_fn(|i| F::new(x[i] % P));
    let words = |x: K| std::array::from_fn(|i| x.as_base_slice()[i].value());
    let ood = [P + 2, u64::MAX, 4, 7];
    let mut round = kernel::WhirRound {
        reply: kernel::WhirReply {
            post: Vec::new(),
            point: [0; 4],
            ordered: [0; 106],
            gamma: [13, 11, 7, 17],
            trials: 1,
        },
        alphas: [[0; 4]; 2],
        claim: [1, 5, 9, 7],
        check_trials: 2,
        unique: Vec::new(),
    };
    let run = |r: &kernel::WhirRound<2, 106>, values: &Vec<_>| {
        kernel::whir_shift_claim(&math, r, ood, values)
    };
    assert_eq!(run(&round, &Vec::new()), None);
    let mut values = Vec::new();
    for len in 1..=106 {
        round.unique.push(2 * len);
        values.push([len as u64, 65537, P, 91]);
        let mut expected = ext(round.claim) + ext(ood) * ext(round.reply.gamma);
        let mut power = ext(round.reply.gamma);
        for (i, pos) in round.reply.ordered.iter_mut().enumerate() {
            let j = (105 - i) % len;
            *pos = 2 * (j + 1);
            power *= ext(round.reply.gamma);
            expected += power * ext(values[j]);
        }
        assert_eq!(run(&round, &values), Some(words(expected)));
        for absent in [0, 3, 2 * len + 1, usize::MAX] {
            round.reply.ordered[105] = absent;
            assert_eq!(run(&round, &values), None);
        }
    }
    round.reply.ordered[105] = 2;
    values.pop();
    assert_eq!(run(&round, &values), None);
}

#[test]
fn compact_public_weights_in_challenge_order() {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};

    const P: u64 = 0xffff_ffff_0000_0001;
    let math = crate::v13::gate::Arithmetic;
    let ext = |x: [u64; 4]| K::from_base_fn(|i| F::new(x[i] % P));
    let words = |x: K| std::array::from_fn(|i| x.as_base_slice()[i].value());
    let data = |i: usize| {
        [
            i as u64,
            P - 1 - i as u64,
            2 * i as u64 + 1,
            (i ^ 83) as u64,
        ]
    };
    let all = kernel::whir_alphas(
        &[data(0), data(1)],
        &[data(2), data(3), data(4)],
        &[data(5), data(6), data(7)],
        data(8),
    );
    assert_eq!(all, std::array::from_fn(data));
    let mut input: Box<[[u64; 4]; 32768]> = (0..32768)
        .map(|j| data(83 * j + j * j))
        .collect::<Vec<_>>()
        .into_boxed_slice()
        .try_into()
        .unwrap();
    // Explicit multilinear basis for each disjoint 512-element segment.
    let one = ext([1, 0, 0, 0]);
    let mut basis = vec![one];
    for alpha in all {
        let x = ext(alpha);
        for j in 0..basis.len() {
            let y = basis[j];
            basis[j] = y * (one - x);
            basis.push(y * x);
        }
    }
    let expected: Vec<_> = input
        .chunks_exact(512)
        .map(|segment| {
            words(
                segment
                    .iter()
                    .zip(&basis)
                    .fold(ext([0; 4]), |a, (&x, &y)| a + ext(x) * y),
            )
        })
        .collect();
    assert!(kernel::whir_compact(&math, &mut input, &all));
    input[64..].fill([u64::MAX; 4]);
    assert_eq!(kernel::whir_weights64(&input).as_slice(), expected);
}

#[test]
fn compact_shift_matches_explicit_boolean_weights() {
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};

    const P: u64 = 0xffff_ffff_0000_0001;
    let math = crate::v13::gate::Arithmetic;
    let ext = |x: [u64; 4]| K::from_base_fn(|i| F::new(x[i] % P));
    let words = |x: K| std::array::from_fn(|i| x.as_base_slice()[i].value());
    let one = ext([1, 0, 0, 0]);
    let power = [9, 11, 7, P - 1];
    let all = std::array::from_fn(|i| [P - i as u64 - 1, 3 * i as u64 + 2, i as u64, 17]);
    let mut scratch: Box<[[u64; 4]; 32768]> = vec![[u64::MAX; 4]; 32768]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let mut expected = vec![one; 64];
    scratch[..64].fill(words(one));
    for start in [2, 5, 8, 9] {
        for z in [
            [0; 4],
            [1, 0, 0, 0],
            [P - 1, 0, 0, 0],
            [17, 0, 0, 0],
            [3, 7, 11, 31],
        ] {
            let mut full = vec![ext(power)];
            let mut point = ext(z);
            for _ in start..15 {
                for j in 0..full.len() {
                    let old = full[j];
                    full[j] = old * (one - point);
                    full.push(old * point);
                }
                point *= point;
            }
            for &alpha in &all[start..] {
                full = full
                    .chunks_exact(2)
                    .map(|pair| pair[0] + ext(alpha) * (pair[1] - pair[0]))
                    .collect();
            }
            assert_eq!(full.len(), 64);
            for (w, delta) in expected.iter_mut().zip(full) {
                *w += delta;
            }
            kernel::whir_propagate(&math, &mut scratch, &all, start, z, power, z[1..] == [0; 3]);
            assert_eq!(
                kernel::whir_weights64(&scratch).as_slice(),
                expected.iter().copied().map(words).collect::<Vec<_>>()
            );
        }
    }
}

#[test]
fn public_gate_diagonal_matches_the_six_openings() {
    use crate::v13::fold::opening::{gate_diagonal, gate_equality};
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    const P: u64 = 0xffff_ffff_0000_0001;
    let ext = |x: [u64; 4]| K::from_base_fn(|i| F::new(x[i] % P));
    let zero = ext([0; 4]);
    let one = ext([1, 0, 0, 0]);
    let words = |x: K| std::array::from_fn(|i| x.as_base_slice()[i].value());
    let r = std::array::from_fn(|i| [i as u64, 5, 7, 11]);
    let z = std::array::from_fn(|i| [3, 2 * i as u64, 9, 13]);
    let eq = r.iter().zip(z).fold(one, |a, (&x, y)| {
        a * ((one - ext(x)) * (one - ext(y)) + ext(x) * ext(y))
    });
    assert_eq!(gate_equality(&r, &z), words(eq));
    let sent = [
        [P + 7, 0, 2, 1],
        [u64::MAX, 4, 18, 3],
        [5, 2, 17, 8],
        [P, 6, 2, 22],
    ];
    let [a, b, c, d] = sent.map(ext);
    let y = [P + 11, 3, 1, u64::MAX];
    let constants = [[3, 5, 7, 23], [2, 9, 4, 51], [7, 7, 2, 12]];
    let [ledger, left, right] = constants.map(ext);
    let initial = ext([2, 10, 5, 8]);
    let last = ext([0, 7, 9, 21]);
    for rho in [one, ext([0, 5, 2, 6]), ext([P - 1, 9, 12, 3])] {
        let scaled = [
            -(ledger + ext(y)) * rho,
            (a - left) * rho,
            (b - right) * rho,
            d * rho,
            last - eq * (a * b - (c - d)),
            initial,
        ];
        for fold in [zero, one, ext([7, 3, 41, 16])] {
            let mut want = zero;
            let mut power = one;
            for entry in scaled {
                want += power * entry;
                power *= fold;
            }
            let got = gate_diagonal(
                words(fold),
                words(rho),
                words(eq),
                y,
                &sent,
                words(initial),
                words(last),
                &constants,
            );
            assert_eq!(ext(got) * rho, want);
            assert_eq!(got, words(ext(got)));
        }
    }
}

#[test]
fn instance_claim_flags_restore_exactly_the_available_upper_limbs() {
    const P: u64 = 0xffff_ffff_0000_0001;
    let values = [0, 1, u64::MAX - P, u64::MAX - P + 1, P - 1];
    for offset in 0..values.len() {
        let claims = std::array::from_fn(|i| {
            std::array::from_fn(|j| values[(4 * i + j + offset) % values.len()])
        });
        for flags in (0..16).map(|bit| 1u16 << bit).chain([0, 0xaaaa, 0xffff]) {
            let got = kernel::whir_represent_claims(&claims, flags);
            for (i, row) in claims.iter().enumerate() {
                for (j, &x) in row.iter().enumerate() {
                    let want = if flags & (1 << (4 * i + j)) != 0 {
                        x.checked_add(P).unwrap_or(x)
                    } else {
                        x
                    };
                    assert_eq!(got[i][j], want);
                    assert_eq!(got[i][j] % P, x);
                }
            }
        }
    }
}

#[test]
fn public_ledger_uses_absolute_equation_numbers() {
    use crate::v13::fold::ledger::public_constant;
    use algebra::{AbstractExtensionField, GoldilocksExtension4 as K};
    let ext = |x: [u64; 4]| K::from_base_fn(|i| F::new(x[i]));
    let one = [1, 0, 0, 0];
    let rows = [
        (0, [3, 1, 15, 7]),
        (1, [0, u64::MAX, 0, 1]),
        (5, [3, 7, 6, 9]),
        (262_330, [4, 0, 0, 3]),
        (262_331, [9, 4, 6, 1]),
        (4_194_303, [6, 3, 9, 10]),
    ];
    for z in [[0; 4], one, [9, 4, 5, 6], [u64::MAX; 4]] {
        assert_eq!(public_constant(z, &[]), Some([0; 4]));
        for first in 0..rows.len() {
            let terms = &rows[first..];
            let mut want = ext([0; 4]);
            for &(idx, c) in terms {
                let mut scale = ext(one);
                let mut base = ext(z);
                let mut n = idx + 1;
                while n != 0 {
                    if n & 1 == 1 {
                        scale *= base;
                    }
                    base *= base;
                    n >>= 1;
                }
                want += scale * ext(c);
            }
            assert_eq!(ext(public_constant(z, terms).unwrap()), want);
        }
    }
    for invalid in [
        &[(4194304, one)][..],
        &[(usize::MAX, one)],
        &[(4, one), (4, one)],
        &[(4, one), (3, one)],
    ] {
        assert!(public_constant(one, invalid).is_none());
    }
}
