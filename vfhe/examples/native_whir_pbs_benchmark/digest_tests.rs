//! Exercise the verifier observer with tiny, independently hashed paths.
//! The sibling at each level stays opaque, as in a sparse multiproof.
use super::*;
use crate::{Backend, ClassicalProfile, E6, F, Hash, HashSuite, Role, Shake256Hash, Specification};

fn parameters(blowup: usize) -> Bundle<E6> {
    let cfg = crate::pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let roles = cfg.variables(8).unwrap().map(|num_vars| Role {
        num_vars,
        width: 8,
        queries: crate::unit_column_queries(blowup, true).unwrap(),
        left_vars: None,
        block_width: None,
    });
    ClassicalProfile::new_atomic_columns::<F, E6>(Specification {
        backend: Backend::Whir,
        roles,
        blowup,
        fragment_vars: None,
    })
    .unwrap()
    .with_hash_suite(HashSuite::Shake256)
    .whir_parameters::<F, E6>()
    .unwrap()
    .with_batchfold()
    .unwrap()
    .with_unit_columns()
    .unwrap()
}

fn setup() -> Bundle<E6> {
    parameters(4)
}

// Generate the input using the sibling FormalProof4FHE script
// scripts/HayatePlan.lean --suite. All rows must match, in order.
#[test]
#[ignore = "requires HAYATE_AUDIT_FIXTURES from HayatePlan.lean --suite"]
fn pq128_plans_match_lean() {
    let path = std::env::var_os("HAYATE_AUDIT_FIXTURES").expect("set HAYATE_AUDIT_FIXTURES");
    let all = std::fs::read_to_string(path).expect("read Lean plans");
    let (plans, _) = all
        .split_once("--parameters--\n")
        .expect("missing parameters");
    let mut cases = plans.split_terminator(".\n");
    for blowup in [2, 4, 8] {
        let bundle = parameters(blowup);
        let queries = &bundle.roles()[0].whir().queries;
        assert_eq!(bundle.roles()[2].whir().queries, queries[..3]);
        for gates in [1, 2, 3, 1024] {
            for layout in [16, 17] {
                let name = format!("layout {layout} {blowup} {gates}");
                let case = cases.next().expect("missing layout");
                let (header, rows) = case.split_once('\n').expect("missing request list");
                assert_eq!(header, name);
                let expected = crate::audit::verifier_draws(layout == 17, gates, 6, queries);
                assert!(crate::audit::check_plan(&expected, rows), "{name}");
            }
        }
    }
    assert_eq!(cases.next(), None);
}

#[test]
#[ignore = "requires HAYATE_AUDIT_FIXTURES from HayatePlan.lean --suite"]
fn pq128_parameters_match_lean() {
    let path = std::env::var_os("HAYATE_AUDIT_FIXTURES").expect("set HAYATE_AUDIT_FIXTURES");
    let all = std::fs::read_to_string(path).expect("read Lean parameters");
    let (_, data) = all
        .split_once("--parameters--\n")
        .expect("missing parameters");
    let mut lines = data.split("--parents--\n").next().unwrap().lines();
    for blowup in [2, 4, 8] {
        let trusted = Trusted::new(&parameters(blowup));
        assert_eq!(trusted.contexts.len(), 8);
        let mut contexts: [Option<&[u8]>; 8] = [None; 8];
        for (key, item) in &trusted.contexts {
            let i = match item {
                Item::Profile => 0,
                Item::Matrix(role @ 0..=3) => 1 + role,
                Item::Parameters(true) => 5,
                Item::LiftParameters => 6,
                Item::Parameters(false) => 7,
                _ => panic!("unexpected hash input in parameter set"),
            };
            assert!(contexts[i].replace(key).is_none());
        }
        for (i, native) in contexts.iter().enumerate() {
            let lean = lines
                .next()
                .expect("missing parameter")
                .split_whitespace()
                .map(|x| x.parse::<u8>().expect("parameter byte"))
                .collect::<Vec<_>>();
            let native = native.expect("incomplete trusted parameters");
            if lean != native {
                let n = lean.iter().zip(native).take_while(|(a, b)| a == b).count();
                panic!(
                    "B={blowup}, parameter {i} differs at byte {n}, lengths {} and {}, Lean {:?}, Rust {:?}",
                    lean.len(),
                    native.len(),
                    &lean[n..lean.len().min(n + 16)],
                    &native[n..native.len().min(n + 16)]
                );
            }
        }
    }
    assert_eq!(lines.next(), None);
}

#[test]
#[ignore = "requires HAYATE_AUDIT_FIXTURES from HayatePlan.lean --suite"]
fn pq128_typed_parent_matches_lean() {
    use helper::{FiatShamirTranscript, classical_transcript::audit};
    use std::sync::{Arc, Mutex};

    let path = std::env::var_os("HAYATE_AUDIT_FIXTURES").expect("set HAYATE_AUDIT_FIXTURES");
    let all = std::fs::read_to_string(path).expect("read Lean parent headers");
    let (_, data) = all.split_once("--parents--\n").expect("missing parents");
    let mut lines = data.split_once("--wires--\n").unwrap().0.lines();
    for blowup in [2, 4, 8] {
        let bundle = parameters(blowup);
        let profile = bundle.profile();
        let mut row = lines.next().expect("missing header").split_whitespace();
        let offset = row
            .next()
            .unwrap()
            .parse::<usize>()
            .expect("identifier offset");
        let mut lean: Vec<_> = row.map(|x| x.parse::<u8>().expect("header byte")).collect();
        assert_eq!(&lean[offset..offset + 64], &[0; 64]);
        lean[offset..offset + 64].copy_from_slice(&profile.id().0);

        // Observe the exact XOF input, including the request frame.
        let inputs = Arc::new(Mutex::new(Vec::new()));
        let observed = inputs.clone();
        let guard =
            audit::observe(move |input| observed.lock().unwrap().push(input.to_vec())).unwrap();
        let mut parent = profile.parent_transcript::<F>().unwrap();
        parent.get_challenge_bytes(b"profile header probe", &mut [0u8; 8]);
        drop(guard);
        let captured = inputs.lock().unwrap();
        assert_eq!(captured.len(), 1);
        let native = &captured[0];
        if *native != lean {
            let n = lean.iter().zip(native).take_while(|(a, b)| a == b).count();
            panic!(
                "B={blowup} typed parent differs at byte {n}, lengths {} and {}",
                lean.len(),
                native.len()
            );
        }
    }
    assert_eq!(lines.next(), None);
}

fn put(log: &mut Digests, input: &[u8]) -> Digest512 {
    let mut h = Shake256Hash::new();
    h.update_hash_value(input);
    let id = h.output_reset();
    log.record(input, id);
    id
}

fn path(log: &mut Digests, mut current: Digest512, depth: usize, mut index: usize) -> Digest512 {
    for height in 1..=depth {
        let mut pair = [Digest512([0; 64]); 2];
        pair[index & 1] = current;
        index >>= 1;
        let mut node = vec![1, height as u8];
        node.extend((index as u32).to_le_bytes());
        node.extend(pair[0].0);
        node.extend(pair[1].0);
        current = put(log, &node);
    }
    current
}

fn bind(
    log: &mut Digests,
    label: &[u8],
    context: Digest512,
    root: Digest512,
    slot: u32,
    count: u32,
) -> Digest512 {
    let mut data = (label.len() as u64).to_le_bytes().to_vec();
    data.extend(label);
    data.extend(context.0);
    data.extend(root.0);
    if count > 1 {
        data.extend(slot.to_le_bytes());
        data.extend(count.to_le_bytes());
    }
    put(log, &data)
}

#[test]
fn rejects_changes_to_roots_profile_positions_and_group_slots() {
    let _scope = super::super::TEST_SCOPE.lock().unwrap();
    let bundle = setup();
    let trusted = Trusted::new(&bundle);
    let mut log = Digests::default();
    let mut contexts = [Digest512::default(); 3];
    let mut matrices = [Digest512::default(); 4];
    for (msg, kind) in &trusted.contexts {
        let id = put(&mut log, msg);
        match kind {
            Item::Matrix(i) => matrices[*i] = id,
            Item::LiftParameters => contexts[0] = id,
            Item::Parameters(true) => contexts[1] = id,
            Item::Parameters(false) => contexts[2] = id,
            Item::Profile => assert_eq!(id, bundle.profile().id()),
            _ => {}
        }
    }
    let mut queries = Queries::default();
    let mut key = None;
    let mut base = None;
    let mut first_key = None;
    for (phase, depth) in crate::tree_heights(4).into_iter().enumerate() {
        let ctx = contexts[if phase == 0 {
            0
        } else if phase <= 3 {
            1
        } else {
            2
        }];
        let round = if phase <= 3 { phase } else { phase - 4 };
        let tag = match phase {
            0 => b"LWH1",
            4 => b"WHG1",
            _ => b"WHE1",
        };
        let mut bytes = tag.to_vec();
        bytes.extend(ctx.0);
        if round > 0 {
            bytes.extend((round as u32).to_le_bytes());
        }
        bytes.extend(3u64.to_le_bytes());
        let width = [1, 16, 16, 16, 2, 8, 4][phase];
        bytes.extend((width as u64).to_le_bytes());
        for _ in 0..width {
            if round > 0 {
                bytes.extend(6u64.to_le_bytes());
                bytes.extend([0; 48]);
            } else {
                bytes.extend(0u64.to_le_bytes());
            }
        }
        let leaf = put(&mut log, &bytes);
        let root = path(&mut log, leaf, depth, 3);
        if phase == 0 {
            base = Some((root, bind(&mut log, LIFT, ctx, root, 0, 1)));
        } else if phase == 4 {
            key = Some(root);
            first_key = Some(bind(&mut log, PLAIN, ctx, root, 0, 2));
        } else {
            queries.roots.push((phase - 1, Some((round as u8, root))));
        }
        // Draws with different high bits lead to the same physical path.
        queries.draws.push(vec![3, 3 + (1u64 << depth)]);
    }
    let id = bundle.profile().id();
    let parent = (&id.0, trusted.profile.as_slice());
    let rejects = |log: &Digests, q: &Queries| {
        assert!(std::panic::catch_unwind(|| log.check(q, &bundle, parent)).is_err());
    };
    rejects(&log, &queries);
    let second_key = bind(&mut log, PLAIN, contexts[2], key.unwrap(), 1, 2);
    let opened = log.check(&queries, &bundle, parent);
    assert!(opened.matrices([matrices[0], matrices[2]].into_iter()));
    for wrong in [
        [matrices[2], matrices[0]],
        [matrices[0], matrices[1]],
        [contexts[0], contexts[2]],
    ] {
        assert!(!opened.matrices(wrong.into_iter()));
    }
    use crate::audit::messages::{Instance, Table};
    let (tree, bound) = base.unwrap();
    let mut instances = [
        Instance {
            lift: true,
            context: contexts[0],
            tables: vec![Table {
                tree,
                bound,
                slot: 0,
                count: 1,
                rows: 1,
            }],
        },
        Instance {
            lift: false,
            context: contexts[2],
            tables: [first_key.unwrap(), second_key]
                .into_iter()
                .enumerate()
                .map(|(slot, bound)| Table {
                    tree: key.unwrap(),
                    bound,
                    slot,
                    count: 2,
                    rows: 1,
                })
                .collect(),
        },
    ];
    assert!(opened.matches(&instances));
    instances[1].tables[0].bound = second_key;
    assert!(!opened.matches(&instances));
    instances[1].tables[0].bound = first_key.unwrap();
    instances[1].tables[1].slot = 0;
    assert!(!opened.matches(&instances));
    instances[1].tables[1].slot = 1;
    instances[0].tables[0].rows = 2;
    assert!(!opened.matches(&instances));
    instances[0].tables[0].rows = 1;
    instances[0].context = contexts[1];
    assert!(!opened.matches(&instances));
    instances[0].context = contexts[0];
    assert!(opened.matches(&instances));
    queries.draws[3][0] ^= 1;
    rejects(&log, &queries);
    queries.draws[3][0] ^= 1;
    queries.roots.swap(0, 1);
    rejects(&log, &queries);
    queries.roots.swap(0, 1);
    let first = queries.roots[0].1;
    queries.roots[0].1 = Some((1, key.unwrap()));
    rejects(&log, &queries);
    queries.roots[0].1 = first;
    assert!(
        std::panic::catch_unwind(|| log.check(&queries, &bundle, (&[0; 64], parent.1))).is_err()
    );
    let mut profile = trusted.profile.clone();
    profile[0] ^= 1;
    assert!(
        std::panic::catch_unwind(|| log.check(&queries, &bundle, (parent.0, &profile))).is_err()
    );
    // An otherwise correct tree cannot use a different inner profile.
    *log.inputs
        .get_mut(&contexts[1])
        .unwrap()
        .last_mut()
        .unwrap() ^= 1;
    rejects(&log, &queries);
}

#[test]
fn location_tags_must_match_even_for_hash_consistent_paths() {
    let _scope = super::super::TEST_SCOPE.lock().unwrap();
    let trusted = Trusted::new(&setup());
    let mut log = Digests::default();
    let msg = trusted
        .contexts
        .iter()
        .find(|(_, item)| matches!(item, Item::Parameters(false)))
        .unwrap()
        .0;
    let context = put(&mut log, msg);
    let mut bytes = b"WHB1".to_vec();
    bytes.extend(context.0);
    bytes.extend(0u32.to_le_bytes());
    bytes.extend(2u64.to_le_bytes());
    bytes.extend(1u64.to_le_bytes());
    bytes.extend(42u64.to_le_bytes());
    let leaf = put(&mut log, &bytes);
    let correct = path(&mut log, leaf, 3, 2);
    let wrong = path(&mut log, leaf, 3, 3);
    let map = log
        .inputs
        .iter()
        .map(|(k, v)| (*k, parse(v, 6, &trusted)))
        .collect();
    let check = |root, depth| Opened::default().visit(&map, root, depth, 0);
    assert!(check(correct, 3));
    assert!(std::panic::catch_unwind(|| check(wrong, 3)).is_err());
    assert!(std::panic::catch_unwind(|| check(correct, 2)).is_err());
    bytes[80] = 2;
    bytes.extend(0u64.to_le_bytes());
    assert!(std::panic::catch_unwind(|| parse(&bytes, 6, &trusted)).is_err());
}
