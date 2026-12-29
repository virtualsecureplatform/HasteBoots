#![cfg(feature = "hash-audit")]
use pcs::utils::hash::{Digest512, Hash, Shake256Hash, audit};
use sha2::{Digest, Sha512};
use std::sync::{Arc, Mutex};

static SCOPE: Mutex<()> = Mutex::new(());

#[test]
fn standard_hash_outputs_follow_workers_and_exclusive_scope() {
    let _exclusive = SCOPE.lock().unwrap();
    let outputs = Arc::new(Mutex::new(Vec::new()));
    let observed = Arc::clone(&outputs);
    let guard = audit::observe(move |output| observed.lock().unwrap().push(output)).unwrap();
    assert!(audit::observe(|_| {}).is_err());
    let mut parent = Sha512::default();
    parent.update_hash_value(b"standard hash audit scope");
    let child = parent.clone();
    let result = std::thread::spawn(move || {
        let mut child = child;
        child.update_hash_value(b" child");
        let mut fresh = Sha512::default();
        fresh.update_hash_value(b"fresh worker hash");
        (child.output_reset(), fresh.output_reset())
    })
    .join()
    .unwrap();
    assert_eq!(
        result,
        (
            Digest512(Sha512::digest(b"standard hash audit scope child").into()),
            Digest512(Sha512::digest(b"fresh worker hash").into())
        )
    );
    assert_eq!(*outputs.lock().unwrap(), vec![result.0, result.1]);
    drop(guard);
    parent.output_reset();
    let mut later = Sha512::default();
    later.update_hash_value(b"fresh worker hash");
    later.output_reset();
    assert_eq!(outputs.lock().unwrap().len(), 2);
}

#[test]
fn shake_inputs_preserve_clones_resets_and_scope_boundaries() {
    use sha3::{
        Shake256,
        digest::{ExtendableOutput, Update, XofReader},
    };
    let _exclusive = SCOPE.lock().unwrap();
    let calls = Arc::new(Mutex::new(Vec::new()));
    let install = || {
        let calls = Arc::clone(&calls);
        audit::observe_with_shake_inputs(
            |_| {},
            move |input, output| {
                let mut expected = [0u8; 64];
                let mut h = Shake256::default();
                h.update(input);
                h.finalize_xof().read(&mut expected);
                assert_eq!(output, Digest512(expected));
                calls.lock().unwrap().push(input.to_vec());
            },
        )
        .unwrap()
    };

    let mut stale = Shake256Hash::default();
    stale.update_hash_value(b"before");
    let guard = install();
    stale.update_hash_value(b"after");
    stale.output_reset();
    assert!(calls.lock().unwrap().is_empty());

    let mut parent = Shake256Hash::default();
    parent.update_hash_value(b"parent");
    let mut clone = parent.clone();
    let child = std::thread::spawn(move || {
        clone.update_hash_value(b" child");
        clone.output_reset()
    })
    .join()
    .unwrap();
    let root = parent.output_reset();
    assert_ne!(child, root);
    parent.output_reset();
    let mut right = [0u8; 134];
    right[0..2].copy_from_slice(&[1, 3]);
    right[2..6].copy_from_slice(&17u32.to_le_bytes());
    right[6..70].copy_from_slice(&child.0);
    right[70..].copy_from_slice(&root.0);
    Shake256Hash::hash_internal_node(3, 17, &child, &root);
    parent.update_hash_value(b"old");
    drop(guard);
    let _next = install();
    parent.update_hash_value(b"session");
    parent.output_reset();
    parent.update_hash_value(b"new");
    parent.output_reset();
    assert_eq!(
        *calls.lock().unwrap(),
        [
            b"parent child".to_vec(),
            b"parent".to_vec(),
            vec![],
            right.to_vec(),
            b"new".to_vec()
        ]
    );
}
