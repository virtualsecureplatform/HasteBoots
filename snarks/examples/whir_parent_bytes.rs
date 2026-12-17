//! Capture the first fork query with synthetic public fields. This is a
//! serialization fixture, with no key generation or proof validity claim.
use algebra::{Field, Goldilocks as F};
use helper::classical_transcript::{ClassicalTranscript, audit};
use pcs::{matrix_weighted::Commitment, utils::hash::Digest512};
use std::{
    io::{self, Write},
    sync::Once,
};

fn digest(seed: u8) -> Digest512 {
    Digest512([seed; 64])
}

fn roots(seed: u8, n: usize) -> Vec<Commitment<Digest512>> {
    (0..n).map(|_| Commitment { root: digest(seed) }).collect()
}

fn main() {
    let first = Once::new();
    let _guard =
        audit::observe(move |bytes| first.call_once(|| io::stdout().write_all(bytes).unwrap()))
            .unwrap();
    let mut tr = ClassicalTranscript::new(b"HasteBoots typed classical prime v1", &[42; 64]);
    tr.append_bytes(
        b"typed prime field",
        &0xffff_ffff_0000_0001u128.to_le_bytes(),
    );
    tr.append_bytes(b"classical challenge schedule", b"atomic NTT row phase v2");
    tr.append_bytes(b"classical trusted profile", &[2, 7, 8]);
    tr.append_message(b"HasteBoots merkle hash suite v1", &"shake256-512-v1")
        .unwrap();
    tr.append_message(b"HasteBoots Virtual-NTT Role-0 v2", &())
        .unwrap();
    let setup = (
        (4usize, 2usize, 8u32, 16u32, 1usize, 3usize),
        (roots(11, 2), digest(12), 4usize, 2usize, 8u32),
        ((4usize, 2usize, 16u32, 3usize), digest(13), roots(14, 1)),
    );
    let statement = (
        vec![F::new(0), F::new(250)],
        F::new(251),
        vec![F::new(65535), F::new(65536)],
        F::new(1 << 32),
        vec![F::new(7), F::new(8)],
        F::new(0xffff_ffff_0000_0000),
    );
    tr.append_message(
        b"HasteBoots complete classical-profile binary NAND PBS v13 LogUp-GKR",
        &(
            13u32,
            4usize,
            setup,
            vec![digest(15); 17],
            statement,
            roots(16, 5),
            roots(17, 2),
            roots(18, 4),
            vec![F::new(19); 8],
        ),
    )
    .unwrap();
    tr.append_bytes(b"intermediate", &[3, 4]);
    tr.append_message(
        b"HasteBoots AuxZkBatch finish v1",
        &(
            251usize,
            65536usize,
            9usize,
            digest(20),
            digest(21),
            digest(22),
            digest(23),
        ),
    )
    .unwrap();
    tr.with_child(
        b"HasteBoots AuxZkBatch classical child v1",
        b"AuxZkBatch",
        |_| (),
    );
}
