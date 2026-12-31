//! Experimental weighted opening with recursive projected code switches.
//! Guruswami and Zheng D.1, E.3 and E.4. The first message is already
//! split into trusted rows. All later messages are over the extension.
//! This experiment has its own parameter and transcript domains.
use super::*;
use algebra::AbstractExtensionField;
use pcs::utils::{hash::Digest512, merkle_tree::MerkleMultiProof};
use serde::{Deserialize, Serialize};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};

#[path = "reduction/bench.rs"]
pub(super) mod bench;
#[cfg_attr(feature = "projected-pbs", allow(dead_code))]
#[path = "../../src/projected/linear.rs"]
mod linear;
use linear::*;
#[path = "reduction/protocol.rs"]
mod protocol;
#[cfg(feature = "hash-audit")]
#[path = "reduction/receipt.rs"]
pub(super) mod receipt;
#[cfg_attr(feature = "projected-pbs", allow(dead_code))]
#[path = "../../src/projected/setup.rs"]
pub(super) mod setup;
#[path = "../../src/projected/sparse.rs"]
mod sparse;
#[path = "../../src/projected/weights.rs"]
mod weights;
use protocol::*;
use weights::{Binding, Prepared};

include!("../../src/projected/recursive.rs");

#[derive(Clone, Serialize, Deserialize)]
struct Proof {
    roots: Vec<Digest512>,
    rounds: Vec<Round>,
    final_table: Vec<E>,
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn folded_transpose_matches_residual_tensor() {
        let setup = Setup::new(false);
        let mut rng = StdRng::seed_from_u64(551);
        let plan = &setup.stages[0].plan;
        let mut draw = |n: usize| (0..n).map(|_| E::random(&mut rng)).collect::<Vec<_>>();
        let mut w = draw(plan.k);
        let claims = Claims {
            ids: vec![0, 22, plan.n - 1],
            points: vec![draw(11), draw(11)],
            value: E::zero(),
            values: vec![],
        };
        let coeff = draw(6);
        let original = w.clone();
        let mut residual = Residual::new(&original);
        residual.add(&claims, plan, &coeff);
        claims.materialize(plan, &mut w, &coeff);
        let gamma = draw(3);
        for &z in &gamma {
            fold_rows(&mut w, 256, z);
        }
        residual.fold(256, &gamma);
        assert_eq!(w, residual.finish());
    }
    #[test]
    fn recursive_opening_rejects_edits() {
        rejection_suite(Binding::Direct, Binding::Chunked);
        rejection_suite(Binding::Chunked, Binding::Direct);
    }

    fn rejection_suite(mode: Binding, other: Binding) {
        let mut setup = Setup::new(false);
        // Also exercise chaining independently of the benchmark geometry.
        let mut rng = StdRng::seed_from_u64(551);
        setup.stages.push(Stage {
            plan: Plan::new(64, 4, Variant::Projected { width: 4 }, &mut rng),
            rows: 4,
            samples: 4,
            draws: 41,
        });
        let mut m: Vec<_> = (0..2048).map(|_| F::random(&mut rng)).collect();
        let mut weights: Vec<_> = (0..2048).map(|_| E::random(&mut rng)).collect();
        let mut targets = vec![E::dot_base(&weights, &m)];
        let oracle = Oracle::base(&setup.stages[0], &m);
        let mut root = oracle.tree.root;
        let mut proof = prove(&setup, oracle, &m, &mode.prepare(&weights), &targets);
        assert!(!verify(
            &setup,
            &root,
            &other.prepare(&weights),
            &targets,
            &proof
        ));
        m.clear();
        macro_rules! valid {
            () => {
                verify(&setup, &root, &mode.prepare(&weights), &targets, &proof)
            };
        }
        macro_rules! edit {
            ($x:expr,$y:expr) => {{
                let old = $x;
                $x = $y;
                assert!(!valid!());
                $x = old;
            }};
        }
        assert!(valid!());
        edit!(root, Digest512::default());
        edit!(setup.tag, Digest512::default());
        edit!(weights[11], E::zero());
        edit!(targets[0], E::zero());
        for i in 0..proof.rounds.len() {
            edit!(proof.rounds[i].answers[0], E::zero());
            edit!(proof.rounds[i].opening.symbols[0], F::zero());
            edit!(
                proof.rounds[i].opening.path.aux_hashes[0],
                Digest512::default()
            );
            if i > 0 {
                edit!(proof.roots[i - 1], Digest512::default());
                edit!(proof.rounds[i].polys[0][0], E::zero());
                edit!(proof.rounds[i].polys[0][1], E::zero());
            }
        }
        edit!(proof.final_table[42], E::zero());
        assert!(valid!());
        let mut broken = proof.clone();
        broken.rounds[0].answers.pop();
        assert!(!verify(
            &setup,
            &root,
            &mode.prepare(&weights),
            &targets,
            &broken
        ));
        proof.rounds.pop();
        assert!(!valid!());
    }
}

fn fixture(setup: &Setup, mode: Binding) -> (Digest512, Vec<E>, Vec<E>, Proof) {
    let first = &setup.stages[0];
    let mut rng = StdRng::seed_from_u64(470);
    let m: Vec<_> = (0..first.plan.k * first.rows)
        .map(|_| F::random(&mut rng))
        .collect();
    let w: Vec<_> = (0..first.plan.k).map(|_| E::random(&mut rng)).collect();
    let targets = m
        .chunks_exact(first.plan.k)
        .map(|a| E::dot_base(&w, a))
        .collect::<Vec<_>>();
    let oracle = Oracle::base(first, &m);
    let root = oracle.tree.root;
    let proof = prove(setup, oracle, &m, &mode.prepare(&w), &targets);
    (root, w, targets, proof)
}

pub(super) fn run(lift: bool, weights: Option<&std::path::Path>) {
    let setup = setup::load(lift, weights).expect("invalid projected setup");
    let first = &setup.stages[0];
    let (root, weights, targets, mut proof) = fixture(&setup, Binding::Direct);
    let w = Binding::Direct.prepare(&weights);
    assert!(verify(&setup, &root, &w, &targets, &proof));
    let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard())
        .unwrap()
        .len();
    println!(
        "recursive rows={} k={} stages={} final_elements={} proof_bytes={}",
        first.rows,
        first.plan.k,
        proof.rounds.len(),
        proof.final_table.len(),
        bytes
    );
    for stage in &setup.stages {
        let Variant::Projected { width } = stage.plan.kind else {
            unreachable!()
        };
        println!(
            "stage k={} n={} rows={} width={} samples={} draws={} root={}",
            stage.plan.k,
            stage.plan.n,
            stage.rows,
            width,
            stage.samples,
            stage.draws,
            stage.plan.root.value()
        );
    }
    proof.final_table[0] += E::one();
    assert!(!verify(&setup, &root, &w, &targets, &proof));
}

#[path = "reduction/reader.rs"]
mod reader;
