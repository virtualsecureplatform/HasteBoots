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
#[path = "reduction/linear.rs"]
mod linear;
use linear::*;
#[path = "reduction/protocol.rs"]
mod protocol;
#[cfg(feature = "hash-audit")]
#[path = "reduction/receipt.rs"]
pub(super) mod receipt;
#[path = "reduction/sparse.rs"]
mod sparse;
#[path = "reduction/weights.rs"]
mod weights;
use protocol::*;
use weights::{Binding, Prepared};

type E = GoldilocksExtension6;

struct Stage {
    plan: Plan,
    rows: usize,
    samples: usize,
    draws: usize,
}

struct Setup {
    stages: Vec<Stage>,
    tag: Digest512,
}

impl Setup {
    fn new(lift: bool) -> Self {
        // (row length, row count, inverse rate, width, OOD points, draws)
        let geometry: &[(usize, usize, usize, usize, usize, usize)] = if lift {
            &[
                (262144, 8, 4, 8, 6, 210),
                (16384, 16, 8, 8, 7, 154),
                (1024, 16, 16, 9, 7, 131),
                (128, 8, 32, 9, 6, 121),
            ]
        } else {
            // The first round is a code switch with no fold. Use the conservative
            // one-fold sampling budget for this round.
            &[(2048, 1, 4, 8, 4, 210), (256, 8, 8, 9, 6, 155)]
        };
        let mut rng = StdRng::seed_from_u64(470);
        let mut h = H::new();
        h.update_hash_value(b"hayate/prs/setup/v1");
        let mut stages = Vec::new();
        for &(k, rows, b, width, samples, draws) in geometry {
            let plan = Plan::new(k, b, Variant::Projected { width }, &mut rng);
            for count in [k, rows, b, width, samples, draws] {
                h.update_hash_value(&(count as u64).to_le_bytes());
            }
            h.update_hash_value(&plan.root.value().to_le_bytes());
            for chunk in plan.weights.chunks(2048) {
                let mut buf = Vec::with_capacity(chunk.len() * 8);
                pack(chunk, &mut buf);
                h.update_hash_value(&buf);
            }
            stages.push(Stage {
                plan,
                rows,
                samples,
                draws,
            });
        }
        for pair in stages.windows(2) {
            assert_eq!(pair[0].plan.k, pair[1].plan.k * pair[1].rows);
        }
        Self {
            stages,
            tag: h.output_reset(),
        }
    }
}

fn pack(xs: &[F], bytes: &mut Vec<u8>) {
    for &x in xs {
        bytes.extend_from_slice(&x.value().to_le_bytes());
    }
}

// Challenge requests also advance the chain. Rejection sampling keeps
// individual limbs uniform in the ideal XOF model.
struct Tape(Digest512);
impl Tape {
    fn bind(&mut self, label: u8, bytes: &[u8]) {
        let mut h = H::new();
        h.update_hash_value(b"hayate/prs/chain/v1");
        h.update_hash_value(self.0.as_ref());
        h.update_hash_value(&[label]);
        h.update_hash_value(&(bytes.len() as u64).to_le_bytes());
        h.update_hash_value(bytes);
        self.0 = h.output_reset();
    }
    fn fields(&mut self, label: u8, values: &[E]) {
        let mut buf = Vec::with_capacity(values.len() * 48);
        for x in values {
            pack(x.as_base_slice(), &mut buf);
        }
        self.bind(label, &buf)
    }
    fn start(setup: &Setup, root: &Digest512, weights: &Prepared<'_>, targets: &[E]) -> Self {
        let mut tape = Tape(setup.tag);
        tape.bind(0, root.as_ref());
        weights.absorb(&mut tape);
        tape.fields(2, targets);
        tape
    }
    fn words(&mut self, label: u8, count: usize) -> impl Iterator<Item = u64> + use<> {
        self.bind(label, &(count as u64).to_le_bytes());
        let mut xof = Shake256::default();
        xof.update(b"hayate/prs/draw/v1");
        xof.update(self.0.as_ref());
        let mut reader = xof.finalize_xof();
        #[cfg(feature = "hash-audit")]
        let name = self.0;
        std::iter::repeat_with(move || {
            let mut buf = [0; 8];
            reader.read(&mut buf);
            #[cfg(feature = "hash-audit")]
            receipt::word(name, buf);
            u64::from_le_bytes(buf)
        })
    }
    fn draw(&mut self, label: u8, count: usize) -> Vec<E> {
        let mut stream = self.words(label, count).filter(|&x| x < F::MODULUS_VALUE);
        (0..count)
            .map(|_| E::from_base_fn(|_| F::new(stream.next().unwrap())))
            .collect()
    }
    fn points(&mut self, s: &Stage) -> Vec<Vec<E>> {
        let m = s.plan.k.ilog2() as usize;
        self.draw(3, m * s.samples)
            .chunks_exact(m)
            .map(<[_]>::to_vec)
            .collect()
    }
    fn indices(&mut self, s: &Stage) -> Vec<usize> {
        let mut ids = self
            .words(4, s.draws)
            .take(s.draws)
            .map(|x| x as usize & (s.plan.n - 1))
            .collect::<Vec<_>>();
        ids.sort_unstable();
        ids.dedup();
        ids
    }
}

fn leaf_hash(i: usize, column: &[F]) -> Digest512 {
    let mut bytes = Vec::with_capacity(24 + column.len() * 8);
    bytes.extend_from_slice(b"PRS-col1");
    bytes.extend_from_slice(&(i as u64).to_le_bytes());
    bytes.extend_from_slice(&(column.len() as u64).to_le_bytes());
    pack(column, &mut bytes);
    let mut h = H::new();
    h.update_hash_value(&bytes);
    h.output_reset()
}

#[derive(Serialize, Deserialize, Clone)]
struct Opening {
    symbols: Vec<F>,
    path: MerkleMultiProof<Digest512>,
}

struct Oracle {
    tree: MerkleTree<H>,
    lanes: Vec<Vec<F>>,
}

impl Oracle {
    fn commit(lanes: Vec<Vec<F>>) -> Self {
        let n = lanes[0].len();
        // Use the same eight-way SHAKE backend as the WHIR tree. The
        // verifier independently reconstructs each leaf preimage.
        assert_eq!(n % 8, 0);
        let mut leaves = vec![Digest512::default(); n];
        leaves.par_chunks_exact_mut(8).enumerate().for_each_init(
            || std::array::from_fn::<_, 8, _>(|_| Vec::with_capacity(24 + 8 * lanes.len())),
            |buffers, (group, out)| {
                for (j, buf) in buffers.iter_mut().enumerate() {
                    let i = group * 8 + j;
                    buf.clear();
                    buf.extend_from_slice(b"PRS-col1");
                    buf.extend_from_slice(&(i as u64).to_le_bytes());
                    buf.extend_from_slice(&(lanes.len() as u64).to_le_bytes());
                    for lane in &lanes {
                        buf.extend_from_slice(&lane[i].value().to_le_bytes());
                    }
                }
                out.copy_from_slice(&H::hash_8x(buffers.each_ref().map(Vec::as_slice)));
            },
        );
        let mut tree = MerkleTree::<H>::new();
        tree.generate(&leaves);
        Self { tree, lanes }
    }
    fn base(s: &Stage, m: &[F]) -> Self {
        assert_eq!(m.len(), s.rows * s.plan.k);
        Self::commit(
            m.chunks_exact(s.plan.k)
                .map(|row| s.plan.encode(row))
                .collect(),
        )
    }
    fn extension(s: &Stage, m: &[E]) -> Self {
        assert_eq!(m.len(), s.rows * s.plan.k);
        Self::commit(
            m.chunks_exact(s.plan.k)
                .flat_map(|row| {
                    (0..E::D).map(move |d| {
                        s.plan
                            .encode(&row.iter().map(|x| x.as_base_slice()[d]).collect::<Vec<_>>())
                    })
                })
                .collect(),
        )
    }
    fn open(&self, ids: &[usize]) -> Opening {
        Opening {
            symbols: ids
                .iter()
                .flat_map(|&i| self.lanes.iter().map(move |r| r[i]))
                .collect(),
            path: self.tree.query_multi(ids),
        }
    }
}

impl Opening {
    fn values(&self, ids: &[usize], fold: &[E], base: bool) -> Option<Vec<E>> {
        let width = fold.len() * if base { 1 } else { E::D };
        if self.symbols.len() != width * ids.len() {
            return None;
        }
        Some(
            self.symbols
                .chunks_exact(width)
                .map(|c| {
                    if base {
                        E::dot_base(fold, c)
                    } else {
                        fold.iter()
                            .zip(c.chunks_exact(E::D))
                            .fold(E::zero(), |a, (&w, x)| a + w * E::from_base_slice(x))
                    }
                })
                .collect(),
        )
    }
    fn authenticate(&self, s: &Stage, root: &Digest512, ids: &[usize], base: bool) -> bool {
        let width = s.rows * if base { 1 } else { E::D };
        sparse::authenticate(self, root, s.plan.n.ilog2() as usize, ids, width)
    }
}

#[derive(Clone, Serialize, Deserialize)]
struct Round {
    // Row values for each sample in point-major order.
    answers: Vec<E>,
    // The value at zero and quadratic coefficient of each sumcheck.
    polys: Vec<[E; 2]>,
    opening: Opening,
}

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

pub(super) fn run(lift: bool) {
    let setup = Setup::new(lift);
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
