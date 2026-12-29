//! Check the two grouped key commitments made before the PQ128 proof.
//! Rebuild each Boolean row from the public NTT key, independently of
//! the packing and optimized transforms in the commitment backend.
//! Workers may finish nodes in any order within a layer.

use super::{Authenticated, Bundle, Digest512, Item, Trusted, parse};
use crate::audit::messages::Instance;
use algebra::{AbstractExtensionField, Field, Goldilocks as F};
use lattice::{NTTGadgetRLWE, NTTRGSW};
use pcs::utils::hash::audit::{ObservationGuard, observe_with_shake_inputs};
use rayon::prelude::*;
use std::{
    collections::HashMap,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
};

const N: usize = 1024;
const ROUNDS: usize = 728;
const BR_ROWS: usize = 96;
const KS_ROWS: usize = 13;

// In HayatePreprocess.request order. The proof may be the first
// place where the verifier needs some of these inputs.
const PARAMETERS: [Item; 8] = [
    Item::Profile,
    Item::Matrix(0),
    Item::Matrix(1),
    Item::Matrix(2),
    Item::Matrix(3),
    Item::Parameters(true),
    Item::LiftParameters,
    Item::Parameters(false),
];

fn parameter_coverage(setup: &HashMap<Digest512, Item>, proof: &HashMap<Digest512, Item>) -> bool {
    let mut replies = [None; PARAMETERS.len()];
    for (&reply, item) in setup.iter().chain(proof) {
        if let Some(i) = PARAMETERS.iter().position(|tag| tag == item) {
            if *replies[i].get_or_insert(reply) != reply {
                return false;
            }
        }
    }
    replies.iter().all(Option::is_some)
        && setup.iter().all(|(d, item)| {
            PARAMETERS.contains(item) && proof.get(d).is_none_or(|again| item == again)
        })
}

// HayateProfiles.generator. The scalar transform below returns columns
// at powers of this root in bit-reversed order.
fn powers(n: usize, supplied: F) -> Vec<F> {
    assert!(n.is_power_of_two() && (2..=1 << 21).contains(&n));
    let mut omega = F::new(1_753_635_133_440_165_772);
    for _ in n.ilog2()..32 {
        omega *= omega;
    }
    assert_eq!(omega, supplied, "wrong public key domain root");
    let mut x = F::new(1);
    (0..n / 2)
        .map(|_| {
            let y = x;
            x *= omega;
            y
        })
        .collect()
}

fn codeword(mut row: Vec<F>, roots: &[F]) -> Vec<F> {
    let n = 2 * roots.len();
    assert!(row.len().is_power_of_two() && row.len() <= n && n.is_power_of_two());
    // Convert Boolean values into multilinear coefficients, low bit first.
    let mut half = 1;
    while half < row.len() {
        for block in row.chunks_exact_mut(2 * half) {
            let (a, b) = block.split_at_mut(half);
            for (x, y) in a.iter().zip(b) {
                *y -= *x;
            }
        }
        half *= 2;
    }
    row.resize(n, F::new(0));
    // At the two halves of the domain the upper coefficients enter
    // with opposite signs. The odd half also needs the root twist.
    half = n / 2;
    while half > 0 {
        let stride = n / (2 * half);
        for block in row.chunks_exact_mut(2 * half) {
            let (a, b) = block.split_at_mut(half);
            for (i, (x, y)) in a.iter_mut().zip(b).enumerate() {
                (*x, *y) = (*x + *y, (*x - *y) * roots[stride * i]);
            }
        }
        half /= 2;
    }
    row
}

// HayatePackedBlindKey.words orders rows by digit table, output
// component, then 256-round block. The final 40 rounds are zero.
fn rotation(key: &[NTTRGSW<F>], r: usize) -> Vec<F> {
    let table = r / 6;
    let start = 256 * (r % 3);
    let mut row = vec![F::new(0); 256 * N];
    for (j, k) in key.iter().skip(start).take(256).enumerate() {
        let side = if table < 8 { k.c_neg_s_m() } else { k.c_m() };
        let ct = &side.data()[table % 8];
        let values = if r % 6 < 3 {
            ct.a_slice()
        } else {
            ct.b_slice()
        };
        row[j * N..(j + 1) * N].copy_from_slice(values);
    }
    row
}

fn switching(key: &NTTGadgetRLWE<F>, r: usize) -> Vec<F> {
    let ct = &key.data()[r];
    assert_eq!((ct.a_slice().len(), ct.b_slice().len()), (N, N));
    [ct.a_slice(), ct.b_slice()].concat()
}

// Retain just the previous layer of children and the outputs of this
// layer. Position checks include the last (single root) level.
struct Tree {
    height: usize,
    filled: usize,
    layer: Vec<Option<Digest512>>,
    children: Vec<Option<Digest512>>,
}

impl Tree {
    fn new(n: usize) -> Self {
        assert!(n.is_power_of_two());
        Self {
            height: 0,
            filled: 0,
            layer: vec![None; n],
            children: Vec::new(),
        }
    }

    fn insert(&mut self, i: usize, output: Digest512) -> Option<()> {
        let place = self.layer.get_mut(i)?;
        place.is_none().then_some(())?;
        *place = Some(output);
        self.filled += 1;
        Some(())
    }

    fn leaf(&mut self, i: usize, output: Digest512) -> Option<()> {
        (self.height == 0).then_some(())?;
        self.insert(i, output)
    }

    fn node(
        &mut self,
        level: usize,
        i: usize,
        pair: [Digest512; 2],
        output: Digest512,
    ) -> Option<()> {
        if level == self.height + 1 {
            let n = self.layer.len();
            (n > 1 && self.filled == n).then_some(())?;
            self.children = std::mem::replace(&mut self.layer, vec![None; n / 2]);
            self.height = level;
            self.filled = 0;
        }
        (level == self.height && i < self.layer.len()).then_some(())?;
        let old = self.children.get(2 * i..2 * i + 2)?;
        (old == [Some(pair[0]), Some(pair[1])]).then_some(())?;
        self.insert(i, output)
    }

    fn root(&self) -> Option<Digest512> {
        (self.layer.len() == 1).then_some(())?;
        self.layer[0]
    }
}

struct Group {
    words: Vec<Vec<F>>,
    tree: Tree,
    slots: Vec<Option<Digest512>>,
    context: Option<Digest512>,
}

impl Group {
    fn new(
        n: usize,
        domain: F,
        width: usize,
        slots: usize,
        row: impl Fn(usize) -> Vec<F> + Sync,
    ) -> Self {
        let roots = powers(n, domain);
        let words = (0..width)
            .into_par_iter()
            .map(|i| codeword(row(i), &roots))
            .collect();
        Self {
            words,
            tree: Tree::new(n),
            slots: vec![None; slots],
            context: None,
        }
    }

    fn column(&self, index: usize, data: &[u8]) -> bool {
        data.len() == self.words.len() * 8
            && data.chunks_exact(8).zip(&self.words).all(|(word, row)| {
                row.get(index)
                    .is_some_and(|x| word == x.value().to_le_bytes())
            })
    }

    fn bind(
        &mut self,
        context: Digest512,
        root: Digest512,
        slot: usize,
        count: usize,
        output: Digest512,
    ) -> Option<()> {
        (count == self.slots.len() && Some(context) == self.context && root == self.tree.root()?)
            .then_some(())?;
        let place = self.slots.get_mut(slot)?;
        place.is_none().then_some(())?;
        *place = Some(output);
        Some(())
    }

    fn finish(self) -> Option<Commitments> {
        Some(Commitments {
            context: self.context?,
            tree: self.tree.root()?,
            slots: self.slots.into_iter().collect::<Option<_>>()?,
        })
    }
}

struct Commitments {
    context: Digest512,
    tree: Digest512,
    slots: Vec<Digest512>,
}

impl Commitments {
    fn matches(&self, instance: &Instance, offset: usize, rows: usize) -> bool {
        let n = self.slots.len();
        self.context == instance.context
            && instance
                .tables
                .get(offset..offset + n)
                .is_some_and(|tables| {
                    tables
                        .iter()
                        .zip(&self.slots)
                        .enumerate()
                        .all(|(slot, (t, bound))| {
                            t.slot == slot
                                && t.count == n
                                && t.rows == rows
                                && t.tree == self.tree
                                && t.bound == *bound
                        })
                })
    }
}

struct Log {
    trusted: Trusted,
    params: HashMap<Digest512, Item>,
    calls: usize,
    param_calls: usize,
    max_input: usize,
    main: Group,
    key: Group,
}

impl Log {
    fn record(&mut self, input: &[u8], output: Digest512) {
        self.calls += 1;
        self.max_input = self.max_input.max(input.len());
        let item = parse(input, 6, &self.trusted);
        match item {
            Item::Leaf {
                context,
                phase,
                index,
                width,
            } => {
                let g = match phase {
                    0 => &mut self.main,
                    4 => &mut self.key,
                    _ => panic!("extension leaf in public setup"),
                };
                assert_eq!(width, g.words.len());
                assert_eq!(Some(context), g.context, "wrong setup leaf context");
                assert!(
                    g.column(index, &input[84..]),
                    "wrong public key column phase={phase} index={index}"
                );
                g.tree
                    .leaf(index, output)
                    .expect("duplicate or misplaced key leaf");
            }
            Item::Node {
                height,
                index,
                children,
            } => {
                // The two group commits run in sequence. Each tree is
                // level-ordered, with parallel hashing within a level.
                let tree = if self.main.tree.root().is_some() {
                    &mut self.key.tree
                } else {
                    &mut self.main.tree
                };
                tree.node(height, index, children, output)
                    .expect("wrong key node or children");
            }
            Item::Binding {
                context,
                phase,
                root,
                slot,
                count,
            } => {
                let g = match phase {
                    0 => &mut self.main,
                    4 => &mut self.key,
                    _ => panic!("unexpected public key group"),
                };
                g.bind(context, root, slot, count, output)
                    .expect("wrong key group binding");
            }
            Item::Profile | Item::Matrix(_) | Item::Parameters(_) | Item::LiftParameters => {
                self.param_calls += 1;
                if let Some(other) = self.params.insert(output, item) {
                    assert_eq!(item, other, "distinct setup parameters have one digest");
                }
                match item {
                    Item::LiftParameters => {
                        assert_eq!(*self.main.context.get_or_insert(output), output)
                    }
                    Item::Parameters(false) => {
                        assert_eq!(*self.key.context.get_or_insert(output), output)
                    }
                    _ => (),
                }
            }
            Item::Stack(..) | Item::Slot(..) => panic!("lookup in public key setup"),
        }
    }
}

pub(crate) struct Preprocessing {
    guard: ObservationGuard,
    outputs: Arc<AtomicUsize>,
    log: Arc<Mutex<Log>>,
    blowup: usize,
}

pub(crate) struct Prepared {
    calls: usize,
    param_calls: usize,
    params: HashMap<Digest512, Item>,
    main: Commitments,
    key: Commitments,
}

impl Preprocessing {
    pub(crate) fn begin<E: AbstractExtensionField<F> + serde::Serialize>(
        bundle: &Bundle<E>,
        br: &[NTTRGSW<F>],
        ks: &[NTTGadgetRLWE<F>],
    ) -> Self {
        assert_eq!(E::D, 6);
        assert_eq!(br.len(), ROUNDS);
        for k in br {
            for half in [k.c_neg_s_m(), k.c_m()] {
                assert_eq!((half.basis().bits(), half.data().len()), (8, 8));
            }
        }
        let [switch] = ks else {
            panic!("unexpected switching-key count")
        };
        assert_eq!((switch.basis().bits(), switch.data().len()), (5, KS_ROWS));
        let a = bundle.roles()[0].whir();
        let b = bundle.roles()[2].whir();
        let blowup = a.blowup;
        assert!(matches!(blowup, 2 | 4 | 8));
        assert_eq!(b.blowup, blowup);
        let log = Arc::new(Mutex::new(Log {
            trusted: Trusted::new(bundle),
            params: HashMap::new(),
            calls: 0,
            param_calls: 0,
            max_input: 0,
            main: Group::new(blowup << 18, a.domain_root, BR_ROWS, 16, |r| {
                rotation(br, r)
            }),
            key: Group::new(blowup << 11, b.domain_root, KS_ROWS, 13, |r| {
                switching(switch, r)
            }),
        }));
        let outputs = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&outputs);
        let recorder = Arc::clone(&log);
        let guard = observe_with_shake_inputs(
            move |_| {
                counter.fetch_add(1, Ordering::Relaxed);
            },
            move |input, output| {
                recorder.lock().unwrap().record(input, output);
            },
        )
        .expect("exclusive preprocessing observer");
        Self {
            guard,
            outputs,
            log,
            blowup,
        }
    }

    pub(crate) fn finish(self) -> Prepared {
        drop(self.guard);
        let log = Arc::into_inner(self.log)
            .expect("preprocessing still running")
            .into_inner()
            .unwrap();
        assert_eq!(
            log.calls,
            self.outputs.load(Ordering::Relaxed),
            "missing setup SHAKE input"
        );
        assert!(log.max_input <= 1830);
        // HayatePreprocess.counts charges eight parameter hashes in
        // the model. Rust can repeat these or defer them to verification.
        let tree_calls = 2 * self.blowup * ((1 << 18) + (1 << 11)) - 2 + 16 + 13;
        assert_eq!(log.calls, tree_calls + log.param_calls);
        eprintln!(
            "audit preprocessing hash_calls={} parameters={} tree_and_slots={} max_input={}",
            log.calls, log.param_calls, tree_calls, log.max_input
        );
        Prepared {
            calls: log.calls,
            param_calls: log.param_calls,
            params: log.params,
            main: log.main.finish().expect("incomplete rotation setup"),
            key: log.key.finish().expect("incomplete switching setup"),
        }
    }
}

impl Prepared {
    pub(in crate::audit) fn check(
        &self,
        opened: &Authenticated,
        instances: &[Instance],
        prefix: bool,
        gates: usize,
    ) -> (usize, usize, usize) {
        let [a, b] = instances else {
            panic!("expected two openings")
        };
        assert!(a.lift && !b.lift);
        let (rotation, switching) = if !prefix && gates == 1 {
            (18, 14)
        } else {
            ((if prefix { 19 } else { 20 }) * gates, 26 * gates)
        };
        assert!(
            self.main.matches(a, rotation, 6),
            "rotation setup differs from opening"
        );
        assert!(
            self.key.matches(b, switching, 1),
            "switching setup differs from opening"
        );
        assert!(
            parameter_coverage(&self.params, &opened.log),
            "missing or inconsistent setup and proof parameters"
        );
        // HayateSetupReplay.budget charges the larger of observed and
        // modeled setup work. Keep the actual count visible separately.
        let charged = self.calls + PARAMETERS.len().saturating_sub(self.param_calls);
        (self.calls, charged, self.param_calls)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn digest(n: u8) -> Digest512 {
        Digest512([n; 64])
    }

    #[test]
    fn check_all_eight_parameters_across_both_phases() {
        let mut setup = HashMap::new();
        let mut proof = HashMap::new();
        for (i, tag) in PARAMETERS.into_iter().enumerate() {
            let target = if i < 3 { &mut setup } else { &mut proof };
            target.insert(digest(i as u8), tag);
        }
        assert!(parameter_coverage(&setup, &proof));
        proof.insert(digest(2), PARAMETERS[2]);
        assert!(parameter_coverage(&setup, &proof));
        proof.remove(&digest(7));
        assert!(!parameter_coverage(&setup, &proof));
        proof.insert(digest(7), PARAMETERS[7]);
        proof.insert(digest(8), PARAMETERS[0]);
        assert!(!parameter_coverage(&setup, &proof));
        proof.remove(&digest(8));
        proof.insert(digest(0), Item::Stack(digest(8), 2));
        assert!(!parameter_coverage(&setup, &proof));
    }

    #[test]
    fn key_encoding_matches_direct_boolean_fold() {
        for size in [2usize, 4, 8, 16, 32] {
            for b in [2, 4, 8] {
                let n = b * size;
                let omega = {
                    let mut a = F::new(7);
                    let mut x = F::new(1);
                    let mut exponent = (F::MODULUS_VALUE - 1) / n as u64;
                    while exponent > 0 {
                        if exponent & 1 == 1 {
                            x *= a;
                        }
                        exponent >>= 1;
                        a *= a;
                    }
                    x
                };
                let roots = powers(n, omega);
                let row: Vec<F> = (0..size).map(|i| F::new((i * i + 3) as u64)).collect();
                let words = codeword(row.clone(), &roots);
                for (i, &y) in words.iter().enumerate() {
                    let exponent = i.reverse_bits() >> (usize::BITS - n.ilog2());
                    let mut x = F::new(1);
                    for _ in 0..exponent {
                        x *= omega;
                    }
                    let mut a = row.clone();
                    while a.len() > 1 {
                        a = a
                            .chunks_exact(2)
                            .map(|pair| pair[0] + x * (pair[1] - pair[0]))
                            .collect();
                        x *= x;
                    }
                    assert_eq!(a[0].value(), y.value(), "size={size} b={b} i={i}");
                }
            }
        }
    }

    #[test]
    fn complete_tree_checks_position_order_and_height() {
        let mut tree = Tree::new(4);
        for i in [2usize, 0, 3] {
            tree.leaf(i, digest(i as u8)).unwrap();
        }
        let left = [digest(0), digest(1)];
        let right = [digest(2), digest(3)];
        assert!(tree.node(1, 1, right, digest(5)).is_none());
        assert!(tree.leaf(2, digest(2)).is_none());
        assert!(tree.leaf(4, digest(4)).is_none());
        tree.leaf(1, digest(1)).unwrap();
        assert!(tree.node(2, 0, left, digest(4)).is_none());
        assert!(tree.node(1, 1, left, digest(5)).is_none());
        assert!(tree.node(1, 0, [digest(1), digest(0)], digest(4)).is_none());
        tree.node(1, 1, right, digest(5)).unwrap();
        assert!(tree.root().is_none());
        assert!(tree.node(1, 1, right, digest(5)).is_none());
        tree.node(1, 0, left, digest(4)).unwrap();
        assert!(tree.node(2, 0, [digest(4), digest(6)], digest(6)).is_none());
        tree.node(2, 0, [digest(4), digest(5)], digest(6)).unwrap();
        assert_eq!(tree.root(), Some(digest(6)));
        assert!(tree.node(3, 0, left, digest(4)).is_none());
    }

    #[test]
    fn setup_words_and_bindings_are_byte_exact() {
        use crate::audit::messages::Table;
        let mut g = Group {
            words: vec![vec![F::new(0), F::new(1)], vec![F::new(1), F::new(2)]],
            tree: Tree::new(2),
            slots: vec![None; 2],
            context: Some(digest(3)),
        };
        let mut column = [0u64.to_le_bytes(), 1u64.to_le_bytes()].concat();
        assert!(g.column(0, &column));
        assert!(!g.column(1, &column));
        assert!(!g.column(0, &column[1..]));
        column[..8].copy_from_slice(&F::MODULUS_VALUE.to_le_bytes());
        assert!(!g.column(0, &column), "alternate spelling of zero");
        g.tree.leaf(0, digest(0)).unwrap();
        g.tree.leaf(1, digest(1)).unwrap();
        g.tree
            .node(1, 0, [digest(0), digest(1)], digest(2))
            .unwrap();
        for (ctx, root, slot, count) in [(4, 2, 0, 2), (3, 1, 0, 2), (3, 2, 2, 2), (3, 2, 1, 3)] {
            assert!(
                g.bind(digest(ctx), digest(root), slot, count, digest(4))
                    .is_none()
            );
        }
        g.bind(digest(3), digest(2), 1, 2, digest(5)).unwrap();
        assert!(g.bind(digest(3), digest(2), 1, 2, digest(5)).is_none());
        g.bind(digest(3), digest(2), 0, 2, digest(4)).unwrap();
        let verified = g.finish().unwrap();
        let mut instance = Instance {
            lift: true,
            context: digest(3),
            tables: (0..2)
                .map(|i| Table {
                    tree: digest(2),
                    rows: 1,
                    slot: i,
                    count: 2,
                    bound: digest(i as u8 + 4),
                })
                .collect(),
        };
        assert!(verified.matches(&instance, 0, 1));
        assert!(!verified.matches(&instance, 1, 1));
        assert!(!verified.matches(&instance, 0, 2));
        instance.tables.swap(0, 1);
        assert!(!verified.matches(&instance, 0, 1));
        instance.tables.swap(0, 1);
        instance.tables[1].bound = digest(4);
        assert!(!verified.matches(&instance, 0, 1));
    }
}
