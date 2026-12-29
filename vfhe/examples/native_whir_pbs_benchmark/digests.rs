//! Reconstruct the authenticated paths from the verifier's SHAKE calls.
//! This check sees no proof object. It independently matches positions
//! against the seven ordered lists of WHIR index bytes.
#[path = "preprocess.rs"]
pub(super) mod preprocess;
use pcs::utils::hash::Digest512;
use std::collections::{BTreeSet, HashMap, HashSet, hash_map::Entry};

const LIFT: &[u8] = b"HasteBoots LiftWHIR bound root v2";
const GROUP: &[u8] = b"HasteBoots LiftWHIR group bound root v2";
const PLAIN: &[u8] = b"HasteBoots WHIR group bound root v1";
const LIFT_PARAMS: &[u8] = b"HasteBoots LiftWHIR params v1";
const PARAMS: &[u8] = b"HasteBoots WHIR parameters v1";
const MATRIX: &[u8] = b"HasteBoots matrix-weighted WHIR v1";
const PROFILE: &[u8] = b"HasteBoots classical profile v1";
const STACK: &[u8] = b"HasteBoots StackedVirtualPcs ctx v16";
const SLOT: &[u8] = b"HasteBoots StackedVirtualPcs slot v16";

#[derive(Default)]
pub(super) struct Queries {
    pending: Option<u64>,
    draws: Vec<Vec<u64>>,
    // (previous coset query count, round number and root in the OOD request)
    roots: Vec<(usize, Option<(u8, Digest512)>)>,
}

impl Queries {
    pub(super) fn start(&mut self, id: u64, label: &[u8], root: Option<&[u8]>) {
        if label == b"WHIR ood point v1" {
            // Rounds 1..3 encode as a one-byte bincode integer.
            let parsed = root
                .filter(|m| m.len() == 65)
                .map(|m| (m[0], digest(&m[1..])));
            self.roots.push((self.draws.len(), parsed));
        }
        if label == b"WHIR coset queries v1" {
            assert!(self.pending.replace(id).is_none());
        }
    }

    pub(super) fn output(&mut self, id: u64, offset: u128, bytes: &[u8]) {
        if self.pending == Some(id) {
            self.pending = None;
            assert_eq!(offset, 0);
            assert_eq!(bytes.len() % 8, 0);
            self.draws.push(
                bytes
                    .chunks_exact(8)
                    .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                    .collect(),
            );
        }
    }

    fn indices(&self, round: usize, height: usize) -> BTreeSet<usize> {
        let mask = (1usize << height) - 1;
        self.draws[round]
            .iter()
            .map(|&x| (x as usize) & mask)
            .collect()
    }
}

#[derive(Default)]
pub(super) struct Digests {
    inputs: HashMap<Digest512, Vec<u8>>,
    pub(super) calls: usize,
    maximum: usize,
    conflict: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Item {
    Parameters(bool),
    LiftParameters,
    Profile,
    Matrix(usize),
    Stack(Digest512, usize),
    Slot(Digest512, usize),
    Binding {
        context: Digest512,
        root: Digest512,
        phase: usize,
        slot: usize,
        count: usize,
    },
    Node {
        height: usize,
        index: usize,
        children: [Digest512; 2],
    },
    Leaf {
        context: Digest512,
        phase: usize,
        index: usize,
        width: usize,
    },
}

pub(super) type Bundle<E> = pcs::classical_profile::ProfileParameters<
    pcs::matrix_weighted::whir::Parameters<algebra::Goldilocks, E>,
>;

// Serialize independently of the hash observer. Calling the hash functions
// here would add verifier calls while the input map is locked.
struct Trusted {
    contexts: HashMap<Vec<u8>, Item>,
    profile: Vec<u8>,
}

impl Trusted {
    fn new<E: algebra::AbstractExtensionField<algebra::Goldilocks> + serde::Serialize>(
        bundle: &Bundle<E>,
    ) -> Self {
        let mut contexts = HashMap::new();
        let var = bincode::config::standard();
        let fixed = var.with_fixed_int_encoding();
        let modulus = "18446744069414584321";
        let profile = bincode::serde::encode_to_vec(bundle.profile(), var).unwrap();
        contexts.insert([PROFILE, profile.as_slice()].concat(), Item::Profile);
        for (i, role) in bundle.roles().iter().enumerate() {
            contexts.insert(
                bincode::serde::encode_to_vec((MATRIX, role), var).unwrap(),
                Item::Matrix(i),
            );
            // Only the two source roles reach the joint WHIR verifier.
            if i % 2 != 0 {
                continue;
            }
            let inner = role.whir();
            let main = i == 0;
            assert_eq!(inner.num_vars, if main { 18 } else { 11 });
            assert_eq!(role.width(), E::D.next_power_of_two());
            assert_eq!(inner.folding_factors.first(), Some(&0));
            assert_eq!((inner.pow_bits, inner.beep_samples), (0, 0));
            assert!(!role.zk_blinding());
            contexts.insert(
                bincode::serde::encode_to_vec((PARAMS, modulus, E::D, inner), var).unwrap(),
                Item::Parameters(main),
            );
            if main {
                let total = role.num_vars() + role.width().ilog2() as usize;
                let lift = total - inner.num_vars;
                // Serialized LiftParameters contain the row geometry, inner
                // parameters and the length of the (empty) blinding tail.
                let params = (total, lift, 1usize << lift, inner, 0usize);
                contexts.insert(
                    bincode::serde::encode_to_vec(
                        (b"HasteBoots LiftWHIR params v1", modulus, E::D, params),
                        fixed,
                    )
                    .unwrap(),
                    Item::LiftParameters,
                );
            }
        }
        Self { contexts, profile }
    }
}

fn digest(bytes: &[u8]) -> Digest512 {
    Digest512(bytes[..64].try_into().unwrap())
}

fn number(bytes: &[u8]) -> usize {
    usize::try_from(u64::from_le_bytes(bytes[..8].try_into().unwrap())).unwrap()
}

fn small(bytes: &[u8]) -> usize {
    u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize
}

fn parse(input: &[u8], degree: usize, trusted: &Trusted) -> Item {
    assert_ne!(
        input.first(),
        Some(&0),
        "PCS input starts with transcript tag"
    );
    if input.first() == Some(&1) {
        assert_eq!(input.len(), 134);
        let height = usize::from(input[1]);
        assert!((1..=21).contains(&height));
        let index = small(&input[2..]);
        assert!(index < 1usize << (21 - height));
        return Item::Node {
            height,
            index,
            children: [digest(&input[6..]), digest(&input[70..])],
        };
    }
    if let Some(item) = trusted.contexts.get(input) {
        return *item;
    }
    assert!(
        !input.starts_with(LIFT_PARAMS)
            && !input.starts_with(PROFILE)
            && !input
                .get(1..)
                .is_some_and(|v| v.starts_with(PARAMS) || v.starts_with(MATRIX)),
        "unexpected WHIR parameters or trusted profile"
    );
    if let Some(data) = input.strip_prefix(STACK) {
        assert_eq!(data.len(), 80);
        assert!(number(&data[64..]) <= 31);
        assert_eq!(number(&data[72..]), degree.next_power_of_two());
        return Item::Stack(digest(data), number(&data[64..]));
    }
    if let Some(data) = input.strip_prefix(SLOT) {
        assert_eq!(data.len(), 72);
        return Item::Slot(digest(data), number(&data[64..]));
    }
    for label in [LIFT, GROUP, PLAIN] {
        if input.get(..8) == Some(&(label.len() as u64).to_le_bytes()[..])
            && input[8..].starts_with(label)
        {
            let data = &input[8 + label.len()..];
            let (slot, count) = if label == LIFT {
                assert_eq!(data.len(), 128);
                (0, 1)
            } else {
                assert_eq!(data.len(), 136);
                let (slot, count) = (small(&data[128..]), small(&data[132..]));
                assert!(count > 1 && slot < count);
                (slot, count)
            };
            return Item::Binding {
                slot,
                count,
                context: digest(data),
                root: digest(&data[64..]),
                phase: if label == PLAIN { 4 } else { 0 },
            };
        }
    }
    let (phase, index, width) = match input.get(..4) {
        Some(tag @ (b"LWH1" | b"WHG1")) => {
            let width = number(&input[76..]);
            assert!(width > 0 && (tag == b"LWH1" || width > 1));
            assert_eq!(input.len(), 84 + 8 * width);
            (
                if tag == b"LWH1" { 0 } else { 4 },
                number(&input[68..]),
                width,
            )
        }
        Some(b"WHB1") => {
            assert_eq!(small(&input[68..]), 0);
            assert_eq!(number(&input[80..]), 1, "unit-column WHB1 leaf");
            assert_eq!(input.len(), 96);
            (4, number(&input[72..]), 1)
        }
        Some(b"WHE1") => {
            let round = small(&input[68..]);
            let count = number(&input[80..]);
            let stride = (1 + degree) * 8;
            assert_eq!(input.len(), 88 + stride * count);
            for element in input[88..].chunks_exact(stride) {
                assert_eq!(number(element), degree);
            }
            let phase = match (round, count) {
                (1..=3, 16) => round,
                (1, 8) | (2, 4) => 4 + round,
                _ => panic!("extension leaf shape outside the audited schedule"),
            };
            (phase, number(&input[72..]), count)
        }
        _ => panic!("unrecognized PCS input of length {}", input.len()),
    };
    Item::Leaf {
        context: digest(&input[4..]),
        phase,
        index,
        width,
    }
}

#[derive(Default)]
struct Opened {
    header: Option<(Digest512, usize, usize)>,
    indices: BTreeSet<usize>,
}

impl Opened {
    fn visit(
        &mut self,
        log: &HashMap<Digest512, Item>,
        key: Digest512,
        height: usize,
        position: usize,
    ) -> bool {
        match log.get(&key).copied() {
            None => return false,
            Some(Item::Node {
                height: h,
                index,
                children,
            }) => {
                assert_eq!((h, index), (height, position), "misplaced Merkle node");
                let left = self.visit(log, children[0], h - 1, 2 * index);
                let right = self.visit(log, children[1], h - 1, 2 * index + 1);
                assert!(left || right, "node has no authenticated child");
            }
            Some(Item::Leaf {
                context,
                phase,
                index,
                width,
            }) => {
                assert_eq!((height, position), (0, index), "misplaced Merkle leaf");
                assert!(
                    matches!(
                        (phase, log.get(&context)),
                        (0, Some(Item::LiftParameters))
                            | (1..=3, Some(Item::Parameters(true)))
                            | (4..=6, Some(Item::Parameters(false)))
                    ),
                    "wrong WHIR context for leaf"
                );
                assert!(
                    *self.header.get_or_insert((context, phase, width)) == (context, phase, width),
                    "mixed Merkle tree"
                );
                assert!(self.indices.insert(index));
            }
            _ => panic!("non-tree input as a child"),
        }
        true
    }
}

// Relate each commitment named by a verifier message to the descriptor
// and tree actually hashed by the PCS. A singleton plain table uses its
// tree root directly. Other groups have a distinct hash per slot.
pub(super) struct Authenticated {
    log: HashMap<Digest512, Item>,
    roots: HashMap<Digest512, (Digest512, usize, usize)>,
}

impl Authenticated {
    pub(super) fn matrix(&self, ctx: Digest512, role: usize) -> bool {
        matches!(self.log.get(&ctx), Some(Item::Matrix(i)) if *i == role)
    }

    pub(super) fn matrices(&self, contexts: impl Iterator<Item = Digest512>) -> bool {
        contexts
            .map(|c| match self.log.get(&c) {
                Some(Item::Matrix(i)) => Some(*i),
                _ => None,
            })
            .eq([Some(0), Some(2)])
    }

    pub(super) fn lookup_roots(&self, messages: &super::messages::Messages, degree: usize) -> bool {
        if messages.instances.len() != 2 || messages.registries.len() != 2 {
            return false;
        }
        let main = &messages.instances[0].tables;
        let key = &messages.instances[1].tables;
        let Some(witnesses) = key.len().checked_sub(13) else {
            return false;
        };
        let gates = witnesses / 26;
        if gates == 0 || gates * 26 != witnesses {
            return false;
        }
        let bits = gates.next_power_of_two().ilog2() as usize;
        let direct = gates == 1 && main.len() == 36;
        for (i, registry) in messages.registries.iter().enumerate() {
            let Some((helper, source, roots)) = registry.header() else {
                return false;
            };
            if direct {
                if !matches!(self.log.get(&source), Some(Item::Matrix(j)) if *j==2*i)
                    || !matches!(self.log.get(&helper), Some(Item::Matrix(j)) if *j==2*i+1)
                {
                    return false;
                }
                // At one gate, Protocol 16 puts the public key before
                // the borrows. The other layouts put the public key last.
                let (tables, digits, start) = if i == 0 {
                    (main, 16, 34)
                } else {
                    (key, 13, 27)
                };
                if !roots.into_iter().eq(tables[..digits]
                    .iter()
                    .chain(&tables[start..])
                    .map(|t| t.bound))
                {
                    return false;
                }
            } else {
                let vars = (if i == 0 { 21 } else { 11 }) + bits;
                let lane = degree.next_power_of_two().ilog2() as usize;
                let stacked = |c: &Digest512, n: usize| {
                    matches!(self.log.get(c), Some(Item::Stack(base,m)) if *m==n &&
                        matches!(self.log.get(base), Some(Item::Matrix(j)) if *j==2*i))
                };
                if !stacked(&source, vars - lane) || !stacked(&helper, vars) {
                    return false;
                }
                for (slot, root) in roots.iter().enumerate() {
                    if !matches!(self.log.get(root),Some(Item::Slot(c,j)) if *c==source && *j==slot)
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub(super) fn matches(&self, instances: &[super::messages::Instance]) -> bool {
        if instances.len() != 2 {
            return false;
        }
        let mut used = HashSet::new();
        for (instance, phase) in instances.iter().zip([0, 4]) {
            if instance.lift != (phase == 0) || instance.tables.is_empty() {
                return false;
            }
            let mut groups = HashMap::<_, (usize, HashSet<usize>, usize)>::new();
            for t in &instance.tables {
                let Some(&(ctx, found, width)) = self.roots.get(&t.tree) else {
                    return false;
                };
                if ctx != instance.context
                    || found != phase
                    || t.rows == 0
                    || t.slot >= t.count
                    || (!instance.lift && t.rows != 1)
                {
                    return false;
                }
                used.insert(t.tree);
                if phase == 4 && t.count == 1 {
                    if t.bound != t.tree {
                        return false;
                    }
                } else if !matches!(self.log.get(&t.bound), Some(Item::Binding {
                    context, root, phase: p, slot, count,
                }) if *context == ctx && *root == t.tree && *p == phase
                    && *slot == t.slot && *count == t.count)
                {
                    return false;
                }
                if t.count == 1 {
                    if t.rows != width {
                        return false;
                    }
                } else {
                    let (size, slots, total) = groups
                        .entry(t.tree)
                        .or_insert_with(|| (t.count, HashSet::new(), 0));
                    if *size != t.count || !slots.insert(t.slot) {
                        return false;
                    }
                    *total += t.rows;
                }
            }
            for (tree, (n, slots, rows)) in groups {
                if slots.len() != n || rows != self.roots[&tree].2 {
                    return false;
                }
            }
        }
        self.roots
            .iter()
            .all(|(root, &(_, phase, _))| !matches!(phase, 0 | 4) || used.contains(root))
    }
}

impl Digests {
    pub(super) fn record(&mut self, input: &[u8], output: Digest512) {
        self.calls += 1;
        self.maximum = self.maximum.max(input.len());
        match self.inputs.entry(output) {
            Entry::Occupied(e) => self.conflict |= e.get() != input,
            Entry::Vacant(e) => {
                e.insert(input.to_vec());
            }
        }
    }

    pub(super) fn check<
        E: algebra::AbstractExtensionField<algebra::Goldilocks> + serde::Serialize,
    >(
        &self,
        queries: &Queries,
        bundle: &Bundle<E>,
        parent: (&[u8; 64], &[u8]),
    ) -> Authenticated {
        let trusted = Trusted::new(bundle);
        let blowup = bundle.roles()[0].whir().blowup;
        assert!(parent.1 == trusted.profile, "wrong transcript profile");
        assert!(queries.pending.is_none());
        assert_eq!(queries.draws.len(), 7);
        assert!(
            !self.conflict,
            "SHAKE output conflict on distinct PCS inputs"
        );
        let log: HashMap<_, _> = self
            .inputs
            .iter()
            .map(|(k, v)| (*k, parse(v, E::D, &trusted)))
            .collect();
        assert!(
            matches!(log.get(&Digest512(*parent.0)), Some(Item::Profile)),
            "parent profile ID mismatch"
        );
        let mut used = HashSet::new();
        let mut slots = HashMap::<Digest512, BTreeSet<usize>>::new();
        for item in log.values() {
            match item {
                Item::Node { children, .. } => used.extend(children.iter().copied()),
                Item::Stack(context, _) => {
                    assert!(matches!(log.get(context), Some(Item::Matrix(_))))
                }
                Item::Slot(context, slot) => {
                    assert!(matches!(log.get(context), Some(Item::Stack(..))));
                    slots.entry(*context).or_default().insert(*slot);
                }
                _ => {}
            }
        }
        for indices in slots.values() {
            assert!(
                indices.iter().copied().eq(0..indices.len()),
                "skipped virtual slot"
            );
        }
        let mut roots = HashMap::new();
        let mut counts = [0usize; 7];
        let mut leaves = 0;
        for (&key, &item) in &log {
            if used.contains(&key) {
                continue;
            }
            let height = match item {
                Item::Node { height, .. } => height,
                Item::Leaf { .. } => panic!("missing Merkle path"),
                _ => continue,
            };
            let mut opened = Opened::default();
            opened.visit(&log, key, height, 0);
            let (context, phase, width) = opened.header.unwrap();
            let depth = crate::tree_heights(blowup)[phase];
            assert_eq!(height, depth, "WHIR height for phase {phase}");
            assert!(
                opened.indices == queries.indices(phase, height),
                "WHIR query mismatch in phase {phase}"
            );
            leaves += opened.indices.len();
            counts[phase] += 1;
            roots.insert(key, (context, phase, width));
        }
        assert!(counts.iter().all(|&n| n > 0), "missing WHIR phase");
        let extensions = [(1, 1), (2, 2), (3, 3), (5, 1), (6, 2)];
        assert_eq!(queries.roots.len(), extensions.len());
        for (&(earlier, message), (phase, round)) in queries.roots.iter().zip(extensions) {
            let (index, root) = message.expect("missing extension root in OOD input");
            assert_eq!(
                (earlier + 1, index),
                (phase, round),
                "out-of-order extension root"
            );
            assert_eq!(counts[phase], 1, "unexpected extension root count");
            assert_eq!(
                roots.get(&root).map(|pair| pair.1),
                Some(phase),
                "OOD root mismatch"
            );
        }
        let mut bindings = HashMap::<Digest512, (usize, BTreeSet<usize>)>::new();
        for item in log.values() {
            if let Item::Binding {
                context,
                root,
                phase,
                slot,
                count,
            } = item
            {
                let Some(&(ctx, round, width)) = roots.get(root) else {
                    panic!("unknown descriptor root");
                };
                assert!(
                    ctx == *context && round == *phase,
                    "incorrect binding context"
                );
                if *phase == 4 {
                    assert_eq!(*count, width, "wrong plain tree width");
                }
                let (expected, slots) = bindings
                    .entry(*root)
                    .or_insert_with(|| (*count, BTreeSet::new()));
                assert_eq!(*expected, *count, "inconsistent group sizes");
                assert!(slots.insert(*slot), "duplicate binding for descriptor slot");
            }
        }
        for (root, &(_, phase, width)) in &roots {
            if phase == 0 || (phase == 4 && width > 1) {
                let (count, slots) = bindings.get(root).expect("unbound group root");
                assert!(
                    slots.iter().copied().eq(0..*count),
                    "incomplete descriptor slots"
                );
            }
        }
        let bindings: usize = bindings.values().map(|(_, slots)| slots.len()).sum();
        assert!(bindings > 0);
        eprintln!(
            "audit shake_pcs_calls={} distinct_inputs={} max_input_bytes={} roots_per_phase={counts:?} authenticated_positions={leaves} root_bindings={bindings}",
            self.calls,
            self.inputs.len(),
            self.maximum
        );
        Authenticated { log, roots }
    }
}

#[cfg(test)]
#[path = "digest_tests.rs"]
mod tests;
