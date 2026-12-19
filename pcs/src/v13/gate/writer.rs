//! Witness-derived native comparison proof. The saved PBS trace and auxiliary
//! stream are borrowed for the whole branch, including the terminal opening.

use super::{Auxiliary, Cell, GkrLayout, LiveTable, LookupTop, RegisteredBranch};
use crate::v13::{
    Domain, Salt,
    body::Hash,
    fold::{
        chain::{Tree, Workers, Writer},
        fractions::{self, Row, Samples},
    },
    kernel::{self, LookupTrace, StagePlan},
    rows::StageTrace,
};
use rayon::prelude::*;

pub use crate::v13::fold::chain::LayerProof;

static LOOKUP: kernel::LookupFrames = kernel::LookupFrames {
    upfront: *include_bytes!("../lookup_aux.bin"),
    commitment: *include_bytes!("../lookup_mult.bin"),
    counts: *include_bytes!("../lookup_empty.bin"),
    fork: kernel::ForkParts {
        ask: *include_bytes!("../lookup_ask.bin"),
        reply: *include_bytes!("../reply.bin"),
        checkpoint: *include_bytes!("../checkpoint.bin"),
        child: *include_bytes!("../lookup_child.bin"),
        identity: *include_bytes!("../identity.bin"),
        receipt: *include_bytes!("../receipt.bin"),
    },
};

/// Responses of the two checked comparison branches, in program order.
/// These public oracle answers precede the separate stage answers in
/// the registered replay record. They do not include the four roots.
pub struct ComparisonRecord(kernel::ReplyTape);

impl ComparisonRecord {
    /// Every seed, checkpoint, consumed word and receipt, including rejects.
    pub fn replies(&self) -> &[u8] {
        &self.0.bytes
    }

    /// Number of start and output observations in the shared log.
    pub fn commands(&self) -> usize {
        self.0.commands
    }

    /// Number of oracle starts, including the two empty field requests.
    pub fn starts(&self) -> usize {
        self.0.starts
    }

    /// Sum of request lengths before the slot and salt domain.
    pub fn absorbed(&self) -> usize {
        self.0.absorbed
    }

    /// SHAKE256 input rate blocks including the domain and final padding.
    pub fn rate_blocks(&self) -> usize {
        self.0.blocks
    }
}

// Only the serial transcript callbacks touch the tape. Parallel tree
// workers have no reference to the oracle or its answers.
struct Recording {
    domain: sha3::Shake256,
    log: std::cell::RefCell<kernel::ReplyTape>,
}

impl Recording {
    fn new(slot: u64, salt: Salt) -> Option<Self> {
        let mut bytes = Vec::new();
        // 2 forks, 347 scalar receipts and at most 9 trials per scalar.
        bytes.try_reserve_exact(2 * 192 + 347 * (64 + 9 * 8)).ok()?;
        Some(Self {
            domain: Domain::Online(slot, salt).shake(),
            log: std::cell::RefCell::new(kernel::ReplyTape::new(bytes)),
        })
    }
}

impl kernel::ForkOracle for Recording {
    fn read64(&self, input: &[u8]) -> Hash {
        let bytes = self.domain.read64(input);
        let mut log = self.log.borrow_mut();
        log.request(input.len());
        log.read(&bytes);
        bytes
    }

    fn start(&self, input: &[u8]) {
        self.domain.start(input);
        self.log.borrow_mut().request(input.len());
    }
}

impl kernel::LiveXof<super::Streams> for Recording {
    fn open(&self, pending: &[u8], tag: &[u8; 34]) -> super::Streams {
        self.log.borrow_mut().request(pending.len());
        self.domain.open(pending, tag)
    }

    fn trial(&self, state: &mut super::Streams) -> [u8; 8] {
        let word = self.domain.trial(state);
        self.log.borrow_mut().read(&word);
        word
    }

    fn absorb(&self, state: &mut super::Streams, bytes: &[u8; 8]) {
        self.domain.absorb(state, bytes);
    }

    fn digest(&self, state: super::Streams) -> Hash {
        let len = state.receipt_len;
        let bytes = self.domain.digest(state);
        let mut log = self.log.borrow_mut();
        log.request(len);
        log.read(&bytes);
        bytes
    }
}

/// Commitments available before the comparison challenges. The caller
/// must derive all three from this job's private rows in the online domain.
pub struct ComparisonRoots {
    /// Upfront auxiliary mask commitment.
    pub aux: Hash,
    /// Blind rotation multiplicity commitment.
    pub rotation: Hash,
    /// Key switching multiplicity commitment.
    pub switching: Hash,
}

/// The two comparison transcripts for one registration.
pub struct Comparisons {
    /// First branch, including the opening of the 18-source bank.
    pub rotation: NativeBranch,
    /// Second branch, including the opening of the 25-source bank.
    pub switching: NativeBranch,
    /// Shared record of the two branches.
    pub record: ComparisonRecord,
}

impl Comparisons {
    /// Derive both children and prove the comparisons with the registered
    /// budgets, in transcript order. Discard the whole job on failure.
    pub fn prove(
        slot: u64,
        salt: Salt,
        roots: &ComparisonRoots,
        trace: &StageTrace<'_>,
        aux: &Auxiliary,
    ) -> Option<Self> {
        let domain = Recording::new(slot, salt)?;
        let prove = |layout: GkrLayout, mult: &Hash| {
            let pre = kernel::lookup_child(&domain, &roots.aux, mult, &LOOKUP);
            layout.prove_with(&domain, slot, salt, pre, trace, aux, 9, 1)
        };
        let rotation = prove(GkrLayout::rotation(), &roots.rotation)?;
        let switching = prove(GkrLayout::switching(), &roots.switching)?;
        Some(Self {
            rotation,
            switching,
            record: ComparisonRecord(domain.log.into_inner()),
        })
    }

    /// Expand both sets of challenges for the gate, preserving group order.
    pub fn columns<'a>(
        &self,
        br: &'a mut [Cell; 1534],
        ks: &'a mut [Cell; 255],
    ) -> Option<super::LookupColumns<'a>> {
        super::LookupColumns::build(
            self.rotation.registered.batch(),
            self.switching.registered.batch(),
            br,
            ks,
        )
    }
}

/// Public messages and derived challenges for one registered branch.
/// No unmasked fraction, trace row or private pad is returned.
pub struct NativeBranch {
    /// Top, terminal, delta and transcript through the final receipt.
    pub registered: RegisteredBranch,
    /// Initial fold challenge.
    pub first: Cell,
    /// Scalar multiplying every layer mask.
    pub zk: Cell,
    /// Increasing GKR depths.
    pub layers: Vec<LayerProof>,
    /// Deferred opening for the same final query.
    pub stage: StagePlan,
}

impl Workers for Vec<Tree> {
    fn load(&mut self, depth: usize, leaf: bool) -> bool {
        self.iter_mut().all(|tree| tree.load(depth, leaf))
    }

    fn samples(&self, leaf: bool, weights: &[Cell]) -> Vec<Samples> {
        let sample = |tree: &Tree| tree.samples(leaf, weights);
        // Both iterators preserve the slot index in their output.
        if weights.len() >= 128 {
            self.par_iter().map(sample).collect()
        } else {
            self.iter().map(sample).collect()
        }
    }

    fn bind(&mut self, leaf: bool, count: usize, x: Cell) {
        let update = |tree: &mut Tree| tree.bind(leaf, count, x);
        if count >= 128 {
            self.par_iter_mut().for_each(update);
        } else {
            self.iter_mut().for_each(update);
        }
    }

    fn child(&self, slot: usize, leaf: bool) -> Row {
        self[slot].child(leaf)
    }
}

fn build<'a>(
    layout: GkrLayout,
    aux: &'a Auxiliary,
    trace: &(impl LookupTrace + Sync),
    groups: &[super::fold::LookupGroup],
) -> Option<(Writer<'a, Vec<Tree>>, LookupTop)> {
    let (base, rounds, _) = layout.regions(layout.slots)?;
    let depth = layout.layers;
    let slots = layout.slots;
    let bins = fractions::denominators(groups, layout.width)?;
    let trees: Vec<Tree> = (0..slots)
        .into_par_iter()
        .map(|i| {
            let leaves = kernel::fraction_leaves(trace, depth == 20, i, depth, &bins)?;
            Some(Tree::new(leaves, depth))
        })
        .collect::<Option<_>>()?;
    let start = fractions::header_base(base, rounds, depth);
    let mut top = LookupTop {
        evals: Vec::with_capacity(slots),
        sums: Vec::with_capacity(slots),
        dens: Vec::with_capacity(slots),
        invs: Vec::with_capacity(slots),
    };
    for (i, t) in trees.iter().enumerate() {
        let (v, sum, den, inv) =
            fractions::header(aux, fractions::row_offset(start, i), t.root()?)?;
        top.evals.push(v);
        top.sums.push(sum);
        top.dens.push(den);
        top.invs.push(inv);
    }
    Some((Writer::new(aux, trees, depth, slots, base, start), top))
}

impl GkrLayout {
    /// Prove one comparison branch using the registered child transcript.
    /// Pass this job's saved trace and private auxiliary stream. Discard
    /// the job on failure, including exhaustion of any challenge budget.
    pub fn prove(
        self,
        slot: u64,
        salt: Salt,
        pre: Vec<u8>,
        trace: &StageTrace<'_>,
        aux: &Auxiliary,
        fuel: usize,
        attempts: usize,
    ) -> Option<NativeBranch> {
        let domain = Domain::Online(slot, salt).shake();
        self.prove_with(&domain, slot, salt, pre, trace, aux, fuel, attempts)
    }

    fn prove_with(
        self,
        domain: &impl kernel::LiveXof<super::Streams>,
        slot: u64,
        salt: Salt,
        pre: Vec<u8>,
        trace: &StageTrace<'_>,
        aux: &Auxiliary,
        fuel: usize,
        attempts: usize,
    ) -> Option<NativeBranch> {
        let rotation = self.layers == 20;
        let tables = (0..if rotation { 3 } else { 5 })
            .map(|g| kernel::comparison_table(rotation, g))
            .collect::<Option<Vec<_>>>()?;
        let views: Vec<_> = tables
            .iter()
            .map(|(start, rows)| LiveTable {
                start: *start,
                rows,
            })
            .collect();
        let draws = super::draw_tables_with(domain, slot, salt, pre, &views, fuel, attempts)?;
        let (mut writer, top) = build(self, aux, trace, &draws.groups)?;
        let layers = draws.begin_layers(self.slots, top)?;
        let (registered, stage) =
            layers.run_layers_with(domain, self, aux, &mut writer, |_, mu, rho| {
                super::terminal_bank(trace, aux, mu, rho)
            })?;
        Some(NativeBranch {
            registered,
            first: writer.first,
            zk: writer.zk,
            layers: writer.layers,
            stage,
        })
    }
}

#[cfg(test)]
mod tests;
