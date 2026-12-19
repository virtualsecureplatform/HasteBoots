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
        let domain = Domain::Online(slot, salt).shake();
        let prove = |layout: GkrLayout, mult: &Hash| {
            let pre = kernel::lookup_child(&domain, &roots.aux, mult, &LOOKUP);
            layout.prove(slot, salt, pre, trace, aux, 9, 1)
        };
        let rotation = prove(GkrLayout::rotation(), &roots.rotation)?;
        let switching = prove(GkrLayout::switching(), &roots.switching)?;
        Some(Self {
            rotation,
            switching,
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
        let draws = super::draw_tables(slot, salt, pre, &views, fuel, attempts)?;
        let (mut writer, top) = build(self, aux, trace, &draws.groups)?;
        let layers = draws.begin_layers(self.slots, top)?;
        let (registered, stage) = layers.finish(self, aux, trace, &mut writer)?;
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
