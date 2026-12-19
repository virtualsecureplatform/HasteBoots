//! Witness-derived native comparison proof. The saved PBS trace and auxiliary
//! stream are borrowed for the whole branch, including the terminal opening.

use super::{Auxiliary, Cell, GkrLayout, LiveTable, LookupTop, RegisteredBranch};
use crate::v13::{
    Salt,
    fold::{
        chain::{Tree, Workers, Writer},
        fractions::{self, Row, Samples},
    },
    kernel::{self, LookupTrace, StagePlan},
    rows::StageTrace,
};
use rayon::prelude::*;

pub use crate::v13::fold::chain::LayerProof;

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
