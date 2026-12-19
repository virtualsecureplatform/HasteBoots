//! Witness-derived native comparison proof. The saved PBS trace and auxiliary
//! stream are borrowed for the whole branch, including the terminal opening.

use super::{Auxiliary, Cell, GkrLayout, GkrWriter, LiveTable, LookupTop, RegisteredBranch};
use crate::v13::{
    Salt,
    fold::fractions::{self, Pair, Row, Samples},
    kernel::{self, LookupTrace, StagePlan},
    rows::StageTrace,
};
use rayon::prelude::*;

const ONE: Cell = [1, 0, 0, 0];

/// Absorbed layer messages and the challenges used by the gate equations.
pub struct LayerProof {
    /// Per-slot batching base.
    pub alpha: Cell,
    /// Cubic coefficients in increasing degree order, one row per round.
    pub polys: Vec<[Cell; 4]>,
    /// One challenge per polynomial in absorption order.
    pub rho: Vec<Cell>,
    /// Masked child evaluations in request order.
    pub children: Vec<[Cell; 4]>,
    /// Fold challenge drawn after the child frame.
    pub mu: Cell,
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

// The highest source bit selects identical copies. Store one, with
// implicit unit numerators at the leaves. Consume levels from the root.
struct Tree {
    leaves: Vec<Pair>,
    levels: Vec<Vec<Row>>,
    rows: Vec<Row>,
}

impl Tree {
    fn build(
        trace: &impl LookupTrace,
        rotation: bool,
        slot: usize,
        bins: &[Cell],
        depth: usize,
    ) -> Option<Self> {
        let read = |i| {
            bins.get(kernel::fraction_bin(trace, rotation, slot, i)? as usize)
                .copied()
        };
        let count = 1usize << (depth - 1);
        let mut leaves = Vec::with_capacity(count);
        for i in 0..count {
            leaves.push((read(2 * i)?, read(2 * i + 1)?));
        }
        let mut levels = Vec::with_capacity(depth - 1);
        levels.push(fractions::bottom(&leaves));
        while levels.last()?.len() > 1 {
            levels.push(fractions::ascend(levels.last()?));
        }
        Some(Self {
            leaves,
            levels,
            rows: Vec::new(),
        })
    }

    fn child(&self, leaf: bool) -> Row {
        if leaf {
            fractions::leaf_row(self.leaves[0])
        } else {
            self.rows[0]
        }
    }

    fn samples(&self, leaf: bool, weights: &[Cell]) -> Samples {
        if weights.is_empty() {
            fractions::repeated(self.child(leaf))
        } else if leaf {
            fractions::leaf_samples(&self.leaves, weights)
        } else {
            fractions::samples(&self.rows, weights)
        }
    }

    fn bind(&mut self, leaf: bool, count: usize, x: Cell) {
        if leaf {
            fractions::bind_leaf(&mut self.leaves, count, x);
        } else {
            fractions::bind(&mut self.rows, count, x);
        }
    }
}

struct Writer<'a> {
    aux: &'a Auxiliary,
    trees: Vec<Tree>,
    depth: usize,
    base: usize,
    child_base: usize,
    first: Cell,
    zk: Cell,
    layers: Vec<LayerProof>,
    point: Vec<Cell>,
    weights: Vec<Vec<Cell>>,
    prefix: Cell,
    eq: Cell,
}

impl<'a> Writer<'a> {
    fn new(
        layout: GkrLayout,
        aux: &'a Auxiliary,
        trace: &(impl LookupTrace + Sync),
        groups: &[super::fold::LookupGroup],
    ) -> Option<(Self, LookupTop)> {
        let (base, rounds, _) = layout.regions(layout.slots)?;
        let depth = layout.layers;
        let slots = layout.slots;
        let bins = fractions::denominators(groups, layout.width)?;
        let trees: Vec<Tree> = (0..slots)
            .into_par_iter()
            .map(|i| Tree::build(trace, depth == 20, i, &bins, depth))
            .collect::<Option<_>>()?;
        let start = base + 12 * rounds + 4 * depth;
        let mut top = LookupTop {
            evals: Vec::with_capacity(slots),
            sums: Vec::with_capacity(slots),
            dens: Vec::with_capacity(slots),
            invs: Vec::with_capacity(slots),
        };
        for (i, t) in trees.iter().enumerate() {
            let (v, sum, den, inv) =
                fractions::header(aux, start + 28 * i, *t.levels.last()?.first()?)?;
            top.evals.push(v);
            top.sums.push(sum);
            top.dens.push(den);
            top.invs.push(inv);
        }
        Some((
            Self {
                aux,
                trees,
                depth,
                base,
                child_base: start + 48 * slots,
                first: [0; 4],
                zk: [0; 4],
                layers: Vec::with_capacity(depth),
                point: Vec::with_capacity(depth),
                weights: Vec::with_capacity(depth),
                prefix: [0; 4],
                eq: ONE,
            },
            top,
        ))
    }
}

impl GkrWriter for Writer<'_> {
    fn start(&mut self, first: Cell, zk: Cell) -> Option<()> {
        self.first = first;
        self.zk = zk;
        self.point.push(first);
        Some(())
    }

    fn begin(&mut self, depth: usize, alpha: Cell) -> Option<()> {
        if depth != self.layers.len() + 1 || depth != self.point.len() || depth > self.depth {
            return None;
        }
        for tree in &mut self.trees {
            tree.rows = if depth == self.depth {
                Vec::new()
            } else {
                tree.levels.pop()?
            };
        }
        self.layers.push(LayerProof {
            alpha,
            polys: Vec::with_capacity(depth),
            rho: Vec::with_capacity(depth),
            children: Vec::new(),
            mu: [0; 4],
        });
        self.prefix = fractions::initial(self.aux, self.base);
        self.eq = ONE;
        // Empty is the marker for the repeated high bit. Pop once per bind.
        self.weights.push(Vec::new());
        if depth > 1 {
            self.weights.push(vec![ONE]);
            for i in (1..depth - 1).rev() {
                self.weights
                    .push(fractions::suffix(self.weights.last()?, self.point[i]));
            }
        }
        Some(())
    }

    fn polynomial(&mut self, round: usize, _claim: Option<Cell>) -> Option<Row> {
        let d = self.layers.len();
        let layer = self.layers.last_mut()?;
        if round != layer.rho.len() || round != layer.polys.len() {
            return None;
        }
        let weights = self.weights.last()?;
        let sample = |t: &Tree| t.samples(d == self.depth, weights);
        // Indexed parallel collection preserves the registered slot order.
        let values: Vec<_> = if weights.len() >= 128 {
            self.trees.par_iter().map(sample).collect()
        } else {
            self.trees.iter().map(sample).collect()
        };
        let raw = fractions::cubic(
            self.eq,
            self.point[round],
            fractions::combine(layer.alpha, &values),
        );
        let p = fractions::blind(
            self.aux,
            self.base + 4 + 12 * round,
            self.base + 4 + 12 * d,
            self.prefix,
            self.zk,
            1 << (d - round - 1),
            raw,
        );
        layer.polys.push(p);
        Some(p)
    }

    fn bind(&mut self, x: Cell) -> Option<()> {
        let d = self.layers.len();
        let layer = self.layers.last_mut()?;
        let round = layer.rho.len();
        if layer.polys.len() != round + 1 {
            return None;
        }
        let count = self.weights.pop()?.len();
        let update = |t: &mut Tree| t.bind(d == self.depth, count, x);
        if count >= 128 {
            self.trees.par_iter_mut().for_each(update);
        } else {
            self.trees.iter_mut().for_each(update);
        }
        (self.prefix, self.eq) = fractions::advance(
            self.aux,
            self.base + 4 + 12 * round,
            self.prefix,
            self.eq,
            self.point[round],
            x,
        );
        layer.rho.push(x);
        Some(())
    }

    fn children(&mut self) -> Option<Vec<Row>> {
        let d = self.layers.len();
        let layer = self.layers.last_mut()?;
        if layer.rho.len() != d {
            return None;
        }
        layer.children = self
            .trees
            .iter()
            .enumerate()
            .map(|(i, t)| {
                fractions::masked(self.aux, self.child_base + 28 * i, t.child(d == self.depth))
            })
            .collect();
        Some(layer.children.clone())
    }

    fn fold(&mut self, mu: Cell) -> Option<()> {
        let d = self.layers.len();
        let layer = self.layers.last_mut()?;
        layer.mu = mu;
        self.base += 4 + 12 * d;
        self.child_base += 28 * self.trees.len();
        self.point.clear();
        self.point.push(mu);
        self.point.extend_from_slice(&layer.rho);
        Some(())
    }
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
        let (mut writer, top) = Writer::new(self, aux, trace, &draws.groups)?;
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
