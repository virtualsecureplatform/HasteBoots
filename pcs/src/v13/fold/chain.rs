//! Registered layer schedule. Parallel execution is confined to the slot
//! methods, which collect sampled messages in registration order.

use super::{
    Auxiliary, Cell, GkrWriter,
    fractions::{self, Pair, Row, Samples},
};

// One slot is independent of every other slot between two challenges.
// The sample vector must have exactly one entry per slot in index order.
pub(crate) trait Workers {
    fn load(&mut self, depth: usize, leaf: bool) -> bool;
    fn samples(&self, leaf: bool, weights: &[Cell]) -> Vec<Samples>;
    fn bind(&mut self, leaf: bool, count: usize, x: Cell);
    fn child(&self, slot: usize, leaf: bool) -> Row;
}

pub(crate) struct Writer<'a, W> {
    aux: &'a Auxiliary,
    workers: W,
    depth: usize,
    slots: usize,
    base: usize,
    child_base: usize,
    pub(crate) first: Cell,
    pub(crate) zk: Cell,
    pub(crate) layers: Vec<LayerProof>,
    point: Vec<Cell>,
    weights: Vec<Vec<Cell>>,
    state: Pair,
}

impl<'a, W> Writer<'a, W> {
    pub(crate) fn new(
        aux: &'a Auxiliary,
        workers: W,
        depth: usize,
        slots: usize,
        base: usize,
        header: usize,
    ) -> Self {
        Self {
            aux,
            workers,
            depth,
            slots,
            base,
            child_base: fractions::child_base(header, slots),
            first: [0; 4],
            zk: [0; 4],
            layers: Vec::with_capacity(depth),
            point: Vec::with_capacity(depth),
            weights: Vec::new(),
            state: ([0; 4], [1, 0, 0, 0]),
        }
    }
}

impl<W: Workers> GkrWriter for Writer<'_, W> {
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
        if !self.workers.load(depth, depth == self.depth) {
            return None;
        }
        self.layers.push(LayerProof {
            alpha,
            polys: Vec::with_capacity(depth),
            rho: Vec::with_capacity(depth),
            children: Vec::new(),
            mu: [0; 4],
        });
        self.state = (fractions::initial(self.aux, self.base), [1, 0, 0, 0]);
        self.weights = fractions::weights(&self.point);
        Some(())
    }

    fn polynomial(&mut self, round: usize, _claim: Option<Cell>) -> Option<Row> {
        let d = self.layers.len();
        if d == 0 || round >= d {
            return None;
        }
        let layer = &mut self.layers[d - 1];
        if round != layer.rho.len() || round != layer.polys.len() {
            return None;
        }
        // Suffixes are generated high to low. Use the same index in bind.
        let weights = &self.weights[d - 1 - round];
        let values = self.workers.samples(d == self.depth, weights);
        let p = fractions::polynomial(
            self.aux,
            (self.base, round),
            &self.point,
            self.state,
            self.zk,
            layer.alpha,
            &values,
        );
        layer.polys.push(p);
        Some(p)
    }

    fn bind(&mut self, x: Cell) -> Option<()> {
        let d = self.layers.len();
        if d == 0 {
            return None;
        }
        let layer = &mut self.layers[d - 1];
        let round = layer.rho.len();
        if round >= d || layer.polys.len() != round + 1 {
            return None;
        }
        let count = self.weights[d - 1 - round].len();
        self.workers.bind(d == self.depth, count, x);
        self.state = fractions::update(self.aux, (self.base, round), &self.point, self.state, x);
        layer.rho.push(x);
        Some(())
    }

    fn children(&mut self) -> Option<Vec<Row>> {
        let d = self.layers.len();
        if d == 0 {
            return None;
        }
        let layer = &mut self.layers[d - 1];
        if layer.rho.len() != d {
            return None;
        }
        let mut out = Vec::with_capacity(self.slots);
        let mut i = 0;
        while i < self.slots {
            let row = self.workers.child(i, d == self.depth);
            out.push(fractions::masked(
                self.aux,
                fractions::row_offset(self.child_base, i),
                row,
            ));
            i += 1;
        }
        layer.children = out.clone();
        Some(out)
    }

    fn fold(&mut self, mu: Cell) -> Option<()> {
        let d = self.layers.len();
        if d == 0 {
            return None;
        }
        let layer = &mut self.layers[d - 1];
        layer.mu = mu;
        self.base = fractions::mask_offset(self.base, d);
        self.child_base = fractions::row_offset(self.child_base, self.slots);
        let mut point = Vec::with_capacity(d + 1);
        point.push(mu);
        point.extend_from_slice(&layer.rho);
        self.point = point;
        Some(())
    }
}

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

// The highest source bit selects identical copies. Store one, with
// implicit unit numerators at the leaves. Consume levels from the root.
pub(crate) struct Tree {
    leaves: Vec<Pair>,
    levels: Vec<Vec<Row>>,
    rows: Vec<Row>,
}

impl Tree {
    pub(crate) fn new(leaves: Vec<Pair>, depth: usize) -> Self {
        let levels = fractions::levels(&leaves, depth);
        Self {
            leaves,
            levels,
            rows: Vec::new(),
        }
    }

    pub(crate) fn root(&self) -> Option<Row> {
        let n = self.levels.len();
        if n == 0 || self.levels[n - 1].len() == 0 {
            return None;
        }
        Some(self.levels[n - 1][0])
    }

    pub(crate) fn load(&mut self, depth: usize, leaf: bool) -> bool {
        if leaf {
            self.rows = Vec::new();
        } else {
            let n = self.levels.len();
            if depth == 0 || depth > n || self.levels[n - depth].len() == 0 {
                return false;
            }
            // Move exactly one level. The untouched lower indices are
            // the remaining layers. No large row buffer is cloned.
            self.rows = core::mem::replace(&mut self.levels[n - depth], Vec::new());
        }
        true
    }
    pub(crate) fn child(&self, leaf: bool) -> Row {
        if leaf {
            fractions::leaf_row(self.leaves[0])
        } else {
            self.rows[0]
        }
    }

    pub(crate) fn samples(&self, leaf: bool, weights: &[Cell]) -> Samples {
        if weights.is_empty() {
            fractions::repeated(self.child(leaf))
        } else if leaf {
            fractions::leaf_samples(&self.leaves, weights)
        } else {
            fractions::samples(&self.rows, weights)
        }
    }

    pub(crate) fn bind(&mut self, leaf: bool, count: usize, x: Cell) {
        if leaf {
            fractions::bind_leaf(&mut self.leaves, count, x);
        } else {
            fractions::bind(&mut self.rows, count, x);
        }
    }
}
