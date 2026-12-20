//! Registered gate sumcheck from the parent before the finish frame.
//! The caller supplies the registered circuit and completed auxiliary memory.

use super::{
    Domain, body,
    fold::{self, Auxiliary, Cell, Gate, GateExpr, GateTable},
    kernel,
};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};

pub use kernel::{ForkFinish, WhirCounts, WhirReport};

pub(super) static FORK: kernel::ForkFrames = kernel::ForkFrames {
    ask: *include_bytes!("ask.bin"),
    reply: *include_bytes!("reply.bin"),
    checkpoint: *include_bytes!("checkpoint.bin"),
    child: *include_bytes!("child.bin"),
    identity: *include_bytes!("identity.bin"),
    receipt: *include_bytes!("receipt.bin"),
};

pub(super) struct Arithmetic;

impl kernel::WhirField for Arithmetic {
    #[inline]
    fn add(&self, a: Cell, b: Cell) -> Cell {
        fold::gate_add(a, b)
    }

    #[inline]
    fn sub(&self, a: Cell, b: Cell) -> Cell {
        fold::gate_difference(a, b)
    }

    #[inline]
    fn mac(&self, a: Cell, b: Cell, c: Cell) -> Cell {
        super::veil::gate_product(a, b, c)
    }
}

impl kernel::WhirScale for Arithmetic {
    #[inline]
    fn scale(&self, value: Cell, point: u64) -> Cell {
        fold::gate_scale(value, point)
    }

    #[inline]
    fn square(&self, point: u64) -> u64 {
        fold::lane_mac(0, point, point)
    }
}

impl kernel::WhirDomain for Arithmetic {
    #[inline]
    fn point(&self, position: usize, bits: usize) -> Option<u64> {
        fold::opening::coset_point(position, bits)
    }

    #[inline]
    fn inverse(&self, position: usize, bits: usize) -> Option<u64> {
        fold::opening::inverse_point(position, bits)
    }
}

impl kernel::WhirMix for Arithmetic {
    #[inline]
    fn scaled_sum(&self, acc: Cell, power: Cell, word: u64) -> Cell {
        fold::opening::scaled_sum(acc, power, word)
    }
}

impl kernel::WhirWeights for Arithmetic {
    #[inline]
    fn bind(&self, weights: &mut [Cell; 32768], half: usize, alpha: Cell) -> bool {
        fold::opening::bind(weights, half, alpha)
    }

    #[inline]
    fn add64(&self, weights: &mut [Cell; 32768], power: Cell, point: Cell, base: bool) {
        fold::opening::shift_one(weights, 64, power, point, base)
    }
}

impl kernel::WhirMatrix for Arithmetic {
    #[inline]
    fn equality(&self, r: &[Cell; 11], z: &[Cell; 11]) -> Cell {
        fold::opening::gate_equality(r, z)
    }

    #[inline]
    fn diagonal(
        &self,
        fold: Cell,
        rho: Cell,
        eq: Cell,
        y: Cell,
        sent: &[Cell; 4],
        initial: Cell,
        terminal: Cell,
        constants: &[Cell; 3],
    ) -> Cell {
        fold::opening::gate_diagonal(fold, rho, eq, y, sent, initial, terminal, constants)
    }

    #[inline]
    fn claims(
        &self,
        beta: Cell,
        aux: Cell,
        br: Cell,
        ks: Cell,
        y: Cell,
        fold: Cell,
        terminal: Cell,
        cross: &[Cell; 12],
    ) -> [Cell; 4] {
        fold::opening::claims(beta, aux, br, ks, y, fold, terminal, cross)
    }

    #[inline]
    fn sigma(&self, eta: Cell, values: &[Cell; 4], mask: Cell) -> Cell {
        fold::opening::sigma(eta, values, mask)
    }

    #[inline]
    fn weights(
        &self,
        beta: Cell,
        aux: &mut [Cell; 32768],
        br: &[Cell; 1534],
        ks: &[Cell; 255],
        gate: &[Cell; 32768],
    ) {
        fold::opening::public_weights(beta, aux, br, ks, gate)
    }
}

impl kernel::WhirColumns for fold::ledger::PublicCircuit<'_> {
    fn columns(
        &self,
        x: &kernel::WhirBatch,
        aux: &mut [Cell; 32768],
        gate: &mut [Cell; 32768],
    ) -> Option<[Cell; 3]> {
        fold::ledger::public_columns(
            x.lin,
            &x.z,
            x.fold,
            self.gates,
            self.constants,
            &self.angles,
            &self.left,
            &self.right,
            self.br,
            self.ks,
            aux,
            gate,
        )
    }
}

impl kernel::WhirColumns for fold::ledger::RetainedCircuit<'_> {
    fn columns(
        &self,
        x: &kernel::WhirBatch,
        aux: &mut [Cell; 32768],
        gate: &mut [Cell; 32768],
    ) -> Option<[Cell; 3]> {
        fold::ledger::retained_columns(x.lin, &x.z, x.fold, self, aux, gate)
    }
}

pub(super) struct CachedColumns {
    gates: Vec<fold::Gate>,
    ledger: fold::ledger::LedgerAt,
}

impl kernel::WhirColumns for CachedColumns {
    fn columns(
        &self,
        x: &kernel::WhirBatch,
        aux: &mut [Cell; 32768],
        gate: &mut [Cell; 32768],
    ) -> Option<[Cell; 3]> {
        fold::ledger::cached_columns(x.lin, &x.z, x.fold, &self.gates, &self.ledger, aux, gate)
    }
}

impl kernel::ChallengeOracle for Shake256 {
    fn bytes<const N: usize>(&self, input: &[u8]) -> [u8; N] {
        let mut state = self.clone();
        state.update(input);
        let mut out = [0; N];
        state.finalize_xof().read(&mut out);
        out
    }
}

impl kernel::ForkOracle for Shake256 {
    fn read64(&self, input: &[u8]) -> [u8; 64] {
        let mut state = self.clone();
        state.update(input);
        let mut out = [0; 64];
        state.finalize_xof().read(&mut out);
        out
    }

    fn start(&self, input: &[u8]) {
        let mut state = self.clone();
        state.update(input);
        let _ = state.finalize_xof();
    }
}

/// Exact child transcript growth for a completed segment, including receipts.
pub const SEGMENT_BYTES: usize = 35907;

#[cfg(test)]
const Z: &[u8] = b"AuxZkBatch gate sc z";

/// A successful gate segment, including the transcript for the next phase.
pub struct Segment<'a> {
    rows: [&'a Auxiliary; 4],
    br: &'a [Cell; 1534],
    ks: &'a [Cell; 255],
    claims: [Cell; 2],
    factors: (fold::SparseColumn, fold::SparseColumn, fold::SparseColumn),
    product: fold::SparseColumn,
    masks: (fold::SparseColumn, fold::SparseColumn),
    ledgers: (fold::SparseColumn, fold::SparseColumn),
    domain: Shake256,
    fuel: usize,
    /// Root folding challenge drawn after the gate terminal frame.
    root: Cell,
    /// Linear batching coefficient bound to the multiplicity claims.
    lin: Cell,
    /// Wire fields in increasing round order.
    proof: body::Gate,
    /// Transcript through the root folding receipt.
    post: Vec<u8>,
    /// Equality point, masking scalar and fold challenges.
    challenges: ([Cell; 11], Cell, [Cell; 11]),
    /// Number of eight-byte trials, including rejected words.
    trials: usize,
}

pub(super) struct Streams {
    reader: sha3::Shake256Reader,
    receipt: Shake256,
    receipt_len: usize,
}

impl kernel::LiveXof<Streams> for Shake256 {
    fn open(&self, pending: &[u8], tag: &[u8; 34]) -> Streams {
        let mut request = self.clone();
        request.update(pending);
        let mut receipt = self.clone();
        receipt.update(tag);
        Streams {
            reader: request.finalize_xof(),
            receipt,
            receipt_len: tag.len(),
        }
    }

    fn trial(&self, state: &mut Streams) -> [u8; 8] {
        let mut bytes = [0; 8];
        state.reader.read(&mut bytes);
        bytes
    }

    fn absorb(&self, state: &mut Streams, bytes: &[u8; 8]) {
        state.receipt.update(bytes);
        state.receipt_len += bytes.len();
    }

    fn digest(&self, state: Streams) -> [u8; 64] {
        let mut digest = [0; 64];
        state.receipt.finalize_xof().read(&mut digest);
        digest
    }
}

struct Engine<'a> {
    aux: &'a Auxiliary,
    gates: &'a [Gate],
    row: &'a Auxiliary,
    gm: usize,
    rho: Cell,
    weights: &'a mut [Cell; 2048],
    table: &'a mut GateTable,
}

impl kernel::GateEngine for Engine<'_> {
    fn message(&self, i: usize, claim: Cell) -> Option<[Cell; 4]> {
        fold::gate_round(self.aux, self.gm, self.table, i, self.rho, claim)
    }

    fn advance(&mut self, i: usize, p: &[Cell; 4], z: Cell) -> Option<Cell> {
        let next = fold::gate_next(p, z);
        if !fold::gate_bind(self.table, i, z) {
            return None;
        }
        Some(next)
    }

    fn terminal(&mut self, z: &[Cell; 11]) -> Option<[Cell; 4]> {
        fold::gate_weights(z, self.weights);
        fold::gate_sent(self.aux, self.gates, self.row, self.weights)
    }
}

/// A registered lookup table before the two challenges are drawn.
pub struct LiveTable<'a> {
    /// First destination in the short lookup column.
    pub start: usize,
    /// Base-field rows in registration order.
    pub rows: &'a [Vec<u64>],
}

impl kernel::ShiftTest<fold::LookupGroup> for LiveTable<'_> {
    fn candidate(&self, y: Cell, z: Cell) -> Option<fold::LookupGroup> {
        fold::lookup_try(self.start, self.rows, y, z).map(|(_, group)| group)
    }
}

/// Draw y and retry z from the supplied child transcript. Returns the
/// extended transcript, y, z, the accepted group and total word trials.
pub fn draw_table(
    slot: u64,
    salt: super::Salt,
    mut pre: Vec<u8>,
    table: LiveTable<'_>,
    fuel: usize,
    attempts: usize,
) -> Option<(Vec<u8>, Cell, Cell, fold::LookupGroup, usize)> {
    if fuel > (usize::MAX - 34) / 8 {
        return None;
    }
    table.start.checked_add(table.rows.len())?;
    attempts.checked_add(1)?.checked_mul(fuel)?;
    let growth = attempts.checked_mul(1368)?.checked_add(1356)?;
    pre.try_reserve_exact(growth).ok()?;
    let domain = Domain::Online(slot, salt).shake();
    kernel::live_table(
        &domain,
        pre,
        include_bytes!("scalar.bin"),
        fuel,
        attempts,
        &table,
    )
}

/// Completed lookup challenges for one branch, in registration order.
pub struct BranchDraws {
    slot: u64,
    salt: super::Salt,
    fuel: usize,
    /// Transcript after the last accepted reciprocal challenge.
    post: Vec<u8>,
    /// Per-table hash and shift, used by the subsequent layer prover.
    pairs: Vec<(Cell, Cell)>,
    /// Compressed tables retained until the branch delta is available.
    groups: Vec<fold::LookupGroup>,
    /// Eight-byte trials across all tables, including rejections.
    trials: usize,
}

impl BranchDraws {
    /// Return the ordered table challenges used to construct the top.
    pub fn pairs(&self) -> &[(Cell, Cell)] {
        &self.pairs
    }
}

/// Draw every registered table from the same child transcript and domain.
/// On any failed draw the entire branch aborts.
pub fn draw_tables(
    slot: u64,
    salt: super::Salt,
    pre: Vec<u8>,
    tables: &[LiveTable<'_>],
    fuel: usize,
    attempts: usize,
) -> Option<BranchDraws> {
    let domain = Domain::Online(slot, salt).shake();
    draw_tables_with(&domain, slot, salt, pre, tables, fuel, attempts)
}

fn draw_tables_with(
    domain: &impl kernel::LiveXof<Streams>,
    slot: u64,
    salt: super::Salt,
    mut pre: Vec<u8>,
    tables: &[LiveTable<'_>],
    fuel: usize,
    attempts: usize,
) -> Option<BranchDraws> {
    if fuel > (usize::MAX - 34) / 8 {
        return None;
    }
    for table in tables {
        table.start.checked_add(table.rows.len())?;
    }
    if !tables.is_empty() {
        attempts
            .checked_add(1)?
            .checked_mul(fuel)?
            .checked_mul(tables.len())?;
        let growth = attempts.checked_mul(1368)?.checked_add(1356)?;
        pre.try_reserve_exact(growth.checked_mul(tables.len())?)
            .ok()?;
    }
    let (post, pairs, groups, trials) = kernel::live_tables(
        domain,
        pre,
        include_bytes!("scalar.bin"),
        fuel,
        attempts,
        tables,
    )?;
    Some(BranchDraws {
        slot,
        salt,
        fuel,
        post,
        pairs,
        groups,
        trials,
    })
}

pub use kernel::LookupTop;

/// Branch state immediately after absorbing the registered top frame.
pub struct BranchLayers {
    draws: BranchDraws,
    top: LookupTop,
}

/// Completed lookup branch, including the retained inputs to the gate.
pub struct RegisteredBranch {
    /// Transcript through the delta receipt.
    pub post: Vec<u8>,
    /// Eight-byte trials including the table, layer and delta draws.
    pub trials: usize,
    /// Public table challenges, in first-occurrence order.
    pub pairs: Vec<(Cell, Cell)>,
    /// Masked root evaluations in request order.
    pub evals: Vec<[Cell; 4]>,
    /// Masked denominator products.
    pub dens: Vec<Cell>,
    /// Masked inverse witnesses.
    pub invs: Vec<Cell>,
    /// Absorbed terminal frame, including its tag and length prefixes.
    pub terminal_frame: Vec<u8>,
    /// Masked sums in the order committed by the top frame.
    pub sums: Vec<Cell>,
    groups: Vec<fold::LookupGroup>,
    delta: Cell,
}

impl BranchDraws {
    /// Slots count request repetitions, which may exceed the table count.
    pub fn begin_layers(mut self, slots: usize, top: LookupTop) -> Option<BranchLayers> {
        let bound = slots.checked_mul(231)?.checked_add(80)?;
        self.post.try_reserve_exact(bound).ok()?;
        self.post = kernel::lookup_top(self.post, slots, &top)?;
        Some(BranchLayers { draws: self, top })
    }
}

/// Native branch layout. The top must have the registered number of slots.
#[derive(Clone, Copy)]
pub struct GkrLayout {
    /// First word of the multiplicity vector in auxiliary memory.
    offset: usize,
    /// Total number of multiplicity words before the four blind words.
    width: usize,
    /// Registered number of GKR layers.
    layers: usize,
    /// Number of four-lane sources in the registered terminal bank.
    sources: usize,
    slots: usize,
}

impl GkrLayout {
    /// Registered native blind rotation.
    pub fn rotation() -> Self {
        Self {
            offset: 0,
            width: kernel::rotation_width(),
            layers: 20,
            sources: 18,
            slots: 18,
        }
    }

    /// Registered native key switching.
    pub fn switching() -> Self {
        Self {
            offset: 21504,
            width: kernel::switching_width(),
            layers: 10,
            sources: 25,
            slots: 13,
        }
    }

    fn regions(self, slots: usize) -> Option<(usize, usize, std::ops::Range<usize>)> {
        if slots != self.slots {
            return None;
        }
        let offset = self.offset.checked_add(self.width)?.checked_add(4)?;
        let n = self.layers;
        let rounds = n.checked_mul(n.checked_add(1)?)? / 2;
        let masks = rounds.checked_mul(12)?.checked_add(n.checked_mul(4)?)?;
        let stride = n.checked_mul(28)?.checked_add(48)?;
        let start = offset
            .checked_add(masks)?
            .checked_add(slots.checked_mul(stride)?)?;
        let end = start.checked_add(self.sources.checked_mul(4)?)?;
        if self.sources == 0 || end > 32264 {
            return None;
        }
        Some((offset, rounds, start..end))
    }
}

pub use fold::GkrWriter;

impl<W: GkrWriter> GkrWriter for &mut W {
    fn start(&mut self, first: Cell, zk: Cell) -> Option<()> {
        (**self).start(first, zk)
    }
    fn begin(&mut self, depth: usize, alpha: Cell) -> Option<()> {
        (**self).begin(depth, alpha)
    }
    fn polynomial(&mut self, round: usize, claim: Option<Cell>) -> Option<[Cell; 4]> {
        (**self).polynomial(round, claim)
    }
    fn bind(&mut self, rho: Cell) -> Option<()> {
        (**self).bind(rho)
    }
    fn children(&mut self) -> Option<Vec<[Cell; 4]>> {
        (**self).children()
    }
    fn fold(&mut self, mu: Cell) -> Option<()> {
        (**self).fold(mu)
    }
}

// Split the final point [mu, rho...] after the two low lane bits.
// The physical bank is evaluated once for both the terminal and stage frames.
fn terminal_bank<S: fold::StageRead>(
    trace: &S,
    aux: &Auxiliary,
    mu: Cell,
    rho: &[Cell],
) -> Option<(Vec<Cell>, kernel::StagePlan)> {
    if rho.len() == 20 {
        let (query, x, y) = fold::rotation_query(mu, rho);
        let bank = fold::rotation_bank(trace, &query)?;
        let values = fold::rotation_values(&bank, x, y);
        Some((
            values,
            kernel::masked_rotation_stage(bank, &fold::rotation_pads(aux)),
        ))
    } else if rho.len() == 10 {
        let query = fold::switching_query(mu, rho);
        let bank = fold::switching_bank(trace, &query)?;
        let values = fold::switching_values(&bank);
        Some((
            values,
            kernel::masked_switching_stage(bank, &fold::switching_pads(aux)),
        ))
    } else {
        None
    }
}

struct LayerCursor<'a, D> {
    post: Vec<u8>,
    trials: usize,
    domain: &'a D,
    fuel: usize,
}

impl<D: kernel::LiveXof<Streams>> LayerCursor<'_, D> {
    fn draw(&mut self, request: kernel::GkrRequest) -> Option<Cell> {
        let (post, x, total) = kernel::gkr_draw(
            self.domain,
            std::mem::take(&mut self.post),
            include_bytes!("scalar.bin"),
            request,
            self.fuel,
            self.trials,
        )?;
        self.post = post;
        self.trials = total;
        Some(x)
    }
}

impl<D: kernel::LiveXof<Streams>> fold::LayerDraw for LayerCursor<'_, D> {
    fn alpha(&mut self) -> Option<Cell> {
        self.draw(kernel::GkrRequest::Alpha)
    }
    fn rho(&mut self, depth: usize, round: usize, p: [Cell; 4]) -> Option<Cell> {
        self.draw(kernel::GkrRequest::Rho(depth, round, p))
    }
    fn mu(&mut self, depth: usize, children: Vec<[Cell; 4]>) -> Option<Cell> {
        self.draw(kernel::GkrRequest::Mu(depth, children))
    }
}

impl BranchLayers {
    /// Input and challenge pairs for the layer prover.
    pub fn inputs(&self) -> (&[u8], &[(Cell, Cell)]) {
        (&self.draws.post, &self.draws.pairs)
    }

    /// Execute GKR and derive the terminal and deferred stage from the same trace.
    /// Use the returned stage plan for this branch's opening.
    pub fn finish(
        self,
        layout: GkrLayout,
        aux: &Auxiliary,
        trace: &super::rows::StageTrace<'_>,
        writer: &mut impl GkrWriter,
    ) -> Option<(RegisteredBranch, kernel::StagePlan)> {
        self.run_layers(layout, aux, writer, |_, mu, rho| {
            terminal_bank(trace, aux, mu, rho)
        })
    }

    fn run_layers<W: GkrWriter, T>(
        self,
        layout: GkrLayout,
        aux: &Auxiliary,
        writer: &mut W,
        terminal: impl FnOnce(&mut W, Cell, &[Cell]) -> Option<(Vec<Cell>, T)>,
    ) -> Option<(RegisteredBranch, T)> {
        let domain = Domain::Online(self.draws.slot, self.draws.salt).shake();
        self.run_layers_with(&domain, layout, aux, writer, terminal)
    }

    fn run_layers_with<W: GkrWriter, T>(
        self,
        domain: &impl kernel::LiveXof<Streams>,
        layout: GkrLayout,
        aux: &Auxiliary,
        writer: &mut W,
        terminal: impl FnOnce(&mut W, Cell, &[Cell]) -> Option<(Vec<Cell>, T)>,
    ) -> Option<(RegisteredBranch, T)> {
        let BranchDraws {
            fuel,
            post,
            groups,
            trials,
            pairs,
            ..
        } = self.draws;
        let slots = self.top.sums.len();
        let (offset, rounds, region) = layout.regions(slots)?;
        let n = layout.layers;
        let mut cursor = LayerCursor {
            post,
            trials,
            domain,
            fuel,
        };
        // Each draw adds at most 1360 bytes. Allow nine bytes per ordinal.
        let draws = 2 + 2 * n + rounds;
        let growth = draws * 1360 + 62 + rounds * 193 + n * (64 + 132 * slots);
        cursor.post.try_reserve_exact(growth).ok()?;
        let first = cursor.draw(kernel::GkrRequest::First)?;
        let zk = cursor.draw(kernel::GkrRequest::Mask(offset))?;
        writer.start(first, zk)?;
        let mut online = fold::OnlineLayers {
            cursor,
            writer,
            slots,
            claim: None,
        };
        let (last_mu, last_rho) = fold::collect_layers(&mut online, n, first)?;
        let (values, stage) = terminal(online.writer, last_mu, &last_rho)?;
        let mut cursor = online.cursor;
        if values.len() != layout.sources {
            return None;
        }
        let rows = kernel::terminal_rows(&values, aux, region.start);
        let suffix = kernel::gkr_terminal(&rows);
        cursor.trials.checked_add(fuel)?;
        cursor
            .post
            .try_reserve_exact(suffix.len().checked_add(1378)?)
            .ok()?;
        cursor.post.extend_from_slice(&suffix);
        let (post, delta, trials) = kernel::live_delta(
            cursor.domain,
            cursor.post,
            include_bytes!("scalar.bin"),
            fuel,
            cursor.trials,
        )?;
        Some((
            RegisteredBranch {
                post,
                trials,
                pairs,
                evals: self.top.evals,
                sums: self.top.sums,
                dens: self.top.dens,
                invs: self.top.invs,
                terminal_frame: suffix,
                groups,
                delta,
            },
            stage,
        ))
    }
}

impl RegisteredBranch {
    /// Use the delta and groups from this branch together.
    pub fn batch(&self) -> LookupBatch<'_> {
        LookupBatch {
            groups: &self.groups,
            delta: self.delta,
        }
    }
}

/// Registered group order and the challenge for one short column.
#[derive(Clone, Copy)]
pub struct LookupBatch<'a> {
    /// Each group advances the power, including an empty group.
    pub groups: &'a [fold::LookupGroup],
    /// Challenge used to scale successive groups.
    pub delta: Cell,
}

/// Short columns built together from the two registered batches.
#[derive(Clone, Copy)]
pub struct LookupColumns<'a> {
    br: &'a [Cell; 1534],
    ks: &'a [Cell; 255],
}

impl<'a> LookupColumns<'a> {
    /// Return neither column on failure. Scratch can be reused after the last opening.
    pub fn build(
        rotation: LookupBatch<'_>,
        switching: LookupBatch<'_>,
        br: &'a mut [Cell; 1534],
        ks: &'a mut [Cell; 255],
    ) -> Option<Self> {
        if !fold::lookup_weights(&fold::lookup_terms(rotation.groups, rotation.delta), br)
            || !fold::lookup_weights(&fold::lookup_terms(switching.groups, switching.delta), ks)
        {
            return None;
        }
        Some(Self { br, ks })
    }
}

/// Arguments fixed before the gate claim is absorbed.
pub struct Circuit<'a> {
    /// Completed auxiliary bank.
    pub aux: &'a Auxiliary,
    /// Ordered multiplication gates.
    pub gates: &'a [Gate],
    /// Gate terms of the ledger equations.
    pub equations: &'a [GateExpr],
    /// Auxiliary terms in the same equation order, before weighting.
    pub auxiliary: &'a [fold::SparseColumn],
    /// First word of the 34 quartic sumcheck masks.
    pub gm: usize,
    /// Completed rotation multiplicity row.
    pub rotation: &'a Auxiliary,
    /// Completed switching multiplicity row.
    pub switching: &'a Auxiliary,
    /// Verified batch computations for the two lookup columns.
    pub columns: LookupColumns<'a>,
}

/// Prove the gate segment under the online registration domain. Fuel is
/// per scalar. Retain the balanced row for the later opening on success.
/// Discard scratch contents on failure.
pub fn prove<'a>(
    slot: u64,
    salt: super::Salt,
    mut prior: Vec<u8>,
    finish: &ForkFinish,
    fuel: usize,
    circuit: Circuit<'a>,
    row: &'a mut Auxiliary,
    table: &mut GateTable,
) -> Option<Segment<'a>> {
    if fuel < 4 || fuel > (usize::MAX - 34) / 8 {
        return None;
    }
    prior.try_reserve_exact(578).ok()?;
    let domain = Domain::Online(slot, salt).shake();
    let mut pre = kernel::fork_child(&domain, prior, finish, &FORK);
    pre.try_reserve_exact(SEGMENT_BYTES + 1783).ok()?;
    let Circuit {
        aux,
        gates,
        equations,
        auxiliary,
        gm,
        rotation,
        switching,
        columns: LookupColumns { br, ks },
    } = circuit;
    let claims = fold::lookup_claims(rotation, switching, br, ks);
    let (pre, lin, first) = kernel::gate_linear(
        &domain,
        pre,
        include_bytes!("scalar.bin"),
        fuel,
        &claims[0],
        &claims[1],
    )?;
    let y = fold::gate_claim(aux, gates, equations, lin, row)?;
    let mut weights = [[0; 4]; 2048];
    let registered::Completed {
        proof,
        root,
        post,
        challenges,
        trials,
    } = registered::Rounds {
        aux,
        gates,
        row,
        gm,
        fuel,
        pre,
        y,
        first,
    }
    .run(&domain, table, &mut weights)?;
    let factors = fold::factor_columns(gates, &weights)?;
    let product = fold::product_column(&weights);
    let masks = fold::sumcheck_columns(gm, &challenges.2)?;
    let ledgers = fold::ledger_columns(gates, equations, auxiliary, lin)?;
    Some(Segment {
        rows: [aux, rotation, switching, row],
        br,
        ks,
        claims,
        ledgers,
        masks,
        factors,
        product,
        domain,
        fuel,
        root,
        lin,
        proof,
        post,
        challenges,
        trials,
    })
}

/// Reusable scratch for the folded columns. The segment holds all four rows.
pub struct Matrix<'a> {
    /// Folded auxiliary weights on success.
    pub aux_out: &'a mut [Cell; 32768],
    /// Folded gate weights on success.
    pub gate_out: &'a mut [Cell; 32768],
}

/// Completed cross openings and their batching challenge.
pub struct Stage {
    /// Canonical rotation and switching claims absorbed before linear batching.
    pub claims: [Cell; 2],
    /// Gate wire fields.
    pub proof: body::Gate,
    /// Off-diagonal openings in row-major order.
    pub cross: [Cell; 12],
    /// Linear, root and stage batching challenges, in order.
    pub batching: [Cell; 3],
    /// Equality point, masking scalar and gate challenges.
    pub challenges: ([Cell; 11], Cell, [Cell; 11]),
    /// Child transcript through the latest receipt, starting with beta.
    pub post: Vec<u8>,
    /// Cumulative eight-byte trials including rejections.
    pub trials: usize,
}

impl Segment<'_> {
    /// Compute the twelve openings and bind them before sampling beta.
    pub fn open(self, m: Matrix<'_>) -> Option<Stage> {
        let [a, b, d, g] = self.rows;
        let (eval, sum) = self.masks;
        let (left, right, mask) = self.factors;
        let (ledger, gate_ledger) = self.ledgers;
        let aux = [ledger, left, right, mask, eval, sum];
        let gate = [gate_ledger, self.product];
        if !fold::fold_columns(&aux, self.root, false, m.aux_out)
            || !fold::fold_columns(&gate, self.root, true, m.gate_out)
        {
            return None;
        }
        let cross = fold::matrix_cross(a, b, d, g, m.aux_out, self.br, self.ks, m.gate_out);
        let (post, beta, used) = kernel::gate_beta(
            &self.domain,
            self.post,
            include_bytes!("scalar.bin"),
            self.fuel,
            &cross.to_vec(),
        )?;
        if post.len() != 39406 {
            return None;
        }
        Some(Stage {
            claims: self.claims,
            proof: self.proof,
            cross,
            batching: [self.lin, self.root, beta],
            challenges: self.challenges,
            post,
            trials: self.trials.checked_add(used)?,
        })
    }
}

mod registered;
pub use registered::{
    Batched, Committed, FinalRound, FirstEvaluation, FirstFold, FirstNonce, FirstReply, FirstRoot,
    FirstShift, GateProof, GateStart, MiddleRound, Mixed, Opened, RegisteredVerifier, Shared,
    ShiftedRounds,
};

mod writer;
pub use writer::{
    ComparisonRecord, ComparisonRoots, Comparisons, LayerProof, NativeBranch, StageSamples,
};

#[cfg(test)]
mod tests {
    use super::super::{
        kernel::{Collector, PhaseMachine, PhaseQuery, ReplayStep},
        replay,
    };
    use super::*;

    fn frame(input: &mut Vec<u8>, tag: &[u8], i: Option<u8>, cells: &[Cell]) {
        input.push(1);
        input.extend((tag.len() as u64).to_le_bytes());
        input.extend(tag);
        input.extend(((cells.len() * 33 + i.is_some() as usize) as u64).to_le_bytes());
        input.extend(i);
        for cell in cells {
            input.push(4);
            for w in cell {
                input.extend(w.to_le_bytes());
            }
        }
    }

    fn check(input: Vec<u8>, label: &[u8], expected: Cell, trials: &mut usize) -> Vec<u8> {
        let mut requests = replay::scalar_request(input.clone(), label, 16).unwrap();
        let mut reader = replay::scalar_replay(input, label.to_vec(), 16).unwrap();
        while let Some((pending, q)) = requests.next() {
            let bytes = match q {
                PhaseQuery::Start(_) => Vec::new(),
                PhaseQuery::Read(msg, offset, n) => {
                    if n == 8 {
                        *trials += 1;
                    }
                    let mut hash = Domain::Online(7, [3; 32]).shake();
                    hash.update(&msg);
                    let mut bytes = vec![0; offset + n];
                    hash.finalize_xof().read(&mut bytes);
                    bytes.split_off(offset)
                }
                PhaseQuery::Hash(_) => panic!("unexpected hash"),
            };
            let ReplayStep::Need(next, n) = reader.step() else {
                panic!("early end")
            };
            assert_eq!(n, bytes.len());
            requests = pending.resume(&bytes);
            reader = next.resume(bytes);
        }
        let ReplayStep::Done(Some(value)) = reader.step() else {
            panic!("missing scalar")
        };
        assert_eq!(value.words, expected);
        value.input
    }

    struct ReplayLayers {
        expected: Vec<u8>,
        trials: usize,
        offset: usize,
        slots: usize,
        depth: usize,
        claim: Option<Cell>,
        poly: [Cell; 4],
        mu: Cell,
        rhos: Vec<Cell>,
        bad_sum: bool,
        sources: usize,
    }

    impl ReplayLayers {
        fn new(expected: Vec<u8>, trials: usize, slots: usize) -> Self {
            Self {
                expected,
                trials,
                slots,
                offset: 251,
                depth: 0,
                claim: None,
                poly: [[0; 4]; 4],
                mu: [0; 4],
                rhos: vec![],
                bad_sum: false,
                sources: 1,
            }
        }
        fn draw(&mut self, label: &[u8], value: Cell) {
            self.expected = check(
                std::mem::take(&mut self.expected),
                label,
                value,
                &mut self.trials,
            );
        }
        fn emit(&mut self, label: &[u8], indices: &[usize], cells: &[[Cell; 4]]) {
            let mut payload = Vec::new();
            for &i in indices {
                if i < 251 {
                    payload.push(i as u8);
                } else {
                    payload.push(251);
                    payload.extend((i as u16).to_le_bytes());
                }
            }
            for row in cells {
                for cell in row {
                    payload.push(4);
                    for word in cell {
                        payload.extend(word.to_le_bytes());
                    }
                }
            }
            self.expected.push(1);
            self.expected.extend((label.len() as u64).to_le_bytes());
            self.expected.extend(label);
            self.expected.extend((payload.len() as u64).to_le_bytes());
            self.expected.extend(payload);
        }
    }

    impl GkrWriter for ReplayLayers {
        fn start(&mut self, first: Cell, zk: Cell) -> Option<()> {
            self.draw(b"LogUp-GKR layer fold mu", first);
            self.emit(b"LogUp-GKR hvzk layer masks offset v1", &[self.offset], &[]);
            self.draw(b"LogUp-GKR HyperPlonk ZK mask rho", zk);
            Some(())
        }
        fn begin(&mut self, depth: usize, alpha: Cell) -> Option<()> {
            self.rhos.clear();
            self.depth += 1;
            assert_eq!(self.depth, depth);
            self.claim = None;
            self.draw(b"LogUp-GKR layer batch alpha", alpha);
            Some(())
        }
        fn polynomial(&mut self, round: usize, claim: Option<Cell>) -> Option<[Cell; 4]> {
            assert_eq!(claim, self.claim);
            self.poly = match claim {
                None => [[1; 4], [2; 4], [3; 4], [4; 4]],
                Some(c) => [[0; 4], c, [0; 4], [self.bad_sum as u64; 4]],
            };
            self.emit(
                b"LogUp-GKR sumcheck poly v1",
                &[self.depth, round],
                &[self.poly],
            );
            Some(self.poly)
        }
        fn bind(&mut self, rho: Cell) -> Option<()> {
            self.rhos.push(rho);
            self.draw(b"LogUp-GKR sumcheck rho", rho);
            self.claim = Some(fold::gate_next(&self.poly, rho));
            Some(())
        }
        fn children(&mut self) -> Option<Vec<[Cell; 4]>> {
            let rows = vec![self.poly; self.slots];
            self.emit(
                b"LogUp-GKR hvzk child evals v1",
                &[self.depth, self.slots],
                &rows,
            );
            Some(rows)
        }
        fn fold(&mut self, mu: Cell) -> Option<()> {
            self.mu = mu;
            self.draw(b"LogUp-GKR layer fold mu", mu);
            Some(())
        }
    }
    impl BranchLayers {
        fn finish_fixture(
            self,
            layout: GkrLayout,
            aux: &Auxiliary,
            writer: &mut ReplayLayers,
        ) -> Option<RegisteredBranch> {
            self.run_layers(layout, aux, writer, |w, _, _| Some((w.terminal()?, ())))
                .map(|r| r.0)
        }
    }
    impl ReplayLayers {
        fn terminal(&mut self) -> Option<Vec<Cell>> {
            let rows = (0..self.sources)
                .map(|i| [i as u64, u64::MAX, 9, 18446744069414584320])
                .collect::<Vec<_>>();
            self.expected_terminal(&rows);
            Some(rows)
        }
        fn expected_terminal(&mut self, rows: &[Cell]) {
            // Derive the mask address by walking the allocation, independently of regions.
            let mut pos = self.offset + self.slots * 48;
            for depth in 1..=self.depth {
                pos += 4 + 12 * depth + 28 * self.slots;
            }
            let mut payload = Vec::new();
            if rows.len() < 251 {
                payload.push(rows.len() as u8);
            } else {
                payload.push(251);
                payload.extend((rows.len() as u16).to_le_bytes());
            }
            for row in rows {
                payload.push(4);
                for word in row {
                    let value = (*word as u128 + pad(pos) as u128) % 18446744069414584321;
                    payload.extend((value as u64).to_le_bytes());
                    pos += 1;
                }
            }
            let label = b"LogUp-GKR hvzk terminal sources v1";
            self.expected.push(1);
            self.expected.extend((label.len() as u64).to_le_bytes());
            self.expected.extend(label);
            self.expected.extend((payload.len() as u64).to_le_bytes());
            self.expected.extend(payload);
        }
    }

    fn pad(pos: usize) -> u64 {
        if pos % 4 == 0 {
            u64::MAX - pos as u64
        } else {
            pos as u64 + 1
        }
    }

    #[test]
    fn gkr_cursor_charges_rejections_and_checks_overflow() {
        use std::cell::Cell as Counter;
        #[derive(Default)]
        struct Tape {
            reads: Counter<usize>,
            absorbed: Counter<usize>,
            digests: Counter<usize>,
        }
        impl kernel::LiveXof<()> for Tape {
            fn open(&self, _: &[u8], _: &[u8; 34]) {}
            fn trial(&self, _: &mut ()) -> [u8; 8] {
                let i = self.reads.get();
                self.reads.set(i + 1);
                if i == 0 {
                    [255; 8]
                } else {
                    (i as u64).to_le_bytes()
                }
            }
            fn absorb(&self, _: &mut (), _: &[u8; 8]) {
                self.absorbed.set(self.absorbed.get() + 1);
            }
            fn digest(&self, _: ()) -> [u8; 64] {
                self.digests.set(self.digests.get() + 1);
                [0; 64]
            }
        }
        let draw = |fuel, trials| {
            let tape = Tape::default();
            let result = kernel::gkr_draw(
                &tape,
                vec![1, 2],
                include_bytes!("scalar.bin"),
                kernel::GkrRequest::Rho(2, 1, [[0; 4]; 4]),
                fuel,
                trials,
            );
            assert_eq!(tape.reads.get(), fuel.min(5));
            assert_eq!(tape.absorbed.get(), tape.reads.get());
            assert_eq!(tape.digests.get(), usize::from(fuel >= 5));
            result
        };
        for fuel in 0..5 {
            assert!(draw(fuel, 7).is_none());
        }
        let (_, x, total) = draw(8, usize::MAX - 5).unwrap();
        assert_eq!(x, [1, 2, 3, 4]);
        assert_eq!(total, usize::MAX);
        assert!(draw(8, usize::MAX - 4).is_none());
    }

    #[test]
    fn online_layer_failures_preserve_callback_order() {
        use std::cell::RefCell;
        struct Tape<'a> {
            calls: &'a RefCell<Vec<&'static str>>,
            fail: &'static str,
        }
        impl Tape<'_> {
            fn visit(&self, name: &'static str) -> Option<()> {
                self.calls.borrow_mut().push(name);
                (self.fail != name).then_some(())
            }
        }
        impl fold::LayerDraw for Tape<'_> {
            fn alpha(&mut self) -> Option<Cell> {
                self.visit("alpha")?;
                Some([1; 4])
            }
            fn rho(&mut self, d: usize, r: usize, p: [Cell; 4]) -> Option<Cell> {
                assert_eq!((d, r, p), (1, 0, [[0; 4]; 4]));
                self.visit("rho")?;
                Some([2; 4])
            }
            fn mu(&mut self, d: usize, children: Vec<[Cell; 4]>) -> Option<Cell> {
                assert_eq!((d, children), (1, vec![[[3; 4]; 4]]));
                self.visit("mu")?;
                Some([4; 4])
            }
        }
        impl GkrWriter for Tape<'_> {
            fn start(&mut self, _: Cell, _: Cell) -> Option<()> {
                unreachable!()
            }
            fn begin(&mut self, d: usize, x: Cell) -> Option<()> {
                assert_eq!((d, x), (1, [1; 4]));
                self.visit("begin")
            }
            fn polynomial(&mut self, r: usize, c: Option<Cell>) -> Option<[Cell; 4]> {
                self.visit("poly")?;
                if r == 1 {
                    assert_eq!(c, Some([0; 4]));
                    return Some([[1; 4]; 4]);
                }
                assert_eq!((r, c), (0, None));
                Some([[0; 4]; 4])
            }
            fn bind(&mut self, x: Cell) -> Option<()> {
                assert_eq!(x, [2; 4]);
                self.visit("bind")
            }
            fn children(&mut self) -> Option<Vec<[Cell; 4]>> {
                self.visit("children")?;
                Some(vec![[[3; 4]; 4]])
            }
            fn fold(&mut self, x: Cell) -> Option<()> {
                assert_eq!(x, [4; 4]);
                self.visit("fold")
            }
        }
        let calls = RefCell::new(vec![]);
        let setup = |fail| fold::OnlineLayers {
            cursor: Tape {
                calls: &calls,
                fail,
            },
            writer: Tape {
                calls: &calls,
                fail,
            },
            slots: 1,
            claim: Some([5; 4]),
        };
        let order = [
            "alpha", "begin", "poly", "rho", "bind", "children", "mu", "fold",
        ];
        for (i, &name) in order.iter().enumerate() {
            assert!(fold::collect_layers(&mut setup(name), 1, [0; 4]).is_none());
            assert_eq!(calls.take(), order[..=i]);
        }
        let mut ok = setup("");
        assert_eq!(
            fold::collect_layers(&mut ok, 1, [0; 4]),
            Some(([4; 4], vec![[2; 4]]))
        );
        assert_eq!(calls.take(), order);
        assert!(fold::LayerSource::rho(&mut ok, 2, 1).is_none());
        assert_eq!(calls.take(), ["poly"]);
        ok.slots = 2;
        assert!(fold::LayerSource::mu(&mut ok, 1).is_none());
        assert_eq!(calls.take(), ["children"]);
    }

    #[test]
    fn layer_collection_stops_at_each_failed_draw() {
        struct Draws {
            calls: Vec<Cell>,
            fail: usize,
        }
        impl Draws {
            fn read(&mut self, kind: u64, depth: usize, round: usize) -> Option<Cell> {
                let index = self.calls.len();
                let x = [kind, depth as u64, round as u64, index as u64];
                self.calls.push(x);
                (index != self.fail).then_some(x)
            }
        }
        impl fold::LayerSource for Draws {
            fn alpha(&mut self, depth: usize) -> Option<Cell> {
                self.read(1, depth, 0)
            }
            fn rho(&mut self, depth: usize, round: usize) -> Option<Cell> {
                self.read(2, depth, round)
            }
            fn mu(&mut self, depth: usize) -> Option<Cell> {
                self.read(3, depth, 0)
            }
        }
        for n in [0usize, 1, 10, 20] {
            let mut expected = Vec::new();
            for d in 1..=n as u64 {
                expected.push([1, d, 0, expected.len() as u64]);
                for r in 0..d {
                    expected.push([2, d, r, expected.len() as u64]);
                }
                expected.push([3, d, 0, expected.len() as u64]);
            }
            for fail in 0..=expected.len() {
                let mut source = Draws {
                    calls: Vec::new(),
                    fail,
                };
                let first = [7; 4];
                let result = fold::collect_layers(&mut source, n, first);
                if fail < expected.len() {
                    assert_eq!(result, None);
                    assert_eq!(source.calls, expected[..=fail]);
                } else {
                    let (mu, rho) = result.unwrap();
                    assert_eq!(source.calls, expected);
                    assert_eq!(mu, expected.last().copied().unwrap_or(first));
                    let end = expected.len().saturating_sub(1);
                    assert_eq!(rho, expected[end - n..end]);
                }
            }
        }
    }

    #[test]
    fn terminal_mask_regions() {
        assert_eq!(
            GkrLayout::rotation().regions(18),
            Some((1538, 210, 15082..15154))
        );
        assert_eq!(
            GkrLayout::switching().regions(13),
            Some((21763, 55, 26727..26827))
        );
        assert!(GkrLayout::rotation().regions(13).is_none());
        assert!(GkrLayout::switching().regions(25).is_none());
        let exact = GkrLayout {
            slots: 0,
            offset: 32256,
            width: 0,
            layers: 0,
            sources: 1,
        };
        assert_eq!(exact.regions(0), Some((32260, 0, 32260..32264)));
        assert!(GkrLayout { slots: 1, ..exact }.regions(1).is_none());
        for sources in [0, 2, usize::MAX] {
            assert!(GkrLayout { sources, ..exact }.regions(0).is_none());
        }
    }

    // One nonzero base word per physical row. Its position varies in every bit.
    struct SparseTrace;
    fn sparse_index(row: usize, depth: usize) -> usize {
        (row * 17029 + 1231) % (4 << depth)
    }
    impl fold::StageRead for SparseTrace {
        fn witness(&self, row: usize, col: usize) -> u64 {
            if col == sparse_index(row, 16) {
                row as u64 + 7
            } else {
                0
            }
        }
        fn blind(&self, row: usize, col: usize) -> u64 {
            self.witness(row + 84, col)
        }
        fn coefficient(&self, row: usize, col: usize) -> u64 {
            if col == sparse_index(row, 9) {
                row as u64 + 7
            } else {
                0
            }
        }
        fn borrow(&self, row: usize, col: usize) -> u64 {
            self.coefficient(row + 13, col)
        }
    }

    fn check_sparse(writer: &mut ReplayLayers, plan: kernel::StagePlan) {
        use super::super::veil::gate_product;
        let rot = writer.depth == 20;
        let depth = if rot { 16 } else { 9 };
        let point: Vec<_> = std::iter::once(writer.mu)
            .chain(writer.rhos.iter().copied())
            .collect();
        let weighted = |mut value: Cell, index: usize, coords: &[Cell]| {
            for (bit, &z) in coords.iter().enumerate() {
                let factor = if (index >> bit) & 1 == 1 {
                    z
                } else {
                    gate_product([18446744069414584320, 0, 0, 0], z, [1, 0, 0, 0])
                };
                value = gate_product(value, factor, [0; 4]);
            }
            value
        };
        let physical: Vec<_> = (0..if rot { 186 } else { 25 })
            .map(|row| {
                weighted(
                    [row as u64 + 7, 0, 0, 0],
                    sparse_index(row, depth),
                    &point[..depth + 2],
                )
            })
            .collect();
        let kernel::StagePlan::Gamma(row, _, _, _, count) = plan else {
            panic!("missing stage")
        };
        assert_eq!(count, physical.len());
        let offset = if rot { 29000 } else { 30000 };
        let expected: Vec<_> = physical
            .iter()
            .flatten()
            .enumerate()
            .flat_map(|(i, &v)| {
                let masked = (v as u128 + pad(offset + i) as u128) % 18446744069414584321;
                (masked as u64).to_le_bytes()
            })
            .collect();
        assert_eq!(row.len(), expected.len() + if rot { 53 } else { 51 });
        assert!(row.ends_with(&expected));
        if rot {
            let mut values = Vec::new();
            for i in 0..18 {
                let base = if i < 16 { 3 * i } else { 180 + 3 * (i - 16) };
                let mut sum = [0; 4];
                for block in [0, 1, 2, 4, 5, 6] {
                    let word = weighted(physical[base + block % 4], block, &point[18..]);
                    sum = gate_product([1, 0, 0, 0], word, sum);
                }
                values.push(sum);
            }
            writer.expected_terminal(&values);
        } else {
            writer.expected_terminal(&physical);
        }
    }

    #[test]
    #[ignore = "replays each full native GKR transcript, run in release mode"]
    fn native_terminal_replay() {
        let aux: Box<Auxiliary> = (0..32768)
            .map(pad)
            .collect::<Vec<_>>()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        for (layout, offset, slots, count, size) in [
            (GkrLayout::rotation(), 1538, 18, 18, 646),
            (GkrLayout::switching(), 21763, 13, 25, 877),
        ] {
            let top = LookupTop {
                evals: vec![[[0; 4]; 4]; slots],
                sums: vec![[0; 4]; slots],
                dens: vec![[0; 4]; slots],
                invs: vec![[0; 4]; slots],
            };
            let layers = draw_tables(7, [3; 32], vec![7, 9], &[], 16, 4)
                .unwrap()
                .begin_layers(slots, top)
                .unwrap();
            let mut writer = ReplayLayers::new(layers.inputs().0.to_vec(), 0, slots);
            writer.sources = count;
            writer.offset = offset;
            let (branch, stage) = layers
                .run_layers(layout, &aux, &mut writer, |_, mu, rho| {
                    terminal_bank(&SparseTrace, &aux, mu, rho)
                })
                .unwrap();
            check_sparse(&mut writer, stage);
            assert_eq!(writer.depth, layout.layers);
            let at = writer.expected.len() - size;
            assert_eq!(
                &writer.expected[at + 9..at + 43],
                b"LogUp-GKR hvzk terminal sources v1"
            );
            let post = check(
                writer.expected,
                b"LogUp-GKR hvzk committed mult batch delta",
                branch.batch().delta,
                &mut writer.trials,
            );
            assert_eq!(branch.trials, writer.trials);
            assert_eq!(branch.post, post);
        }
    }

    #[test]
    fn branch_top_and_delta_match_registered_bytes() {
        fn write_cell(out: &mut Vec<u8>, cell: &Cell) {
            out.push(4);
            for word in cell {
                out.extend(word.to_le_bytes());
            }
        }
        let tables = [LiveTable {
            start: 0,
            rows: &[vec![1]],
        }];
        let draw = || draw_tables(7, [3; 32], vec![9, 8], &tables, 16, 4).unwrap();
        let top = |n: usize| LookupTop {
            evals: (0..n)
                .map(|i| std::array::from_fn(|j| [i as u64, j as u64, 2, 3]))
                .collect(),
            sums: (0..n).map(|i| [i as u64, u64::MAX, 7, 8]).collect(),
            dens: vec![[9; 4]; n],
            invs: vec![[11; 4]; n],
        };
        let aux: Box<Auxiliary> = (0..32768)
            .map(pad)
            .collect::<Vec<_>>()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        for slots in [0, 1, 2, 250, 251, 256] {
            let first = draw();
            let mut expected = first.post.clone();
            let mut trials = first.trials;
            let data = top(slots);
            let mut len = vec![];
            if slots < 251 {
                len.push(slots as u8);
            } else {
                len.push(251);
                len.extend((slots as u16).to_le_bytes());
            }
            let mut payload = len.clone();
            for cells in &data.evals {
                for c in cells {
                    write_cell(&mut payload, c);
                }
            }
            for v in [&data.sums, &data.dens, &data.invs] {
                payload.extend(&len);
                for c in v {
                    write_cell(&mut payload, c);
                }
            }
            let label = b"LogUp-GKR hvzk top evals v1";
            expected.push(1);
            expected.extend((label.len() as u64).to_le_bytes());
            expected.extend(label);
            expected.extend((payload.len() as u64).to_le_bytes());
            expected.extend(payload);
            let layers = first.begin_layers(slots, data).unwrap();
            assert_eq!(layers.inputs().0, expected);
            let mut writer = ReplayLayers::new(expected, trials, slots);
            writer.sources = slots.max(1);
            let layout = GkrLayout {
                slots,
                sources: writer.sources,
                offset: 12,
                width: 235,
                layers: if slots == 0 {
                    0
                } else if slots == 2 {
                    3
                } else {
                    1
                },
            };
            let branch = layers.finish_fixture(layout, &aux, &mut writer).unwrap();
            assert_eq!(writer.depth, layout.layers);
            let expected = writer.expected;
            trials = writer.trials;
            let post = check(
                expected,
                b"LogUp-GKR hvzk committed mult batch delta",
                branch.batch().delta,
                &mut trials,
            );
            assert_eq!(branch.post, post);
            assert_eq!(branch.trials, trials);
            assert_eq!(branch.sums, top(slots).sums);
            assert_eq!(branch.batch().groups.len(), 1);
        }
        for field in 0..4 {
            let mut data = top(2);
            match field {
                0 => {
                    data.evals.pop();
                }
                1 => {
                    data.sums.pop();
                }
                2 => {
                    data.dens.pop();
                }
                _ => {
                    data.invs.pop();
                }
            }
            assert!(draw().begin_layers(2, data).is_none());
        }
        let layout = GkrLayout {
            slots: 1,
            sources: 1,
            offset: 12,
            width: 235,
            layers: 2,
        };
        let layers = draw().begin_layers(1, top(1)).unwrap();
        let mut missing = ReplayLayers::new(layers.inputs().0.to_vec(), 0, 1);
        missing.sources = 0;
        assert!(layers.finish_fixture(layout, &aux, &mut missing).is_none());
        assert_eq!(missing.depth, 2);
        for bad_sum in [false, true] {
            let layers = draw().begin_layers(1, top(1)).unwrap();
            let mut writer = ReplayLayers::new(layers.inputs().0.to_vec(), 0, bad_sum as usize);
            writer.bad_sum = bad_sum;
            assert!(layers.finish_fixture(layout, &aux, &mut writer).is_none());
            assert_eq!(writer.depth, if bad_sum { 2 } else { 1 });
        }
        for bad in [
            GkrLayout {
                layers: usize::MAX,
                ..layout
            },
            GkrLayout {
                offset: usize::MAX,
                ..layout
            },
            GkrLayout {
                width: 32264,
                ..layout
            },
        ] {
            assert!(
                draw()
                    .begin_layers(1, top(1))
                    .unwrap()
                    .finish_fixture(bad, &aux, &mut ReplayLayers::new(vec![], 0, 1))
                    .is_none()
            );
        }
        let short = draw_tables(7, [3; 32], vec![], &[], 3, 4)
            .unwrap()
            .begin_layers(0, top(0))
            .unwrap();
        assert!(
            short
                .finish_fixture(
                    GkrLayout { slots: 0, ..layout },
                    &aux,
                    &mut ReplayLayers::new(vec![], 0, 0)
                )
                .is_none()
        );
    }

    #[test]
    fn ordered_tables_match_individual_draws_and_columns() {
        let tables = [
            LiveTable {
                start: 0,
                rows: &[vec![1, 2], vec![]],
            },
            LiveTable {
                start: 1,
                rows: &[],
            },
            LiveTable {
                start: 1,
                rows: &[vec![3], vec![4, 5, 6]],
            },
        ];
        let pre = vec![3, 7, 11];
        for len in 0..=tables.len() {
            let branch = draw_tables(7, [3; 32], pre.clone(), &tables[..len], 16, 4).unwrap();
            let mut post = pre.clone();
            let mut groups = vec![];
            let mut trials = 0;
            for (i, table) in tables[..len].iter().enumerate() {
                let (next, y, z, group, used) = draw_table(
                    7,
                    [3; 32],
                    post,
                    LiveTable {
                        start: table.start,
                        rows: table.rows,
                    },
                    16,
                    4,
                )
                .unwrap();
                assert_eq!(branch.pairs[i], (y, z));
                post = next;
                groups.push(group);
                trials += used;
            }
            assert_eq!((branch.post, branch.trials), (post, trials));
            assert_eq!(branch.groups.len(), len);
            assert_eq!(branch.pairs.len(), len);
            let delta = [17, 5, 4, 2];
            let mut br = [[0; 4]; 1534];
            let mut ks = [[0; 4]; 255];
            let columns = LookupColumns::build(
                LookupBatch {
                    groups: &branch.groups,
                    delta,
                },
                LookupBatch {
                    groups: &groups,
                    delta,
                },
                &mut br,
                &mut ks,
            )
            .unwrap();
            assert_eq!(&columns.br[..255], columns.ks);
        }
        assert!(draw_tables(7, [3; 32], pre.clone(), &tables, 16, 0).is_none());
        assert!(draw_tables(7, [3; 32], pre.clone(), &tables, 3, 4).is_none());
        assert!(draw_tables(7, [3; 32], pre, &tables, 16, usize::MAX).is_none());
    }

    #[test]
    fn live_lookup_matches_registered_scalar_replay() {
        let pre = vec![3, 4, 5];
        let table = LiveTable {
            start: 7,
            rows: &[vec![1, 2], vec![]],
        };
        let (post, y, z, group, spent) = draw_table(7, [3; 32], pre.clone(), table, 16, 4).unwrap();
        let mut words = 0;
        let mid = check(pre, b"extension tuple hash challenge", y, &mut words);
        assert_eq!(
            post,
            check(mid, b"extension tuple reciprocal challenge", z, &mut words)
        );
        assert_eq!(post.len(), 3 + 1356 + 1368);
        assert_eq!(spent, words);
        let terms = fold::lookup_terms(&[group], y);
        assert_eq!(terms[1].position, 8);
        assert_eq!(terms[1].denominator, z);
    }

    #[test]
    fn live_lookup_preserves_rejected_receipts_and_stops_on_scalar_failure() {
        use std::cell::Cell as Counter;
        #[derive(Default)]
        struct Tape {
            opens: Counter<usize>,
            digests: Counter<usize>,
            words: Counter<usize>,
            fail: usize,
        }
        impl kernel::LiveXof<usize> for Tape {
            fn open(&self, pre: &[u8], _: &[u8; 34]) -> usize {
                let i = self.opens.get();
                if i > 0 {
                    let end = 1356 + (i - 1) * 1368;
                    assert_eq!(&pre[end - 64..end], &[i as u8; 64]);
                }
                self.opens.set(i + 1);
                0
            }
            fn trial(&self, state: &mut usize) -> [u8; 8] {
                let i = self.opens.get();
                *state += 1;
                self.words.set(self.words.get() + 1);
                if i == self.fail {
                    return u64::MAX.to_le_bytes();
                }
                let x: u64 = if *state == 1 { [2, 0, 1, 3][i - 1] } else { 0 };
                x.to_le_bytes()
            }
            fn absorb(&self, _: &mut usize, _: &[u8; 8]) {}
            fn digest(&self, state: usize) -> [u8; 64] {
                assert_eq!(state, 4);
                self.digests.set(self.digests.get() + 1);
                [self.opens.get() as u8; 64]
            }
        }
        let table = LiveTable {
            start: 0,
            rows: &[vec![0xffff_ffff_0000_0000]],
        };
        for attempts in 0..=4 {
            for fail in 0..=4 {
                let tape = Tape {
                    fail,
                    ..Tape::default()
                };
                let result = kernel::live_table(
                    &tape,
                    vec![],
                    include_bytes!("scalar.bin"),
                    5,
                    attempts,
                    &table,
                );
                let calls = (attempts + 1).min(4);
                let stopped = fail != 0 && fail <= calls;
                let completed = if stopped { fail - 1 } else { calls };
                assert_eq!(tape.digests.get(), completed);
                assert_eq!(tape.opens.get(), completed + usize::from(stopped));
                assert_eq!(tape.words.get(), 4 * completed + 5 * usize::from(stopped));
                if completed == 4 {
                    let (post, y, z, _, spent) = result.unwrap();
                    assert_eq!((y, z, spent), ([2, 0, 0, 0], [3, 0, 0, 0], 16));
                    assert_eq!(post.len(), 1356 + 3 * 1368);
                } else {
                    assert!(result.is_none());
                }
            }
        }
    }

    #[test]
    fn live_gate_matches_registered_requests_and_replay() {
        let aux: Box<Auxiliary> = (0..32768u64)
            .collect::<Vec<_>>()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        let mut row = aux.clone();
        let mut table: Box<GateTable> = vec![[[0; 4]; 4]; 2048]
            .into_boxed_slice()
            .try_into()
            .unwrap();
        let literal = |v| GateExpr {
            constant: [v, 1, 2, 3],
            terms: vec![(10 + v as usize, [1, 0, 0, 0])],
        };
        let gates = [
            Gate {
                a: literal(2),
                b: literal(3),
                offset: 0,
            },
            Gate {
                a: literal(5),
                b: literal(7),
                offset: 4,
            },
        ];
        let unit = [1, 0, 0, 0];
        let equation = |terms| GateExpr {
            constant: [0; 4],
            terms,
        };
        let equations = [
            equation(vec![(0, unit)]),
            equation(vec![]),
            equation(vec![(1, unit), (1, unit)]),
        ];
        let auxiliary = [vec![(9000, unit)], vec![], vec![(32263, unit)]];
        let mut rotation = aux.clone();
        let mut switching = aux.clone();
        rotation[1533] = 17;
        switching[254] = 31;
        let mut br = [[0; 4]; 1534];
        let mut ks = [[0; 4]; 255];
        let draws = [[0; 4], unit, unit];
        let (used, shift, rotation_group) =
            fold::LookupGroup::select(1533, &[vec![0, 0]], unit, &draws).unwrap();
        assert_eq!((used, shift), (2, unit));
        let (more, shift, switching_group) =
            fold::LookupGroup::select(254, &[vec![]], unit, &draws[used..]).unwrap();
        assert_eq!((used + more, shift), (draws.len(), unit));
        let rotation_batch = LookupBatch {
            groups: &[rotation_group],
            delta: [1, 2, 3, 4],
        };
        let switching_batch = LookupBatch {
            groups: &[switching_group],
            delta: [7, 5, 6, 2],
        };
        assert!(LookupColumns::build(rotation_batch, rotation_batch, &mut br, &mut ks).is_none());
        let columns =
            LookupColumns::build(rotation_batch, switching_batch, &mut br, &mut ks).unwrap();
        let claims = [
            std::array::from_fn(|j| 1534 + 32268 + 2 * j as u64 + 17 * rotation_batch.delta[j]),
            std::array::from_fn(|j| 255 + 32272 + 2 * j as u64 + 31 * switching_batch.delta[j]),
        ];
        let circuit = || Circuit {
            aux: &aux,
            gates: &gates,
            equations: &equations,
            auxiliary: &auxiliary,
            gm: 256,
            rotation: &rotation,
            switching: &switching,
            columns,
        };
        let prior = vec![1, 2, 3];
        let finish = ForkFinish {
            padded: 2048,
            cursor: 251,
            gates: 7,
            aux: [11; 64],
            rotation: [12; 64],
            switching: [13; 64],
            gate_c: [14; 64],
        };
        let mut key = prior.clone();
        let label = b"HasteBoots AuxZkBatch finish v1";
        key.push(1);
        key.extend((label.len() as u64).to_le_bytes());
        key.extend(label);
        key.extend(263u64.to_le_bytes());
        key.extend([251, 0, 8, 251, 251, 0, 7]);
        for i in 11..15 {
            key.extend([i; 64]);
        }
        key.extend(FORK.ask);
        let read = |input: &[u8]| {
            let mut shake = Domain::Online(7, [3; 32]).shake();
            shake.update(input);
            let mut bytes = [0; 64];
            shake.finalize_xof().read(&mut bytes);
            bytes
        };
        struct Recorder(std::cell::RefCell<Vec<Vec<u8>>>);
        impl kernel::ForkOracle for Recorder {
            fn read64(&self, input: &[u8]) -> [u8; 64] {
                self.0.borrow_mut().push(input.to_vec());
                [self.0.borrow().len() as u8; 64]
            }
            fn start(&self, input: &[u8]) {
                self.0.borrow_mut().push(input.to_vec());
            }
        }
        let tape = Recorder(Default::default());
        let child = kernel::fork_child(&tape, prior.clone(), &finish, &FORK);
        let mut checkpoint = key.clone();
        checkpoint.extend(FORK.reply);
        checkpoint.extend([1; 64]);
        checkpoint.extend(FORK.checkpoint);
        let mut pending = FORK.child.to_vec();
        pending.extend([1; 64]);
        pending.extend(FORK.identity);
        assert_eq!(
            tape.0.into_inner(),
            [
                key.clone(),
                checkpoint,
                pending.clone(),
                b"HasteBoots consumed field bytes v1".to_vec()
            ]
        );
        pending.extend(FORK.receipt);
        pending.extend([4; 64]);
        assert_eq!(child, pending);
        let mut pre = FORK.child.to_vec();
        pre.extend(read(&key));
        pre.extend(FORK.identity);
        pre.extend(FORK.receipt);
        pre.extend(read(b"HasteBoots consumed field bytes v1"));
        assert_eq!(pre.len(), 1716);
        assert!(
            prove(
                7,
                [3; 32],
                prior.clone(),
                &finish,
                3,
                circuit(),
                &mut row,
                &mut table
            )
            .is_none()
        );
        let result = prove(
            7,
            [3; 32],
            prior,
            &finish,
            16,
            circuit(),
            &mut row,
            &mut table,
        )
        .unwrap();
        let (r, rho, z) = result.challenges;
        let mut trials = 0;
        frame(
            &mut pre,
            b"HasteBoots AuxZkBatch mult tilde claims v1",
            None,
            &claims,
        );
        pre = check(pre, b"AuxZkBatch gamma_lin v1", result.lin, &mut trials);
        frame(
            &mut pre,
            b"AuxZkBatch y_lin_gate v1",
            None,
            &[result.proof.y],
        );
        for x in r {
            pre = check(pre, b"AuxZkBatch gate zerocheck r", x, &mut trials);
        }
        pre = check(pre, b"AuxZkBatch gate zerocheck rho", rho, &mut trials);
        for (i, p) in result.proof.polys.iter().enumerate() {
            frame(&mut pre, b"AuxZkBatch gate sc poly v1", Some(i as u8), p);
            pre = check(pre, b"AuxZkBatch gate sc z", z[i], &mut trials);
        }
        frame(
            &mut pre,
            b"AuxZkBatch gate terminal v1",
            None,
            &result.proof.sent,
        );
        pre = check(
            pre,
            b"AuxZkBatch root fold gamma v1",
            result.root,
            &mut trials,
        );
        assert_eq!(pre.len(), 1716 + SEGMENT_BYTES);
        assert_eq!(pre, result.post);
        assert_eq!(trials, result.trials);
        assert!(kernel::gate_poly_frame(11, &result.proof.sent).is_none());
        let make_weights = |cell| -> Box<[Cell; 32768]> {
            vec![cell; 32768].into_boxed_slice().try_into().unwrap()
        };
        let mut u = make_weights(result.lin);
        let mut v = make_weights(result.root);
        let one = [1, 0, 0, 0];
        let root = result.root;
        let lin = result.lin;
        let mut weights = [[0; 4]; 2048];
        fold::gate_weights(&z, &mut weights);
        assert_eq!(result.factors.0, [(12, weights[0]), (15, weights[1])]);
        assert_eq!(result.factors.1, [(13, weights[0]), (17, weights[1])]);
        assert_eq!(result.factors.2.len(), 8);
        assert_eq!(result.product.len(), 8192);
        assert_eq!(&result.product[..8], result.factors.2);
        assert_eq!(result.product[8188], (8188, weights[2047]));
        let mul = |a, b| super::super::veil::gate_product(a, b, [0; 4]);
        let check_masks = |gm, eval: &fold::SparseColumn, sum: &fold::SparseColumn| {
            assert_eq!((eval.len(), sum.len()), (136, 136));
            for j in 0..34 {
                let mut power = one;
                if j > 0 {
                    for _ in 0..=(j - 1) % 3 {
                        power = mul(power, z[(j - 1) / 3]);
                    }
                }
                let scale = if j == 0 { 2048 } else { 1024 };
                for k in 0..4 {
                    let mut basis = [0; 4];
                    basis[k] = 1;
                    let i = 4 * j + k;
                    assert_eq!(eval[i], (gm + i, mul(power, basis)));
                    basis[k] = scale;
                    assert_eq!(sum[i], (gm + i, basis));
                }
            }
        };
        check_masks(256, &result.masks.0, &result.masks.1);
        let (eval, sum) = fold::sumcheck_columns(32128, &z).unwrap();
        check_masks(32128, &eval, &sum);
        assert!(fold::sumcheck_columns(32129, &z).is_none());
        let third = mul(mul(lin, lin), lin);
        let (a, g) = &result.ledgers;
        assert_eq!(&a[4..], [(9000, lin), (32263, third)]);
        assert_eq!(&g[4..], [(0, lin), (1, third), (1, third)]);
        for i in 0..4 {
            let mut basis = [0; 4];
            basis[i] = 1;
            assert_eq!(g[i], (4 + i, basis));
            basis[i] = 0xffff_ffff_0000_0000;
            assert_eq!(a[i], (4 + i, basis));
        }
        assert!(fold::ledger_columns(&gates, &equations, &auxiliary[..2], lin).is_none());
        assert!(fold::ledger_columns(&[], &[], &[], lin).is_none());
        let empty = fold::ledger_columns(&gates, &[], &[], lin).unwrap();
        assert_eq!(empty.0, a[..4]);
        assert_eq!(empty.1, g[..4]);
        let stage = result
            .open(Matrix {
                aux_out: &mut u,
                gate_out: &mut v,
            })
            .unwrap();
        assert_eq!(stage.claims, claims);
        assert_eq!(
            stage.cross,
            fold::matrix_cross(
                &aux, &rotation, &switching, &row, &u, columns.br, columns.ks, &v
            )
        );
        assert_eq!(u[9000], lin);
        let mut power = one;
        for _ in 0..4 {
            power = mul(power, root);
        }
        let fifth = mul(power, root);
        assert_eq!(
            u[256],
            super::super::veil::gate_product(fifth, [2048, 0, 0, 0], power)
        );
        assert_eq!(u[12], mul(root, weights[0]));
        assert_eq!(u[17], mul(mul(root, root), weights[1]));
        assert_eq!(v[8188], mul(root, weights[2047]));
        assert_eq!(u[32263], third);
        assert_eq!(
            v[0],
            super::super::veil::gate_product(root, weights[0], lin)
        );
        let mut second = [0; 4];
        second[1] = 1;
        let twice = super::super::veil::gate_product(third, one, third);
        assert_eq!(
            v[1],
            super::super::veil::gate_product(root, mul(weights[0], second), twice)
        );
        for (column, off) in [(&u, 32264), (&v, 32276)] {
            for j in 0..4 {
                let mut basis = [0; 4];
                basis[j] = 1;
                assert_eq!(column[off + j], basis);
            }
            assert_eq!(column[off + 4], [0; 4]);
            assert_eq!(column[32767], [0; 4]);
        }
        assert!(!fold::fold_columns(
            &[vec![(32264, one)]],
            root,
            false,
            &mut u
        ));
        frame(
            &mut pre,
            b"AuxZkBatch cross evals v1",
            Some(12),
            &stage.cross,
        );
        pre = check(
            pre,
            b"AuxZkBatch stage beta v1",
            stage.batching[2],
            &mut trials,
        );
        assert_eq!(pre, stage.post);
        assert_eq!(trials, stage.trials);
    }

    #[test]
    fn rejected_words_are_charged_and_absorbed_even_on_exhaustion() {
        use std::cell::RefCell;
        #[derive(Default)]
        struct Tape {
            absorbed: RefCell<Vec<u64>>,
            digests: std::cell::Cell<usize>,
        }
        const Q: u64 = 0xffff_ffff_0000_0001;
        const WORDS: [u64; 7] = [Q, 0, Q - 1, u64::MAX, 3, Q + 1, 4];
        impl kernel::LiveXof<usize> for Tape {
            fn open(&self, _: &[u8], tag: &[u8; 34]) -> usize {
                assert_eq!(tag, b"HasteBoots consumed field bytes v1");
                0
            }
            fn trial(&self, state: &mut usize) -> [u8; 8] {
                let word = WORDS[*state];
                *state += 1;
                word.to_le_bytes()
            }
            fn absorb(&self, _: &mut usize, bytes: &[u8; 8]) {
                self.absorbed.borrow_mut().push(u64::from_le_bytes(*bytes));
            }
            fn digest(&self, state: usize) -> [u8; 64] {
                assert_eq!(state, WORDS.len());
                self.digests.set(self.digests.get() + 1);
                [19; 64]
            }
        }
        for fuel in 0..=8 {
            let tape = Tape::default();
            let value = kernel::live_scalar(&tape, vec![], include_bytes!("scalar.bin"), Z, fuel);
            assert_eq!(*tape.absorbed.borrow(), WORDS[..fuel.min(7)]);
            assert_eq!(tape.digests.get(), usize::from(fuel >= 7));
            if fuel < 7 {
                assert!(value.is_none());
            } else {
                let (post, words, used) = value.unwrap();
                assert_eq!(words, [0, Q - 1, 3, 4]);
                assert_eq!(used, 7);
                assert_eq!(
                    &post[post.len() - 80..post.len() - 64],
                    &56u128.to_le_bytes()
                );
                assert!(post.ends_with(&[19; 64]));
            }
        }
    }

    #[test]
    fn gate_seeds_stop_at_the_first_failed_draw_or_zero_mask() {
        use std::cell::Cell as Counter;
        struct Tape {
            opened: Counter<usize>,
            finished: Counter<usize>,
            fail: usize,
            mask: Cell,
        }
        impl kernel::LiveXof<usize> for Tape {
            fn open(&self, _: &[u8], _: &[u8; 34]) -> usize {
                self.opened.set(self.opened.get() + 1);
                0
            }
            fn trial(&self, state: &mut usize) -> [u8; 8] {
                let draw = self.opened.get();
                let word = if draw == self.fail {
                    u64::MAX
                } else if draw == 12 {
                    self.mask[*state]
                } else {
                    draw as u64
                };
                *state += 1;
                word.to_le_bytes()
            }
            fn absorb(&self, _: &mut usize, _: &[u8; 8]) {}
            fn digest(&self, _: usize) -> [u8; 64] {
                self.finished.set(self.finished.get() + 1);
                [0; 64]
            }
        }
        let run = |fail, mask| {
            let tape = Tape {
                opened: Counter::new(0),
                finished: Counter::new(0),
                fail,
                mask,
            };
            let out = kernel::gate_seeds(&tape, vec![], include_bytes!("scalar.bin"), 4, &[9; 4]);
            assert_eq!(tape.opened.get(), fail.min(12));
            assert_eq!(tape.finished.get(), (fail - 1).min(12));
            out
        };
        for fail in 1..=12 {
            assert!(run(fail, [1; 4]).is_none());
        }
        assert!(run(13, [0; 4]).is_none());
        for j in 0..4 {
            let mut mask = [0; 4];
            mask[j] = 1;
            let seeds = run(13, mask).unwrap();
            assert_eq!(seeds.rho, mask);
            assert_eq!(seeds.trials, 48);
            assert_eq!(seeds.input.len(), 16278);
            for (i, x) in seeds.point.iter().enumerate() {
                assert_eq!(*x, [i as u64 + 1; 4]);
            }
        }
    }

    #[test]
    fn cubic_schedule_stops_before_binding_a_failed_challenge() {
        use std::cell::Cell as Counter;
        struct Tape {
            opened: Counter<usize>,
            fail: usize,
        }
        impl kernel::LiveXof<usize> for Tape {
            fn open(&self, pending: &[u8], _: &[u8; 34]) -> usize {
                let i = self.opened.get();
                assert!(i < 11);
                let frame = kernel::gate_poly_frame(i as u8, &[[i as u64; 4]; 4]).unwrap();
                assert!(pending[i * 1512..].starts_with(&frame));
                self.opened.set(i + 1);
                i
            }
            fn trial(&self, i: &mut usize) -> [u8; 8] {
                if *i == self.fail {
                    [255; 8]
                } else {
                    (*i as u64 + 1).to_le_bytes()
                }
            }
            fn absorb(&self, _: &mut usize, _: &[u8; 8]) {}
            fn digest(&self, i: usize) -> [u8; 64] {
                assert_ne!(i, self.fail);
                [0; 64]
            }
        }
        struct Engine(usize);
        impl kernel::GateEngine for Engine {
            fn message(&self, i: usize, claim: Cell) -> Option<[Cell; 4]> {
                assert_eq!(i, self.0);
                assert_eq!(claim, [i as u64; 4]);
                Some([claim; 4])
            }
            fn advance(&mut self, i: usize, p: &[Cell; 4], z: Cell) -> Option<Cell> {
                assert_eq!(i, self.0);
                assert_eq!(p, &[[i as u64; 4]; 4]);
                assert_eq!(z, [i as u64 + 1; 4]);
                self.0 += 1;
                Some(z)
            }
            fn terminal(&mut self, z: &[Cell; 11]) -> Option<[Cell; 4]> {
                assert_eq!(self.0, 11);
                for (i, x) in z.iter().enumerate() {
                    assert_eq!(*x, [i as u64 + 1; 4]);
                }
                Some([[42; 4]; 4])
            }
        }
        for fail in 0..=11 {
            let tape = Tape {
                opened: Counter::new(0),
                fail,
            };
            let mut engine = Engine(0);
            let out = kernel::gate_rounds(
                &tape,
                include_bytes!("scalar.bin"),
                4,
                &mut engine,
                vec![],
                [0; 4],
                48,
            );
            assert_eq!(engine.0, fail);
            assert_eq!(tape.opened.get(), (fail + 1).min(11));
            if fail < 11 {
                assert!(out.is_none());
            } else {
                let result = out.unwrap();
                assert_eq!(result.trials, 92);
                assert_eq!(result.post.len(), 16808);
                assert_eq!(result.sent, [[42; 4]; 4]);
            }
        }
    }
}
