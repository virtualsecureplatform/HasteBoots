//! Start the registered gate proof using only data held by the installed job.
use super::{Cell, Domain, FORK, SEGMENT_BYTES, fold, kernel};
use crate::v13::rows::{ExtensionTree, Installed};

/// A linear challenge bound to the recorded proof, its four response roots
/// and the two lookup claims. Keep the short columns for the cross openings.
pub struct GateStart<'a> {
    installed: Installed<'a>,
    br: Box<[Cell; 1534]>,
    ks: Box<[Cell; 255]>,
    claims: [Cell; 2],
    post: Vec<u8>,
    lin: Cell,
    y: Cell,
    column: fold::SparseColumn,
    trials: usize,
}

// Determined entirely by the installed job before the first gate message.
// Keep these values private to this attempt. They never come from a request.
struct VerifierInputs {
    br: Box<[Cell; 1534]>,
    ks: Box<[Cell; 255]>,
    claims: [Cell; 2],
    lin: Cell,
}

struct LinearDraw {
    inputs: VerifierInputs,
    post: Vec<u8>,
    trials: usize,
}

impl<'a> Installed<'a> {
    fn linear_draw(&self) -> Option<LinearDraw> {
        let record = self.recorded();
        let prepared = record.prepared();
        let (slot, salt) = prepared.registration();
        let domain = Domain::Online(slot, salt).shake();
        let mut prior = Vec::new();
        prior
            .try_reserve_exact(record.prefix().len().checked_add(578)?)
            .ok()?;
        prior.extend_from_slice(record.prefix());
        let mut child = kernel::fork_child(&domain, prior, &self.finish(), &FORK);
        child.try_reserve_exact(SEGMENT_BYTES + 1783).ok()?;

        let mut br: Box<[Cell; 1534]> = vec![[0; 4]; 1534].into_boxed_slice().try_into().ok()?;
        let mut ks: Box<[Cell; 255]> = vec![[0; 4]; 255].into_boxed_slice().try_into().ok()?;
        let columns = prepared.comparisons().columns(&mut br, &mut ks)?;
        let [_, rotation, switching, _] = self.rows();
        let claims = fold::lookup_claims(rotation, switching, columns.br, columns.ks);
        let (post, lin, trials) = kernel::gate_linear(
            &domain,
            child,
            include_bytes!("../scalar.bin"),
            9,
            &claims[0],
            &claims[1],
        )?;
        Some(LinearDraw {
            inputs: VerifierInputs {
                br,
                ks,
                claims,
                lin,
            },
            post,
            trials,
        })
    }
    /// Start the gate fork at cursor zero and sample the linear coefficient.
    /// Form the first claim on the populated fourth row. The replay
    /// prefix remains available for the final proof.
    pub fn begin_gate(self) -> Option<GateStart<'a>> {
        let LinearDraw {
            inputs:
                VerifierInputs {
                    br,
                    ks,
                    claims,
                    lin,
                },
            post,
            trials,
        } = self.linear_draw()?;
        let prepared = self.recorded().prepared();
        let pair = prepared.comparisons();
        let column = fold::ledger::column(
            lin,
            pair.rotation.first,
            &pair.rotation.layers,
            pair.switching.first,
            &pair.switching.layers,
        )?;
        let (y, column) = fold::ledger::claim(self.rows()[3], column)?;
        Some(GateStart {
            installed: self,
            br,
            ks,
            claims,
            post,
            lin,
            y,
            column,
            trials,
        })
    }
}

impl<'a> GateStart<'a> {
    /// The same witness, replay header and response trees.
    pub fn installed(&self) -> &Installed<'a> {
        &self.installed
    }

    /// Lookup weights for the rotation and switching banks, in that order.
    pub fn weights(&self) -> (&[Cell; 1534], &[Cell; 255]) {
        (&self.br, &self.ks)
    }

    /// Canonical masked claims included in the child transcript.
    pub fn claims(&self) -> [Cell; 2] {
        self.claims
    }

    /// Linear coefficient used to combine the ledger equations.
    pub fn linear(&self) -> Cell {
        self.lin
    }

    /// Gate claim before the eleven equality challenges.
    pub fn y(&self) -> Cell {
        self.y
    }

    /// Gate coefficients including the final gate, before the blind.
    pub fn gate_column(&self) -> &[(usize, Cell)] {
        &self.column
    }

    /// Eight-byte trials used for this one scalar, including rejections.
    pub fn trials(&self) -> usize {
        self.trials
    }

    /// Child transcript through the linear challenge receipt.
    pub fn transcript(&self) -> &[u8] {
        &self.post
    }
}

/// Inputs shared by both gate APIs once the claim and row are fixed.
pub(super) struct Rounds<'a> {
    pub(super) aux: &'a fold::Auxiliary,
    pub(super) gates: &'a [fold::Gate],
    pub(super) row: &'a fold::Auxiliary,
    pub(super) gm: usize,
    pub(super) fuel: usize,
    pub(super) pre: Vec<u8>,
    pub(super) y: Cell,
    pub(super) first: usize,
}

pub(super) struct Completed {
    pub(super) proof: super::body::Gate,
    pub(super) root: Cell,
    pub(super) post: Vec<u8>,
    pub(super) challenges: ([Cell; 11], Cell, [Cell; 11]),
    pub(super) trials: usize,
}

impl Rounds<'_> {
    pub(super) fn run(
        self,
        domain: &super::Shake256,
        table: &mut fold::GateTable,
        weights: &mut [Cell; 2048],
    ) -> Option<Completed> {
        let Self {
            aux,
            gates,
            row,
            gm,
            fuel,
            pre,
            y,
            first,
        } = self;
        let descriptor = include_bytes!("../scalar.bin");
        let kernel::GateSeeds {
            input,
            point: r,
            rho,
            trials,
        } = kernel::gate_seeds(domain, pre, descriptor, fuel, &y)?;
        let claim = fold::gate_initial(aux, gm, rho)?;
        fold::gate_weights(&r, weights);
        if !fold::gate_start(aux, gates, weights, table) {
            return None;
        }
        let mut engine = super::Engine {
            aux,
            gates,
            row,
            gm,
            rho,
            weights,
            table,
        };
        let kernel::GateTrace {
            post,
            polys,
            z,
            sent,
            trials,
        } = kernel::gate_rounds(domain, descriptor, fuel, &mut engine, input, claim, trials)?;
        let trials = first.checked_add(trials)?;
        let (post, root, used) = kernel::gate_fold(domain, post, descriptor, fuel)?;
        if post.len() != 1716 + SEGMENT_BYTES {
            return None;
        }
        Some(Completed {
            proof: super::body::Gate { y, polys, sent },
            root,
            post,
            challenges: (r, rho, z),
            trials: trials.checked_add(used)?,
        })
    }
}

/// Eleven masked rounds and the root folding receipt for one registered job.
/// The terminal equality table and the short columns are reused by the openings.
pub struct GateProof<'a> {
    installed: Installed<'a>,
    br: Box<[Cell; 1534]>,
    ks: Box<[Cell; 255]>,
    claims: [Cell; 2],
    lin: Cell,
    column: fold::SparseColumn,
    weights: Box<[Cell; 2048]>,
    completed: Completed,
}

impl<'a> GateStart<'a> {
    /// Consume the linear draw. The caller may reuse the scratch table
    /// for the next job. Its contents are private on success and failure.
    pub fn prove(self, table: &mut fold::GateTable) -> Option<GateProof<'a>> {
        let Self {
            installed,
            br,
            ks,
            claims,
            post,
            lin,
            y,
            column,
            trials,
        } = self;
        let (slot, salt) = installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let [aux, _, _, row] = installed.rows();
        let mut weights: Box<[Cell; 2048]> =
            vec![[0; 4]; 2048].into_boxed_slice().try_into().ok()?;
        let completed = Rounds {
            aux,
            gates: installed.gates(),
            row,
            gm: 28000,
            fuel: 9,
            pre: post,
            y,
            first: trials,
        }
        .run(&domain, table, &mut weights)?;
        Some(GateProof {
            installed,
            br,
            ks,
            claims,
            lin,
            column,
            weights,
            completed,
        })
    }
}

impl<'a> GateProof<'a> {
    /// Auxiliary terms from the top checks and both GKR layer chains.
    /// This excludes the multiplicity, terminal, lift, mask and PBS rows.
    pub fn comparison_column(&self) -> Option<fold::SparseColumn> {
        let pair = self.installed.recorded().prepared().comparisons();
        fold::ledger::aux_comparisons(
            self.lin,
            pair.rotation.first,
            pair.rotation.zk,
            &pair.rotation.layers,
            pair.switching.first,
            pair.switching.zk,
            &pair.switching.layers,
        )
    }

    /// Both equations relating the short diagonals and the masked sums.
    pub fn multiplicity_column(&self) -> Option<fold::SparseColumn> {
        let job = self.installed.recorded();
        let pair = job.prepared().comparisons();
        fold::ledger::multiplicities(
            self.lin,
            &self.br,
            &self.ks,
            pair.rotation.registered.delta,
            pair.switching.registered.delta,
            job.rotation_sources().1,
            job.switching_sources().1,
        )
    }

    /// Alias, numerator and denominator terms for the two final GKR layers.
    pub fn terminal_column(&self) -> Option<fold::SparseColumn> {
        let job = self.installed.recorded();
        let pair = job.prepared().comparisons();
        fold::ledger::terminals(
            self.lin,
            &job.rotation_sources().0,
            &job.switching_sources().0,
            &pair.rotation.registered.pairs,
            &pair.switching.registered.pairs,
            &pair.rotation.layers,
            &pair.switching.layers,
        )
    }

    /// Row masks from the exact challenge prefixes used for the bank outputs.
    pub fn stage_mask_column(&self) -> Option<fold::SparseColumn> {
        let stages = self.installed.recorded().stages();
        fold::ledger::stage_masks(
            self.lin,
            stages.rotation.1.get(..188)?,
            stages.switching.1.get(..27)?,
        )
    }

    /// Representative lifts between the terminal source and stage rows.
    pub fn lift_column(&self) -> Option<fold::SparseColumn> {
        let job = self.installed.recorded();
        fold::ledger::lifts(
            self.lin,
            job.rotation_sources(),
            job.switching_sources(),
            &job.prepared().comparisons().rotation.layers,
        )
    }

    /// Contribution of all public PBS rows to the first auxiliary block.
    pub fn pbs_coefficient(&self) -> Option<Cell> {
        fold::ledger::pbs(self.lin, &self.installed.ledger_angles())
    }

    /// All auxiliary equations and the final balancing block, before
    /// installing the blind. This is the first of six auxiliary columns.
    pub fn auxiliary_column(&self) -> Option<fold::SparseColumn> {
        Some(fold::ledger::complete(
            self.comparison_column()?,
            self.pbs_coefficient()?,
            &self.multiplicity_column()?,
            &self.terminal_column()?,
            &self.stage_mask_column()?,
            &self.lift_column()?,
        ))
    }

    /// The job retains both the initial replay header and the response trees.
    pub fn installed(&self) -> &Installed<'a> {
        &self.installed
    }

    /// Rotation and switching columns, in lookup order.
    pub fn lookup_weights(&self) -> (&[Cell; 1534], &[Cell; 255]) {
        (&self.br, &self.ks)
    }

    /// The two masked multiplicity claims.
    pub fn claims(&self) -> [Cell; 2] {
        self.claims
    }

    /// The equation batching coefficient.
    pub fn linear(&self) -> Cell {
        self.lin
    }

    /// Coefficients of the gate ledger before the blind.
    pub fn gate_column(&self) -> &[(usize, Cell)] {
        &self.column
    }

    /// Equality weights at the eleven sumcheck challenges.
    pub fn terminal_weights(&self) -> &[Cell; 2048] {
        &self.weights
    }

    /// Equality point, masking scalar and sumcheck challenges.
    pub fn challenges(&self) -> &([Cell; 11], Cell, [Cell; 11]) {
        &self.completed.challenges
    }

    /// Initial claim, eleven cubics and four terminal openings.
    pub fn proof(&self) -> &super::body::Gate {
        &self.completed.proof
    }

    /// Coefficient for folding the columns, drawn after the terminal frame.
    pub fn root(&self) -> Cell {
        self.completed.root
    }

    /// Child transcript through the root folding receipt.
    pub fn transcript(&self) -> &[u8] {
        &self.completed.post
    }

    /// Eight-byte trials from the linear draw through the root fold.
    pub fn trials(&self) -> usize {
        self.completed.trials
    }
}

/// The four registered rows and their folded opening vectors at the
/// stage batching challenge. Keep both long columns borrowed until the
/// continuation finishes, so callers cannot substitute another matrix.
pub struct Opened<'a, 'm> {
    installed: Installed<'a>,
    stage: super::Stage,
    br: Box<[Cell; 1534]>,
    ks: Box<[Cell; 255]>,
    aux: &'m mut [Cell; 32768],
    gate: &'m mut [Cell; 32768],
}

impl<'a> GateProof<'a> {
    /// Reuse the terminal equality weights and both short lookup vectors.
    /// Bind all twelve cross terms in the online child before drawing beta.
    /// Scratch can be reused after failure or when the opening is dropped.
    pub fn open<'m>(self, m: super::Matrix<'m>) -> Option<Opened<'a, 'm>> {
        let ledger = self.auxiliary_column()?;
        let Self {
            installed,
            br,
            ks,
            claims,
            lin,
            column,
            weights,
            completed,
        } = self;
        let Completed {
            proof,
            root,
            post,
            challenges,
            trials,
        } = completed;
        let (slot, salt) = installed.recorded().prepared().registration();
        let segment = super::Segment {
            rows: installed.rows(),
            br: &br,
            ks: &ks,
            claims,
            ledgers: (ledger, column),
            factors: fold::factor_columns(installed.gates(), &weights)?,
            product: fold::product_column(&weights),
            masks: fold::sumcheck_columns(28000, &challenges.2)?,
            domain: Domain::Online(slot, salt).shake(),
            fuel: 9,
            root,
            lin,
            proof,
            post,
            challenges,
            trials,
        };
        let super::Matrix { aux_out, gate_out } = m;
        let stage = segment.open(super::Matrix { aux_out, gate_out })?;
        Some(Opened {
            installed,
            stage,
            br,
            ks,
            aux: aux_out,
            gate: gate_out,
        })
    }
}

impl<'a> Opened<'a, '_> {
    /// The job that fixed all four commitments and the public statement.
    pub fn installed(&self) -> &Installed<'a> {
        &self.installed
    }

    /// The gate frames, cross terms and transcript through the beta receipt.
    pub fn stage(&self) -> &super::Stage {
        &self.stage
    }

    /// Auxiliary and gate vectors, including the two blind blocks.
    pub fn folded(&self) -> (&[Cell; 32768], &[Cell; 32768]) {
        (self.aux, self.gate)
    }

    /// Rotation and switching prefixes. Each uses its own pad and blind.
    pub fn lookup_weights(&self) -> (&[Cell; 1534], &[Cell; 255]) {
        (&self.br, &self.ks)
    }
}

/// The beta-weighted column and mask claim. Both output buffers stay
/// private to this proof until the opening protocol releases them.
pub struct Batched<'a, 'm> {
    installed: Installed<'a>,
    inputs: VerifierInputs,
    stage: super::Stage,
    matrix: super::Matrix<'m>,
    mask: Cell,
    claims: [Cell; 4],
}

impl<'a, 'm> Opened<'a, 'm> {
    /// Replace the first folded column with the weighted sum. Retain both
    /// short columns for local verification and stream the original mask.
    pub fn batch(self) -> Option<Batched<'a, 'm>> {
        let Self {
            installed,
            stage,
            br,
            ks,
            aux,
            gate,
        } = self;
        let first = fold::multiplicity_dot(installed.rows()[0], aux);
        let claims = fold::opening::claims(
            stage.batching[2],
            first,
            stage.claims[0],
            stage.claims[1],
            stage.proof.y,
            stage.batching[1],
            stage.proof.sent[2],
            &stage.cross,
        );
        let mask = fold::opening::batch(
            stage.batching[2],
            aux,
            &br,
            &ks,
            gate,
            installed.recorded().prepared().coins().final_words(),
        )?;
        Some(Batched {
            installed,
            inputs: VerifierInputs {
                br,
                ks,
                claims: stage.claims,
                lin: stage.batching[0],
            },
            stage,
            matrix: super::Matrix {
                aux_out: aux,
                gate_out: gate,
            },
            mask,
            claims,
        })
    }
}

impl<'a> Batched<'a, '_> {
    /// The installed job including the private mask coefficients.
    pub fn installed(&self) -> &Installed<'a> {
        &self.installed
    }

    /// Transcript and stage challenges used in the opening.
    pub fn stage(&self) -> &super::Stage {
        &self.stage
    }

    /// All four opening vectors combined in ascending powers of beta.
    pub fn weights(&self) -> &[Cell; 32768] {
        self.matrix.aux_out
    }

    /// Inner products with the combined vector in the installed row order.
    pub fn row_claims(&self) -> &[Cell; 4] {
        &self.claims
    }

    /// Inner product of the private mask and the combined vector.
    pub fn mask_claim(&self) -> Cell {
        self.mask
    }
}

/// A private mask commitment bound to the rows of this proof.
pub struct Committed<'a, 'm> {
    batch: Batched<'a, 'm>,
    tree: crate::v13::rows::MaskTree,
}

impl<'a, 'm> Batched<'a, 'm> {
    /// Transform each of the four base-field lanes and commit in WHG1
    /// order under the original online domain.
    pub fn commit_mask(self) -> Committed<'a, 'm> {
        let job = self.installed.recorded().prepared();
        let (slot, salt) = job.registration();
        let tree = crate::v13::rows::MaskTree::commit_mask(
            &Domain::Online(slot, salt).shake(),
            job.coins().final_words(),
        );
        Committed { batch: self, tree }
    }
}

impl<'a, 'm> Committed<'a, 'm> {
    /// Matrix, challenge transcript and installed rows.
    pub fn batch(&self) -> &Batched<'a, 'm> {
        &self.batch
    }

    /// Mask leaves and authentication nodes for the queried indices.
    pub fn mask_tree(&self) -> &crate::v13::rows::MaskTree {
        &self.tree
    }
}

/// The four-row opening and the mask have been bound to the transcript.
pub struct Shared<'a, 'm> {
    committed: Committed<'a, 'm>,
    eta: Cell,
}

impl<'a, 'm> Committed<'a, 'm> {
    /// Bind the installed descriptors, row claims, mask root and mask claim
    /// before mixing the five sources. Use the same online domain and fuel.
    pub fn sample_eta(mut self) -> Option<Shared<'a, 'm>> {
        let (slot, salt) = self.batch.installed.recorded().prepared().registration();
        let finish = self.batch.installed.finish();
        let stage = &mut self.batch.stage;
        stage.post.try_reserve(2262).ok()?;
        let (post, eta, used) = kernel::instance_eta(
            &Domain::Online(slot, salt).shake(),
            std::mem::take(&mut stage.post),
            include_bytes!("../scalar.bin"),
            9,
            &finish,
            &self.batch.claims,
            &self.tree.root(),
            &self.batch.mask,
        )?;
        if post.len() != 41668 {
            return None;
        }
        stage.post = post;
        stage.trials = stage.trials.checked_add(used)?;
        Some(Shared {
            committed: self,
            eta,
        })
    }
}

impl<'a, 'm> Shared<'a, 'm> {
    /// The retained opening with its transcript advanced through eta.
    pub fn committed(&self) -> &Committed<'a, 'm> {
        &self.committed
    }

    /// Challenge for the four rows and the mask, in ascending powers.
    pub fn eta(&self) -> Cell {
        self.eta
    }
}

/// Initial polynomial, weights and claimed inner product for the shared
/// sumcheck. The gate scratch buffer now holds the mixed polynomial.
pub struct Mixed<'a, 'm> {
    shared: Shared<'a, 'm>,
    sigma: Cell,
}

impl<'a, 'm> Shared<'a, 'm> {
    /// Mix the committed sources in place using the challenge just drawn.
    pub fn mix(mut self) -> Option<Mixed<'a, 'm>> {
        let batch = &mut self.committed.batch;
        let [aux, br, ks, gate] = batch.installed.rows();
        let mask = batch.installed.recorded().prepared().coins().final_words();
        if !fold::opening::mix(self.eta, aux, br, ks, gate, mask, batch.matrix.gate_out) {
            return None;
        }
        let sigma = fold::opening::sigma(self.eta, &batch.claims, batch.mask);
        Some(Mixed {
            shared: self,
            sigma,
        })
    }
}

impl<'a, 'm> Mixed<'a, 'm> {
    /// Instance and retained commitments through eta.
    pub fn shared(&self) -> &Shared<'a, 'm> {
        &self.shared
    }

    /// Coefficients of the mixed polynomial in the registered order.
    pub fn polynomial(&self) -> &[Cell; 32768] {
        self.shared.committed.batch.matrix.gate_out
    }

    /// The inner product claimed by the verifier's initial state.
    pub fn sigma(&self) -> Cell {
        self.sigma
    }
}

// These buffers no longer contain the original opening weights. Keep them
// private to the continuation so a caller cannot reuse a stale matrix.
struct SumCursor<'a, 'm> {
    proof: Committed<'a, 'm>,
    size: usize,
    claim: Cell,
}

struct Quadratics<const N: usize> {
    checks: [super::body::Polynomial; N],
    points: [Cell; N],
}

impl SumCursor<'_, '_> {
    fn check<const N: usize>(&mut self, round: u8) -> Option<Quadratics<N>> {
        let batch = &mut self.proof.batch;
        let (slot, salt) = batch.installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let stage = &mut batch.stage;
        stage.post.try_reserve(1479 * N).ok()?;
        let mut checks = [[[0; 4]; 3]; N];
        let mut points = [[0; 4]; N];
        for j in 0..N {
            let half = self.size / 2;
            let poly = fold::opening::quadratic(
                batch.matrix.gate_out,
                batch.matrix.aux_out,
                half,
                self.claim,
            )?;
            let (post, alpha, used) = kernel::quadratic_alpha(
                &domain,
                std::mem::take(&mut stage.post),
                include_bytes!("../scalar.bin"),
                9,
                round,
                j as u8,
                &poly,
            )?;
            if !fold::opening::bind(batch.matrix.gate_out, half, alpha)
                || !fold::opening::bind(batch.matrix.aux_out, half, alpha)
            {
                return None;
            }
            stage.post = post;
            stage.trials = stage.trials.checked_add(used)?;
            checks[j] = poly;
            points[j] = alpha;
            self.claim = fold::opening::evaluate(&poly, alpha);
            self.size = half;
        }
        Some(Quadratics { checks, points })
    }
}

/// Two initial sumcheck messages and the folded 8192-entry tables.
pub struct FirstFold<'a, 'm> {
    state: SumCursor<'a, 'm>,
    initial: Quadratics<2>,
}

impl<'a, 'm> Mixed<'a, 'm> {
    /// Prove and fold the first two variables. The polynomial for each
    /// variable enters the transcript before its challenge is available.
    pub fn first_fold(self) -> Option<FirstFold<'a, 'm>> {
        let mut state = SumCursor {
            proof: self.shared.committed,
            size: 32768,
            claim: self.sigma,
        };
        let initial = state.check::<2>(0)?;
        Some(FirstFold { state, initial })
    }
}

impl FirstFold<'_, '_> {
    /// The two quadratics in increasing degree order.
    pub fn checks(&self) -> &[super::body::Polynomial; 2] {
        &self.initial.checks
    }

    /// Evaluation point in variable order.
    pub fn points(&self) -> &[Cell; 2] {
        &self.initial.points
    }

    /// Remaining polynomial and weights for the first WHIR commitment.
    pub fn folded(&self) -> (&[Cell], &[Cell]) {
        let matrix = &self.state.proof.batch.matrix;
        (
            &matrix.gate_out[..self.state.size],
            &matrix.aux_out[..self.state.size],
        )
    }

    /// Inner product after both variables have been bound.
    pub fn claim(&self) -> Cell {
        self.state.claim
    }

    /// Transcript after the second alpha draw.
    pub fn transcript(&self) -> &[u8] {
        &self.state.proof.batch.stage.post
    }

    /// Scalar trials in this fork, including rejections.
    pub fn trials(&self) -> usize {
        self.state.proof.batch.stage.trials
    }
}

/// The first extension commitment. Keep the tree to answer the next
/// stage's queries after its nonce has been fixed.
pub struct FirstRoot<'a, 'm> {
    folded: FirstFold<'a, 'm>,
    tree: ExtensionTree<8, 13>,
}

impl<'a, 'm> FirstFold<'a, 'm> {
    /// Commit to the active 8192 entries before drawing the evaluation point.
    pub fn commit(self) -> FirstRoot<'a, 'm> {
        let (slot, salt) = self
            .state
            .proof
            .batch
            .installed
            .recorded()
            .prepared()
            .registration();
        let domain = Domain::Online(slot, salt).shake();
        let tree = ExtensionTree::commit_extension(&domain, 1, self.folded().0);
        FirstRoot { folded: self, tree }
    }
}

impl<'a, 'm> FirstRoot<'a, 'm> {
    /// Private leaves and authentication nodes of the first WHE1 tree.
    pub fn tree(&self) -> &ExtensionTree<8, 13> {
        &self.tree
    }

    /// Sumcheck messages and transcript used to build the commitment.
    pub fn folded(&self) -> &FirstFold<'a, 'm> {
        &self.folded
    }
}

struct Point {
    z: Cell,
    value: Cell,
}

impl SumCursor<'_, '_> {
    fn evaluate(&mut self, destination: u8, root: &[u8; 64]) -> Option<Point> {
        let batch = &mut self.proof.batch;
        let (slot, salt) = batch.installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let stage = &mut batch.stage;
        stage.post.try_reserve(1497).ok()?;
        let (post, z, used) = kernel::whir_point(
            &domain,
            std::mem::take(&mut stage.post),
            include_bytes!("../scalar.bin"),
            9,
            destination,
            root,
        )?;
        let value = fold::opening::ood(batch.matrix.gate_out, self.size, z)?;
        stage.post = kernel::whir_evaluation(post, destination, &value);
        stage.trials = stage.trials.checked_add(used)?;
        Some(Point { z, value })
    }
}

/// First out-of-domain point and its evaluation, before nonce selection.
pub struct FirstEvaluation<'a, 'm> {
    root: FirstRoot<'a, 'm>,
    point: Point,
}

impl<'a, 'm> FirstRoot<'a, 'm> {
    /// Draw the first out-of-domain point and bind its evaluation.
    pub fn evaluate(mut self) -> Option<FirstEvaluation<'a, 'm>> {
        let point = self.folded.state.evaluate(1, &self.tree.root())?;
        Some(FirstEvaluation { root: self, point })
    }
}

impl<'a, 'm> FirstEvaluation<'a, 'm> {
    /// Private codeword retained for the next stage.
    pub fn tree(&self) -> &ExtensionTree<8, 13> {
        &self.root.tree
    }

    /// The active polynomial and weights remain available for the shift.
    pub fn folded(&self) -> (&[Cell], &[Cell]) {
        self.root.folded.folded()
    }

    /// Transcript including the evaluation.
    pub fn transcript(&self) -> &[u8] {
        self.root.folded.transcript()
    }

    /// Fork scalar trials through the first evaluation point.
    pub fn trials(&self) -> usize {
        self.root.folded.trials()
    }

    /// Challenge used to evaluate the folded polynomial.
    pub fn point(&self) -> Cell {
        self.point.z
    }

    /// Claimed value absorbed before query selection.
    pub fn value(&self) -> Cell {
        self.point.value
    }
}

// 267 batches of the registered 18-bit search. This is shared by
// the three shifted rounds and the final polynomial.
const SEARCH_LIMIT: u64 = 267 * (1 << 18);

struct Mined {
    seed: [u8; 32],
    nonce: u64,
}

impl SumCursor<'_, '_> {
    fn mine(&mut self) -> Option<Mined> {
        let batch = &mut self.proof.batch;
        let (slot, salt) = batch.installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let post = &mut batch.stage.post;
        post.try_reserve(106).ok()?;
        let (next, seed) = kernel::whir_seed(&domain, std::mem::take(post));
        *post = next;
        let nonce = kernel::whir_mine(&domain, &seed, SEARCH_LIMIT)?;
        Some(Mined { seed, nonce })
    }
}

/// The first accepted nonce and seed, before the first coset draw.
pub struct FirstNonce<'a, 'm> {
    evaluation: FirstEvaluation<'a, 'm>,
    mined: Mined,
}

impl<'a, 'm> FirstEvaluation<'a, 'm> {
    /// Try the registered nonce range in increasing order.
    pub fn mine(mut self) -> Option<FirstNonce<'a, 'm>> {
        let mined = self.root.folded.state.mine()?;
        Some(FirstNonce {
            evaluation: self,
            mined,
        })
    }
}

impl FirstNonce<'_, '_> {
    /// Output of the 32-byte proof-of-work seed request.
    pub fn seed(&self) -> &[u8; 32] {
        &self.mined.seed
    }

    /// The number of tests made, including the successful one, is nonce + 1.
    pub fn nonce(&self) -> u64 {
        self.mined.nonce
    }

    /// The seed request and response have entered the transcript.
    pub fn transcript(&self) -> &[u8] {
        self.evaluation.transcript()
    }
}

struct Draw<const T: usize> {
    ordered: [usize; T],
    gamma: Cell,
}

impl SumCursor<'_, '_> {
    fn queries<const T: usize, const N: usize>(
        &mut self,
        nonce: u64,
        mask: u64,
    ) -> Option<[usize; T]> {
        let batch = &mut self.proof.batch;
        let (slot, salt) = batch.installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let post = &mut batch.stage.post;
        post.try_reserve(127 + N).ok()?;
        let (next, bytes) = kernel::whir_queries::<_, N>(&domain, std::mem::take(post), nonce);
        *post = next;
        kernel::whir_positions(&bytes, mask)
    }

    fn draw<const T: usize, const N: usize>(&mut self, nonce: u64, mask: u64) -> Option<Draw<T>> {
        let ordered = self.queries::<T, N>(nonce, mask)?;
        let batch = &mut self.proof.batch;
        let (slot, salt) = batch.installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let stage = &mut batch.stage;
        stage.post.try_reserve(1334).ok()?;
        let (post, gamma, used) = kernel::whir_gamma(
            &domain,
            std::mem::take(&mut stage.post),
            include_bytes!("../scalar.bin"),
            9,
        )?;
        stage.post = post;
        stage.trials = stage.trials.checked_add(used)?;
        Some(Draw { ordered, gamma })
    }
}

/// The first WHIR exchange through the shift challenge.
pub struct FirstReply<'a, 'm> {
    previous: FirstNonce<'a, 'm>,
    draw: Draw<106>,
}

impl<'a, 'm> FirstNonce<'a, 'm> {
    /// Bind this nonce, then sample all 106 positions and the shift scalar.
    pub fn draw(mut self) -> Option<FirstReply<'a, 'm>> {
        let draw = self
            .evaluation
            .root
            .folded
            .state
            .draw::<106, 848>(self.mined.nonce, 32767)?;
        Some(FirstReply {
            previous: self,
            draw,
        })
    }
}

impl FirstReply<'_, '_> {
    /// Leaf positions including duplicates, in the original draw order.
    pub fn ordered(&self) -> &[usize; 106] {
        &self.draw.ordered
    }

    /// Scalar used to combine the current claim with the new evaluations.
    pub fn gamma(&self) -> Cell {
        self.draw.gamma
    }

    /// Transcript through the first shift challenge.
    pub fn transcript(&self) -> &[u8] {
        self.previous.transcript()
    }

    /// Total scalar trials in the current fork.
    pub fn trials(&self) -> usize {
        self.previous.evaluation.trials()
    }
}

impl FirstReply<'_, '_> {
    /// Return the base-field point and the folded evaluation for draw i.
    /// Draws retain their order and multiplicity even when leaves coincide.
    pub fn response(&self, i: usize) -> Option<(u64, Cell)> {
        self.previous
            .evaluation
            .root
            .tree
            .response(15, *self.draw.ordered.get(i)?)
    }
}

impl SumCursor<'_, '_> {
    fn shift<const T: usize, const W: usize, const H: usize>(
        &mut self,
        tree: &ExtensionTree<W, H>,
        bits: usize,
        point: &Point,
        draw: &Draw<T>,
    ) -> Option<()> {
        self.claim = fold::opening::shift(
            self.proof.batch.matrix.aux_out,
            self.size,
            self.claim,
            draw.gamma,
            point.z,
            point.value,
            tree.symbols(),
            bits,
            &draw.ordered,
        )?;
        Some(())
    }
}

/// The first exchange with the new evaluations incorporated into the claim.
pub struct FirstShift<'a, 'm> {
    reply: FirstReply<'a, 'm>,
}

impl<'a, 'm> FirstReply<'a, 'm> {
    /// Fold in the out-of-domain claim and all 106 ordered samples.
    pub fn shift(mut self) -> Option<FirstShift<'a, 'm>> {
        let evaluation = &mut self.previous.evaluation;
        evaluation.root.folded.state.shift(
            &evaluation.root.tree,
            15,
            &evaluation.point,
            &self.draw,
        )?;
        Some(FirstShift { reply: self })
    }
}

impl FirstShift<'_, '_> {
    fn cursor(&self) -> &SumCursor<'_, '_> {
        &self.reply.previous.evaluation.root.folded.state
    }

    /// Remaining polynomial and accumulated weights.
    pub fn folded(&self) -> (&[Cell], &[Cell]) {
        self.reply.previous.evaluation.folded()
    }

    /// Updated inner product, ready for round one.
    pub fn claim(&self) -> Cell {
        self.cursor().claim
    }

    /// The shift itself consumes no additional transcript bytes.
    pub fn transcript(&self) -> &[u8] {
        self.reply.transcript()
    }
}

/// A three-variable exchange. The codeword answers the following
/// round's queries. Only the stage itself enters the proof body.
pub struct MiddleRound<const T: usize, const W: usize, const H: usize> {
    /// Checked quadratics, next commitment, evaluation and nonce.
    pub stage: super::body::Stage<3>,
    /// Points at which the quadratics were bound.
    pub alphas: [Cell; 3],
    /// Out-of-domain challenge after absorbing the new commitment.
    pub point: Cell,
    /// Ordered locations used by the shift.
    pub ordered: [usize; T],
    /// Challenge for the ordered combination.
    pub gamma: Cell,
    /// Private codeword for the next opening.
    pub tree: ExtensionTree<W, H>,
}

impl SumCursor<'_, '_> {
    fn middle<const T: usize, const N: usize, const W: usize, const H: usize>(
        &mut self,
        round: u8,
        bits: usize,
    ) -> Option<MiddleRound<T, W, H>> {
        let q = self.check::<3>(round)?;
        let batch = &self.proof.batch;
        let (slot, salt) = batch.installed.recorded().prepared().registration();
        let domain = Domain::Online(slot, salt).shake();
        let destination = round + 1;
        let tree = ExtensionTree::commit_extension(
            &domain,
            destination,
            &batch.matrix.gate_out[..self.size],
        );
        let next_root = tree.root();
        let point = self.evaluate(destination, &next_root)?;
        let mined = self.mine()?;
        let draw = self.draw::<T, N>(mined.nonce, (1u64 << bits) - 1)?;
        self.shift(&tree, bits, &point, &draw)?;
        Some(MiddleRound {
            stage: kernel::whir_stage(q.checks, next_root, point.value, mined.nonce),
            alphas: q.points,
            point: point.z,
            ordered: draw.ordered,
            gamma: draw.gamma,
            tree,
        })
    }
}

/// All three WHIR shifts are complete. The last 128 cells remain live.
pub struct ShiftedRounds<'a, 'm> {
    first: FirstShift<'a, 'm>,
    second: MiddleRound<78, 8, 12>,
    third: MiddleRound<47, 2, 13>,
}

impl<'a, 'm> FirstShift<'a, 'm> {
    /// Run the two remaining commitment and shift exchanges.
    pub fn remaining_shifts(mut self) -> Option<ShiftedRounds<'a, 'm>> {
        let state = &mut self.reply.previous.evaluation.root.folded.state;
        let second = state.middle::<78, 624, 8, 12>(1, 13)?;
        let third = state.middle::<47, 376, 2, 13>(2, 12)?;
        Some(ShiftedRounds {
            first: self,
            second,
            third,
        })
    }
}

impl ShiftedRounds<'_, '_> {
    /// Exchange that reduces the polynomial to 1024 cells.
    pub fn second(&self) -> &MiddleRound<78, 8, 12> {
        &self.second
    }

    /// Exchange that reduces the polynomial to 128 cells.
    pub fn third(&self) -> &MiddleRound<47, 2, 13> {
        &self.third
    }

    /// Remaining polynomial and accumulated weights.
    pub fn folded(&self) -> (&[Cell], &[Cell]) {
        self.first.folded()
    }

    /// Claim for the final variable.
    pub fn claim(&self) -> Cell {
        self.first.claim()
    }

    /// Fork transcript through the third gamma.
    pub fn transcript(&self) -> &[u8] {
        self.first.transcript()
    }

    /// Number of field trials through the third gamma.
    pub fn trials(&self) -> usize {
        self.first.reply.trials()
    }
}

/// All proof messages and the four ordered query lists, before path extraction.
pub struct FinalRound<'a, 'm> {
    rounds: ShiftedRounds<'a, 'm>,
    terminal: super::body::Polynomial,
    alpha: Cell,
    nonce: u64,
    ordered: [usize; 34],
}

impl<'a, 'm> ShiftedRounds<'a, 'm> {
    /// Bind the last variable and the resulting 64 coefficients. The last
    /// opening uses a fresh nonce and has no shift or OOD challenge.
    pub fn finish(mut self) -> Option<FinalRound<'a, 'm>> {
        let state = &mut self.first.reply.previous.evaluation.root.folded.state;
        let q = state.check::<1>(3)?;
        let batch = &mut state.proof.batch;
        let poly = batch.matrix.gate_out[..state.size].try_into().ok()?;
        let post = &mut batch.stage.post;
        post.try_reserve(2148).ok()?;
        *post = kernel::whir_final(std::mem::take(post), poly);
        let mined = state.mine()?;
        let ordered = state.queries::<34, 272>(mined.nonce, 8191)?;
        Some(FinalRound {
            rounds: self,
            terminal: q.checks[0],
            alpha: q.points[0],
            nonce: mined.nonce,
            ordered,
        })
    }
}

impl FinalRound<'_, '_> {
    /// The ninth quadratic and its binding challenge.
    pub fn terminal(&self) -> (&super::body::Polynomial, Cell) {
        (&self.terminal, self.alpha)
    }

    /// Final coefficients and the weights for the closing inner product.
    pub fn folded(&self) -> (&[Cell], &[Cell]) {
        self.rounds.folded()
    }

    /// Value of the last quadratic at its challenge.
    pub fn claim(&self) -> Cell {
        self.rounds.claim()
    }

    /// First successful nonce for the final message.
    pub fn nonce(&self) -> u64 {
        self.nonce
    }

    /// Final leaf locations before multiproof deduplication.
    pub fn ordered(&self) -> &[usize; 34] {
        &self.ordered
    }

    /// Fork transcript through the final query answer.
    pub fn transcript(&self) -> &[u8] {
        self.rounds.transcript()
    }

    /// Scalar trials consumed by this fork.
    pub fn trials(&self) -> usize {
        self.rounds.trials()
    }
}

fn extension_opening<const W: usize, const H: usize, const T: usize>(
    tree: &ExtensionTree<W, H>,
    ordered: &[usize; T],
) -> super::body::Opening<W> {
    let indices = kernel::whir_unique(ordered);
    let plan = kernel::whir_path(indices.clone(), H);
    let (blocks, path) = tree.opening(&indices, &plan);
    super::body::Opening { blocks, path }
}

impl FinalRound<'_, '_> {
    /// Open just the selected leaves. The first five trees share a schedule,
    /// including the installed fourth row and the independent mask tree.
    pub fn openings(
        &self,
    ) -> (
        super::body::Base,
        super::body::Opening<8>,
        super::body::Opening<8>,
        super::body::Opening<2>,
    ) {
        let first = &self.rounds.first.reply;
        let initial = &first.previous.evaluation.root;
        let committed = &initial.folded.state.proof;
        let indices = kernel::whir_unique(&first.draw.ordered);
        let plan = kernel::whir_path(indices.clone(), 15);
        let mut paths = Vec::with_capacity(4);
        let rows = committed.batch.installed.trees().map(|tree| {
            let (values, path) = tree.opening(&indices, &plan);
            paths.push(path);
            values
        });
        let (masks, mask_path) = committed.tree.opening(&indices, &plan);
        (
            super::body::Base {
                rows,
                masks,
                paths,
                mask_path,
            },
            extension_opening(&initial.tree, &self.rounds.second.ordered),
            extension_opening(&self.rounds.second.tree, &self.rounds.third.ordered),
            extension_opening(&self.rounds.third.tree, &self.ordered),
        )
    }
}

impl<'a> FinalRound<'a, '_> {
    /// Emit only the registered public statement and proof fields. Move the
    /// prior frames from the original job, before the private gate fork.
    pub fn into_request(
        self,
    ) -> Option<crate::v13::native::RegisteredRequest<super::body::Fields>> {
        let (request, ()) = self.emit(|job, _| {
            let (output, prefix) = job.into_public();
            Some((output, prefix, ()))
        })?;
        Some(request)
    }

    /// Check the emitted response locally before dropping the installed rows.
    /// A failed check produces no request. No private row is serialized.
    pub fn into_checked_request(
        self,
    ) -> Option<crate::v13::native::RegisteredRequest<super::body::Fields>> {
        let (request, job) = self.emit(|job, _| {
            let record = job.recorded();
            Some((record.output().clone(), record.prefix().to_vec(), job))
        })?;
        job.verify_response(&request)?;
        Some(request)
    }

    /// Release the same response together with a local verifier for this
    /// specific installation. Never accept a verifier from the proving peer.
    pub fn into_request_with_verifier(
        self,
    ) -> Option<(
        crate::v13::native::RegisteredRequest<super::body::Fields>,
        RegisteredVerifier,
    )> {
        self.emit(|job, inputs| {
            let frozen = job.seal(inputs)?;
            Some((frozen.output.clone(), frozen.prefix.clone(), frozen))
        })
    }

    fn emit<T>(
        self,
        split: impl FnOnce(
            Installed<'a>,
            VerifierInputs,
        ) -> Option<(crate::v13::native::ClaimedOutput, Vec<u8>, T)>,
    ) -> Option<(
        crate::v13::native::RegisteredRequest<super::body::Fields>,
        T,
    )> {
        let (first_path, second_path, third_path, opening) = self.openings();
        let poly = self.folded().0.try_into().ok()?;
        let ShiftedRounds {
            first,
            second,
            third,
        } = self.rounds;
        let first = first.reply.previous;
        let first_root = first.evaluation.root;
        let initial = kernel::whir_stage(
            first_root.folded.initial.checks,
            first_root.tree.root(),
            first.evaluation.point.value,
            first.mined.nonce,
        );
        let committed = first_root.folded.state.proof;
        let root = committed.tree.root();
        let batch = committed.batch;
        let groups = batch.installed.descriptors();
        let (output, prefix, decoder) = split(batch.installed, batch.inputs)?;
        let proof = kernel::whir_fields(
            prefix,
            batch.stage.proof,
            batch.stage.cross,
            groups,
            root,
            batch.mask,
            initial,
            second.stage,
            third.stage,
            self.terminal,
            first_path,
            second_path,
            third_path,
            poly,
            self.nonce,
            opening,
        );
        let request = crate::v13::native::RegisteredRequest { output, proof };
        Some((request, decoder))
    }
}

/// Borrow the exact public projections of a replayed job. Keep the
/// registered table order and omit the two trailing receipt sequences.
impl Installed<'_> {
    pub(crate) fn public_circuit<'a>(
        &'a self,
        br: &'a [Cell; 1534],
        ks: &'a [Cell; 255],
        constants: &'a [(usize, Cell)],
    ) -> Option<fold::ledger::PublicCircuit<'a>> {
        use fold::ledger::{PublicCircuit, PublicSide};
        let job = self.recorded();
        let pair = job.prepared().comparisons();
        let l = &pair.rotation;
        let r = &pair.switching;
        let left = PublicSide {
            first: l.first,
            zk: l.zk,
            delta: l.registered.delta,
            layers: &l.layers,
            pairs: &l.registered.pairs,
            sources: job.rotation_sources(),
            draws: job.stages().rotation.1.get(..188)?,
        };
        let right = PublicSide {
            first: r.first,
            zk: r.zk,
            delta: r.registered.delta,
            layers: &r.layers,
            pairs: &r.registered.pairs,
            sources: job.switching_sources(),
            draws: job.stages().switching.1.get(..27)?,
        };
        Some(PublicCircuit {
            gates: self.gates(),
            constants,
            angles: self.ledger_angles(),
            left,
            right,
            br,
            ks,
        })
    }
}

impl Installed<'_> {
    /// Check a response against this specific, already installed job.
    ///
    /// The caller must retain the original private rows and completed
    /// registration. This is a local check. Never construct the decoder
    /// from a submitted witness or expose its rows over the wire.
    /// The report counts trials and authenticated positions after replay.
    pub fn verify_response(
        &self,
        request: &crate::v13::native::RegisteredRequest<super::body::Fields>,
    ) -> Option<kernel::WhirReport> {
        let record = self.recorded();
        if !kernel::whir_matches(
            record.output().words(),
            record.prefix(),
            request.output.words(),
            &request.proof,
        ) {
            return None;
        }
        let prepared = record.prepared();
        let (slot, salt) = prepared.registration();
        let domain = Domain::Online(slot, salt).shake();
        let mut br: Box<[Cell; 1534]> = vec![[0; 4]; 1534].into_boxed_slice().try_into().ok()?;
        let mut ks: Box<[Cell; 255]> = vec![[0; 4]; 255].into_boxed_slice().try_into().ok()?;
        let cols = prepared.comparisons().columns(&mut br, &mut ks)?;
        let [aux, rotation, switching, gate] = self.rows();
        let [left, right] = fold::lookup_claims(rotation, switching, cols.br, cols.ks);
        let src = fold::ledger::RetainedCircuit {
            circuit: self.public_circuit(cols.br, cols.ks, &[])?,
            aux,
            gate,
        };
        let column = || -> Option<Box<[Cell; 32768]>> {
            vec![[0; 4]; 32768].into_boxed_slice().try_into().ok()
        };
        let mut a = column()?;
        let mut g = column()?;
        let mut prior = Vec::new();
        prior
            .try_reserve_exact(record.prefix().len().checked_add(578)?)
            .ok()?;
        prior.extend_from_slice(record.prefix());
        kernel::whir_respond(
            &domain,
            &super::Arithmetic,
            include_bytes!("../scalar.bin"),
            &FORK,
            prior,
            &self.finish(),
            &request.proof.body,
            left,
            right,
            cols.br,
            cols.ks,
            &src,
            &mut a,
            &mut g,
        )
    }
}

/// Verifier for one recorded installation. Its constructor consumes
/// the trusted job and drops all row buffers, tapes and Merkle trees.
/// Keep it local to this slot. No network decoder constructs this type.
pub struct RegisteredVerifier {
    slot: u64,
    salt: crate::v13::Salt,
    output: crate::v13::native::ClaimedOutput,
    prefix: Vec<u8>,
    finish: kernel::ForkFinish,
    br: Box<[Cell; 1534]>,
    ks: Box<[Cell; 255]>,
    claims: [Cell; 2],
    source: super::CachedColumns,
}

impl Installed<'_> {
    /// Build a verifier directly from an installation without running the prover.
    pub fn into_verifier(self) -> Option<RegisteredVerifier> {
        let inputs = self.linear_draw()?.inputs;
        self.seal(inputs)
    }

    fn seal(self, inputs: VerifierInputs) -> Option<RegisteredVerifier> {
        let VerifierInputs {
            br,
            ks,
            claims,
            lin,
        } = inputs;
        let installed = self;
        let (slot, salt) = installed.recorded().prepared().registration();
        let finish = installed.finish();
        let [aux, _, _, gate] = installed.rows();
        let source = fold::ledger::RetainedCircuit {
            circuit: installed.public_circuit(&br, &ks, &[])?,
            aux,
            gate,
        };
        let ledger = fold::ledger::ledger_at(lin, &source)?;
        let (output, prefix, gates) = installed.into_verifier_parts();
        Some(RegisteredVerifier {
            slot,
            salt,
            output,
            prefix,
            finish,
            br,
            ks,
            claims,
            source: super::CachedColumns { gates, ledger },
        })
    }
}

impl RegisteredVerifier {
    #[cfg(test)]
    pub(crate) fn assert_same_installation(&self, other: &Self) {
        assert_eq!(self.registration(), other.registration());
        assert_eq!(self.output, other.output);
        assert_eq!(self.prefix, other.prefix);
        let (a, b) = (&self.finish, &other.finish);
        assert_eq!(a.padded, b.padded);
        assert_eq!(a.cursor, b.cursor);
        assert_eq!(a.gates, b.gates);
        assert_eq!(a.aux, b.aux);
        assert_eq!(a.rotation, b.rotation);
        assert_eq!(a.switching, b.switching);
        assert_eq!(a.gate_c, b.gate_c);
        assert_eq!(self.br, other.br);
        assert_eq!(self.ks, other.ks);
        assert_eq!(self.claims, other.claims);
        let (a, b) = (&self.source.ledger, &other.source.ledger);
        assert_eq!(a.lin, b.lin);
        assert_eq!(a.constant, b.constant);
        assert_eq!(a.aux, b.aux);
        assert_eq!(a.gate, b.gate);
        assert_eq!(self.source.gates.len(), other.source.gates.len());
        for (a, b) in self.source.gates.iter().zip(&other.source.gates) {
            assert_eq!(a.offset, b.offset);
            assert_eq!(a.a.constant, b.a.constant);
            assert_eq!(a.a.terms, b.a.terms);
            assert_eq!(a.b.constant, b.b.constant);
            assert_eq!(a.b.terms, b.b.terms);
        }
    }

    /// The same slot and salt used to build the recorded prefix.
    pub fn registration(&self) -> (u64, crate::v13::Salt) {
        (self.slot, self.salt)
    }

    /// Verify one response to this installation. Each candidate starts
    /// from the original prefix with fresh scratch and oracle cursor.
    pub fn verify_response(
        &self,
        request: &crate::v13::native::RegisteredRequest<super::body::Fields>,
    ) -> Option<kernel::WhirReport> {
        kernel::verify_response(self, request.output.words(), &request.proof)
    }

    /// Check a bounded transfer against this exact installation. The
    /// caller supplies the output words and serialized Fields. For
    /// remote clients use InstalledService::submit_bytes to prepay.
    pub fn verify_bytes(&self, output: &[u64; 729], fields: &[u8]) -> Option<kernel::WhirReport> {
        kernel::verify_bytes(self, output, fields)
    }
}

impl kernel::StoredBody for RegisteredVerifier {
    fn registration(&self) -> (u64, crate::v13::Salt) {
        self.registration()
    }

    fn expected(&self) -> &[u64; 729] {
        self.output.words()
    }

    fn prior(&self) -> &[u8] {
        &self.prefix
    }

    fn check(&self, body: &super::body::Body) -> Option<kernel::WhirReport> {
        let column = || -> Option<Box<[Cell; 32768]>> {
            vec![[0; 4]; 32768].into_boxed_slice().try_into().ok()
        };
        let mut a = column()?;
        let mut g = column()?;
        let mut prior = Vec::new();
        prior
            .try_reserve_exact(self.prefix.len().checked_add(578)?)
            .ok()?;
        prior.extend_from_slice(&self.prefix);
        kernel::whir_respond(
            &Domain::Online(self.slot, self.salt).shake(),
            &super::Arithmetic,
            include_bytes!("../scalar.bin"),
            &FORK,
            prior,
            &self.finish,
            body,
            self.claims[0],
            self.claims[1],
            &self.br,
            &self.ks,
            &self.source,
            &mut a,
            &mut g,
        )
    }
}
