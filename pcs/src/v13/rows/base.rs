//! The four standalone WHB1 trees of the registered prover.
//! All private arrays belong to one proof and one saved PBS trace.

use super::{F, StageTrace, digest, encode};
use crate::v13::{
    Domain, Salt,
    body::{Descriptor, Hash},
    fold::{self, Auxiliary},
    gate::{ComparisonRoots, Comparisons, StageSamples},
    kernel,
    native::{ClaimedOutput, Packet},
    veil::ProofCoins,
};
use algebra::Field;
use rayon::prelude::*;
use sha3::{Shake256, digest::Update};

const DEPTH: usize = 15;
const LEAVES: usize = 1 << DEPTH;

/// A private codeword and its authentication nodes. Leaf indices follow the
/// bit-reversed transform order. Only open the queries selected by the proof.
pub struct OpeningTree<T, const HEIGHT: usize> {
    cells: Vec<T>,
    layers: Vec<Vec<Hash>>,
}

/// Four evaluations of one committed base row per leaf.
pub type BaseTree = OpeningTree<[u64; 4], DEPTH>;

/// The four mask lanes share a tree and a single authentication path.
pub type MaskTree = OpeningTree<[u64; 16], DEPTH>;

impl BaseTree {
    fn commit(domain: &Shake256, row: &Auxiliary) -> Self {
        let raw = row.iter().map(|&x| F::new(x)).collect();
        let symbols = encode(raw, DEPTH as u32, 4);
        let (tag, ctx, round) = kernel::base_header();
        let mut prefix = domain.clone();
        prefix.update(&tag);
        prefix.update(&ctx);
        prefix.update(&round);
        let (cells, leaves): (Vec<_>, Vec<_>) = symbols
            .par_chunks_exact(4)
            .enumerate()
            .map(|(i, xs)| {
                let block = std::array::from_fn(|j| xs[j].value());
                let bytes = kernel::base_leaf(i as u64, &block);
                (block, digest(prefix.clone(), bytes.as_flattened()).0)
            })
            .unzip();
        drop(symbols);
        Self::assemble(domain, cells, leaves)
    }
}

impl MaskTree {
    pub(in crate::v13) fn commit_mask(domain: &Shake256, mask: &[u64; 131072]) -> Self {
        let lanes: Vec<_> = (0..4usize)
            .into_par_iter()
            .map(|lane| {
                let row = mask.chunks_exact(4).map(|x| F::new(x[lane])).collect();
                encode(row, DEPTH as u32, 4)
            })
            .collect();
        let (tag, ctx) = kernel::mask_header();
        let mut prefix = domain.clone();
        prefix.update(&tag);
        prefix.update(&ctx);
        let (cells, leaves) = (0..LEAVES)
            .into_par_iter()
            .map(|i| {
                let block = std::array::from_fn(|j| lanes[j / 4][4 * i + j % 4].value());
                let bytes = kernel::mask_leaf(i as u64, &block);
                (block, digest(prefix.clone(), bytes.as_flattened()).0)
            })
            .unzip();
        drop(lanes);
        Self::assemble(domain, cells, leaves)
    }
}

/// A WHE1 opening carries W quartic symbols in increasing coset order.
pub type ExtensionTree<const W: usize, const H: usize> = OpeningTree<[[u64; 4]; W], H>;

impl<const W: usize, const H: usize> ExtensionTree<W, H> {
    pub(in crate::v13) fn symbols(&self) -> &[[[u64; 4]; W]] {
        &self.cells
    }

    pub(in crate::v13) fn response(&self, bits: usize, position: usize) -> Option<(u64, [u64; 4])> {
        fold::opening::response(&self.cells, bits, position)
    }

    pub(in crate::v13) fn commit_extension(domain: &Shake256, round: u8, row: &[[u64; 4]]) -> Self {
        let leaves = 1usize << H;
        // Evaluate over a base-field coset. The four transforms are
        // independent even though the input coefficients are quartic.
        let lanes: Vec<_> = (0..4usize)
            .into_par_iter()
            .map(|lane| {
                let raw = row.iter().map(|x| F::new(x[lane])).collect();
                encode(raw, H as u32, W)
            })
            .collect();
        let (tag, ctx, id) = kernel::extension_header(round);
        let mut prefix = domain.clone();
        prefix.update(&tag);
        prefix.update(&ctx);
        prefix.update(&id);
        let (cells, hashes) = (0..leaves)
            .into_par_iter()
            .map(|i| {
                let block =
                    std::array::from_fn(|j| std::array::from_fn(|l| lanes[l][W * i + j].value()));
                let (location, count) = kernel::leaf_words(i as u64, W as u64);
                let data = block.map(|x| kernel::extension_word(&x));
                let mut h = prefix.clone();
                h.update(&location);
                h.update(&count);
                let bytes = data.as_flattened().as_flattened();
                (block, digest(h, bytes).0)
            })
            .unzip();
        drop(lanes);
        Self::assemble(domain, cells, hashes)
    }
}

impl<T: Copy, const HEIGHT: usize> OpeningTree<T, HEIGHT> {
    pub(in crate::v13) fn assemble(domain: &Shake256, cells: Vec<T>, leaves: Vec<Hash>) -> Self {
        debug_assert_eq!(leaves.len(), 1 << HEIGHT);
        let mut layers = Vec::with_capacity(HEIGHT + 1);
        layers.push(leaves);
        for level in 1..=HEIGHT {
            let layer = layers[level - 1]
                .par_chunks_exact(2)
                .enumerate()
                .map(|(i, pair)| {
                    let (tag, index) = kernel::parent(level as u8, i as u32);
                    let mut h = domain.clone();
                    h.update(&tag);
                    h.update(&index);
                    h.update(&pair[0]);
                    digest(h, &pair[1]).0
                })
                .collect();
            layers.push(layer);
        }
        debug_assert_eq!(cells.len(), 1 << HEIGHT);
        Self { cells, layers }
    }

    /// The root digest before any per-row binding.
    pub fn root(&self) -> Hash {
        self.layers[HEIGHT][0]
    }

    /// Canonical symbols at a registered leaf index.
    pub fn block(&self, index: usize) -> Option<T> {
        self.cells.get(index).copied()
    }

    /// Select the published symbols and the corresponding sibling nodes.
    /// The private caller derives both lists from the same registered draws.
    pub(in crate::v13) fn opening(
        &self,
        indices: &Vec<usize>,
        schedule: &Vec<Vec<usize>>,
    ) -> (Vec<T>, Vec<Hash>) {
        (
            kernel::whir_gather(&self.cells, indices, Vec::new()),
            kernel::whir_nodes(&self.layers, schedule),
        )
    }

    /// Authentication node at a zero-based height above the leaves.
    pub fn node(&self, height: usize, index: usize) -> Option<Hash> {
        self.layers.get(height)?.get(index).copied()
    }
}

/// Private prover state retained for the later gate and WHIR rounds.
/// A fresh call samples all nine streams. No root or challenge is supplied
/// by the caller. The fourth tree uses the fixed initial template.
pub struct Prepared<'a> {
    coins: ProofCoins,
    trace: &'a StageTrace<'a>,
    rows: [Box<Auxiliary>; 3],
    trees: [BaseTree; 4],
    comparisons: Comparisons,
    slot: u64,
    salt: Salt,
}

impl<'a> StageTrace<'a> {
    /// Commit the four rows and prove both masked comparisons in the same
    /// online domain. Drop all private state on failure. Never reuse coins.
    pub fn prepare<R: rand::CryptoRng>(
        &'a self,
        slot: u64,
        salt: Salt,
        rng: &mut R,
    ) -> Option<Prepared<'a>> {
        let coins = ProofCoins::sample(rng)?;
        let aux = &coins.stages.veil.auxiliary;
        let domain = Domain::Online(slot, salt).shake();
        let upfront = BaseTree::commit(&domain, aux);
        let (mut rotation, mut switching) = self.multiplicities(&coins)?;
        fold::balance_lookup(aux, &mut rotation, true);
        fold::balance_lookup(aux, &mut switching, false);
        let mut gate: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().ok()?;
        if !fold::initial_gate_row(aux, &mut gate) {
            return None;
        }
        let rows = [rotation, switching, gate];
        let [br, ks, products] = rows.each_ref().map(|row| BaseTree::commit(&domain, row));
        let roots = ComparisonRoots {
            aux: upfront.root(),
            rotation: br.root(),
            switching: ks.root(),
        };
        let comparisons = Comparisons::prove(slot, salt, &roots, self, aux)?;
        Some(Prepared {
            coins,
            trace: self,
            rows,
            trees: [upfront, br, ks, products],
            comparisons,
            slot,
            salt,
        })
    }
}

impl<'a> Prepared<'a> {
    /// Registration to which every retained hash belongs.
    pub fn registration(&self) -> (u64, Salt) {
        (self.slot, self.salt)
    }

    /// Initial commitments in replay order.
    pub fn roots(&self) -> [Hash; 4] {
        self.trees.each_ref().map(BaseTree::root)
    }

    /// The registered setup always uses four singleton descriptors.
    pub fn descriptors(&self) -> [Descriptor; 4] {
        self.roots().map(|tree| Descriptor {
            tree,
            slot: 0,
            count: 1,
        })
    }

    /// Public branch messages, challenges and replay answers.
    pub fn comparisons(&self) -> &Comparisons {
        &self.comparisons
    }

    /// Sample both row-fold stages at the terminal points of this proof.
    /// Discard the whole job if the bounded scalar sampler fails.
    pub fn stages(&self) -> Option<StageSamples> {
        self.comparisons
            .stages(self.slot, self.salt, &self.coins.stages.veil)
    }

    /// Finish the registered replay prefix with the packet for this slot.
    /// All variable PBS fields come from the original saved evaluation.
    pub fn record(self, packet: &Packet) -> Option<Recorded<'a>> {
        let output = ClaimedOutput::new(self.trace.trace.output())?;
        let acc = std::array::from_fn(|i| {
            let (half, pos) = kernel::switch_position(i);
            self.trace.accumulator[half][pos].value()
        });
        let mut prior = packet.public_frames(self.trace.pair, &output, &acc)?;
        let stages = self.stages()?;
        let comparisons = self.comparisons.record.replies();
        let replies = stages.record.replies();
        let extra = crate::v13::replay::encoded_len(256 + comparisons.len() + replies.len())?;
        prior.try_reserve_exact(extra).ok()?;
        let prefix = kernel::append_record(prior, &self.roots(), comparisons, replies)?;
        Some(Recorded {
            prepared: self,
            stages,
            output,
            prefix,
            rotation: kernel::root_layout(&packet.rotation.map(|d| d.0)),
            switching: kernel::root_layout(&packet.switching.map(|d| d.0)),
        })
    }

    /// Private rows in the same order as the commitments.
    pub fn rows(&self) -> [&Auxiliary; 4] {
        [
            &self.coins.stages.veil.auxiliary,
            &self.rows[0],
            &self.rows[1],
            &self.rows[2],
        ]
    }

    /// Retained codewords for the registered opening queries.
    pub fn trees(&self) -> &[BaseTree; 4] {
        &self.trees
    }

    /// Private samples for this proof's remaining masks.
    pub fn coins(&self) -> &ProofCoins {
        &self.coins
    }

    /// The same saved rows used for the two GKR branches.
    pub fn trace(&self) -> &'a StageTrace<'a> {
        self.trace
    }
}

/// Private state through the registered public and replay frames.
/// Continue the gate and opening rounds with this same job.
pub struct Recorded<'a> {
    prepared: Prepared<'a>,
    stages: StageSamples,
    output: ClaimedOutput,
    prefix: Vec<u8>,
    rotation: ([usize; 18], usize),
    switching: ([usize; 25], usize),
}

impl<'a> Recorded<'a> {
    /// First source for each registered digest and the number of alias rows.
    pub(crate) fn rotation_sources(&self) -> &([usize; 18], usize) {
        &self.rotation
    }

    pub(crate) fn switching_sources(&self) -> &([usize; 25], usize) {
        &self.switching
    }

    /// The complete public prefix used before the gate fork.
    pub fn prefix(&self) -> &[u8] {
        &self.prefix
    }

    /// Canonical output computed by this evaluation.
    pub fn output(&self) -> &ClaimedOutput {
        &self.output
    }

    /// Initial commitments, comparison branches and private witness.
    pub fn prepared(&self) -> &Prepared<'a> {
        &self.prepared
    }

    /// The two final transcripts and challenge lists.
    pub fn stages(&self) -> &StageSamples {
        &self.stages
    }
}

fn installed_view(b: &crate::v13::gate::NativeBranch) -> fold::installed::Branch<'_> {
    fold::installed::Branch {
        evals: &b.registered.evals,
        sums: &b.registered.sums,
        dens: &b.registered.dens,
        invs: &b.registered.invs,
        layers: &b.layers,
    }
}

/// A recorded job and the gate products for its populated circuit.
/// The original four roots are retained separately on the replay tape.
pub struct Installed<'a> {
    recorded: Recorded<'a>,
    gates: Vec<fold::Gate>,
    row: Box<Auxiliary>,
    tree: BaseTree,
}

impl<'a> Recorded<'a> {
    /// Use the masked messages of this proof and the same auxiliary pads.
    /// Only the fourth commitment needs a new transform and tree.
    pub fn install(self) -> Option<Installed<'a>> {
        let job = &self.prepared;
        let gates = fold::installed::build(
            installed_view(&job.comparisons.rotation),
            installed_view(&job.comparisons.switching),
        )?;
        let mut row: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().ok()?;
        if !fold::gate_row(job.rows()[0], &gates, &mut row) {
            return None;
        }
        let tree = BaseTree::commit(&Domain::Online(job.slot, job.salt).shake(), &row);
        Some(Installed {
            recorded: self,
            gates,
            row,
            tree,
        })
    }
}

impl<'a> Installed<'a> {
    /// Move the checked output and the original prior frames into the wire
    /// request. The retained witness and private tapes are dropped here.
    pub(in crate::v13) fn into_public(self) -> (ClaimedOutput, Vec<u8>) {
        (self.recorded.output, self.recorded.prefix)
    }

    pub(in crate::v13) fn into_verifier_parts(self) -> (ClaimedOutput, Vec<u8>, Vec<fold::Gate>) {
        (self.recorded.output, self.recorded.prefix, self.gates)
    }

    /// The original record, including the initial fourth tree.
    pub fn recorded(&self) -> &Recorded<'a> {
        &self.recorded
    }

    /// Multiplication gates in registered order, including the final pad copies.
    pub fn gates(&self) -> &[fold::Gate] {
        &self.gates
    }

    /// Committed rows for the gate proof and the subsequent openings.
    pub fn rows(&self) -> [&Auxiliary; 4] {
        let [a, b, d, _] = self.recorded.prepared.rows();
        [a, b, d, &self.row]
    }

    /// The codewords corresponding to these rows.
    pub fn trees(&self) -> [&BaseTree; 4] {
        let [a, b, d, _] = self.recorded.prepared.trees();
        [a, b, d, &self.tree]
    }

    /// Singleton descriptors for the response wire, in row order.
    pub fn descriptors(&self) -> [Descriptor; 4] {
        self.trees().map(|tree| Descriptor {
            tree: tree.root(),
            slot: 0,
            count: 1,
        })
    }

    pub(crate) fn ledger_angles(&self) -> [usize; 728] {
        kernel::ledger_angles(self.recorded.prepared.trace.pair.words())
    }

    /// Parent fields to append to the recorded prior before the gate fork.
    pub fn finish(&self) -> crate::v13::gate::ForkFinish {
        kernel::registered_finish(&self.recorded.prepared.roots(), self.tree.root())
    }
}

#[cfg(test)]
mod tests;
