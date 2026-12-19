//! Start the registered gate proof using only data held by the installed job.
use super::{Cell, Domain, FORK, SEGMENT_BYTES, fold, kernel};
use crate::v13::rows::Installed;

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

impl<'a> Installed<'a> {
    /// Start the gate fork at cursor zero and sample the linear coefficient.
    /// Form the first claim on the populated fourth row. The replay
    /// prefix remains available for the final proof.
    pub fn begin_gate(self) -> Option<GateStart<'a>> {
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
