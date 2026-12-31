//! Non-hiding projected-code openings for the two native BatchFold layouts.
//!
//! The parent verifier still supplies the matrix claims, layouts and expected
//! roots. The two source roles use projected commitments from preprocessing
//! onward. No WHIR proof is carried or verified by this backend.
use super::super::Parameters as Geometry;
use super::*;
use crate::projected::joint::{Authentication, Claim, Code, Group};
use crate::utils::{
    hash::{Digest512, Shake256Hash as H},
    merkle_tree::MerkleTree,
};
use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
use num_traits::Zero;
use std::{marker::PhantomData, sync::Arc};

/// Both benchmark backends use the same lift-codeword-cache feature.
pub const CACHE_LIFTED_ROWS: bool = cfg!(feature = "lift-codeword-cache");

type Root = Commitment<Digest512>;
type Source = State<F, E, H>;
type Stage = DeferredStageClaim<F>;
type Queries = Vec<Vec<Vec<MatrixPair<F>>>>;
type Values = Vec<Vec<Vec<Vec<F>>>>;

/// Trusted geometry and projection weights for one of the four PBS roles.
#[derive(Clone)]
pub struct Parameters {
    geometry: Geometry<F, E>,
    code: Arc<Code>,
    context: Digest512,
    role: usize,
}

/// The directory follows caller table order. Every slot of every shared
/// tree must be represented exactly once before any opening is accepted.
#[derive(Clone, Serialize, Deserialize)]
struct Directory {
    trees: Vec<Digest512>,
    slots: Vec<u32>,
    sizes: Vec<u32>,
}

/// Physical claims, BatchFold sumcheck and one joint projected opening.
#[derive(Clone, Serialize, Deserialize)]
pub struct Proof {
    directory: Directory,
    physical: Values,
    rounds: Vec<[E; 2]>,
    targets: Vec<E>,
    authentication: Authentication,
}

fn digest(domain: &[u8], parts: &[&[u8]]) -> Digest512 {
    let mut h = H::new();
    h.update_hash_value(domain);
    for part in parts {
        h.update_hash_value(part);
    }
    h.output_reset()
}

// Bind all table boundaries, including the widths of preceding tables. A
// commitment to a column vector alone would not specify its partition.
fn group_digest(context: Digest512, tree: Digest512, counts: &[usize]) -> Digest512 {
    let mut shape = Vec::with_capacity(8 + 8 * counts.len());
    shape.extend_from_slice(&(counts.len() as u64).to_le_bytes());
    for &count in counts {
        shape.extend_from_slice(&(count as u64).to_le_bytes());
    }
    digest(
        b"hayate/prs/tree/v1",
        &[context.as_ref(), tree.as_ref(), &shape],
    )
}

fn slot_digest(group: Digest512, slot: u32) -> Digest512 {
    digest(
        b"hayate/prs/slot/v1",
        &[group.as_ref(), &slot.to_le_bytes()],
    )
}

impl Directory {
    fn resolve(
        &self,
        context: Digest512,
        roots: &[&Root],
        counts: &[usize],
    ) -> Result<Vec<Group>, Error> {
        if self.trees.len() != roots.len() || roots.len() != counts.len() {
            return Err(Error("projected directory length"));
        }
        let indices = whir::resolve_lift_groups(&self.trees, &self.slots, &self.sizes)?;
        let mut offsets = vec![0usize];
        for &n in counts {
            let last = offsets[offsets.len() - 1];
            offsets.push(last.checked_add(n).ok_or(Error("projected row count"))?);
        }
        indices
            .into_iter()
            .map(|(root, tables)| {
                let widths: Vec<_> = tables.iter().map(|&i| counts[i]).collect();
                let bound = group_digest(context, root, &widths);
                let mut rows = Vec::new();
                for (slot, &table) in tables.iter().enumerate() {
                    if slot_digest(bound, slot as u32) != roots[table].root {
                        return Err(Error("wrong projected group, shape or slot"));
                    }
                    rows.extend(offsets[table]..offsets[table + 1]);
                }
                Ok(Group { root, rows })
            })
            .collect()
    }
}

impl Parameters {
    pub(crate) fn new(
        geometry: Geometry<F, E>,
        code: Arc<Code>,
        profile: Digest512,
        role: usize,
    ) -> Result<Self, &'static str> {
        if role % 2 == 0
            && (geometry.batchfold.is_none()
                || code.k() != 1usize << geometry.whir().num_vars
                || geometry.zk_blinding
                || code.n() != 4 * code.k())
        {
            return Err("projected source geometry mismatch");
        }
        let context = digest(
            b"hayate/prs/matrix/v1",
            &[
                profile.as_ref(),
                code.tag().as_ref(),
                &(role as u64).to_le_bytes(),
            ],
        );
        Ok(Self {
            geometry,
            code,
            context,
            role,
        })
    }

    fn commit_tables(
        &self,
        tables: Vec<PackedTable<F>>,
        layouts: Option<&[LiftRowLayout]>,
    ) -> Result<(Vec<Root>, Vec<Source>), Error> {
        if self.role % 2 != 0 {
            return Err(Error("unexpected projected helper commitment"));
        }
        if tables.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        if layouts.is_some_and(|l| l.len() != tables.len()) {
            return Err(Error("projected layout count"));
        }
        let n = u32::try_from(tables.len()).map_err(|_| Error("projected group size"))?;
        let k = self.code.k();
        let g = &self.geometry;
        let max = g.lift_parameters().map_or(1, |p| p.num_rows);
        let prepared = tables
            .into_par_iter()
            .enumerate()
            .map(|(idx, mut table)| {
                table
                    .validate()
                    .map_err(|_| Error("invalid projected source table"))?;
                if table.width() != g.width || table.num_vars() != g.logical_vars {
                    return Err(Error("projected source dimensions"));
                }
                table.canonicalize_in_place();
                if let (Some(lp), Some(layouts)) = (g.lift_parameters(), layouts) {
                    let layout = &layouts[idx];
                    if layout.logical_rows() != lp.num_rows {
                        return Err(Error("projected layout logical rows"));
                    }
                    prepare_lift_input(
                        table,
                        layout,
                        1usize << g.logical_vars,
                        g.width,
                        k,
                        &lift_zero_row,
                        &lift_equal_rows,
                    )
                    .map_err(LiftExtractError::error)
                } else {
                    let evals = table.values().to_vec();
                    Ok((table, evals))
                }
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let mut counts = Vec::with_capacity(prepared.len());
        let mut rows = Vec::new();
        for (_, data) in &prepared {
            if data.is_empty() || data.len() % k != 0 || data.len() / k > max {
                return Err(Error("invalid projected physical row count"));
            }
            counts.push(data.len() / k);
            rows.extend(data.chunks_exact(k));
        }
        let cache = g.lift_parameters().is_none() || CACHE_LIFTED_ROWS;
        let (tree, words) = self.code.commit(&rows, cache);
        let bound = group_digest(self.context, tree.root, &counts);
        let mut words = words.into_iter();
        let mut roots = Vec::with_capacity(prepared.len());
        let mut states = Vec::with_capacity(prepared.len());
        for (slot, ((table, evals), count)) in prepared.into_iter().zip(counts).enumerate() {
            let group_index = slot as u32;
            let bound_root = slot_digest(bound, group_index);
            let context = self.context;
            let inner = if g.lift_parameters().is_some() {
                InnerState::Lifted(whir::LiftState {
                    phys_rows: count,
                    evals,
                    evals_u8: Vec::new(),
                    row_codewords: words.by_ref().take(count).collect(),
                    tree: tree.clone(),
                    group_index,
                    group_size: n,
                    bound_root,
                    context,
                    zk_tails: Vec::new(),
                    _ext: PhantomData,
                })
            } else {
                InnerState::Plain(whir::State {
                    evals,
                    codeword: words.next().ok_or(Error("missing projected row"))?,
                    tree: tree.clone(),
                    group_index,
                    group_size: n,
                    bound_root,
                    context,
                })
            };
            roots.push(Commitment { root: bound_root });
            states.push(State {
                table,
                inner,
                context,
            });
        }
        Ok((roots, states))
    }
}

struct Pending<'a> {
    queries: Queries,
    values: Values,
    layouts: Option<std::borrow::Cow<'a, [LiftRowLayout]>>,
    explicit: bool,
    counts: Vec<usize>,
    child: Transcript<E>,
}

impl Parameters {
    fn begin<'a>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Root],
        stages: &[Stage],
        supplied: Option<&'a [LiftRowLayout]>,
    ) -> Result<Pending<'a>, Error> {
        if !parent.is_classical() || roots.is_empty() || stages.is_empty() || self.role % 2 != 0 {
            return Err(Error("invalid projected BatchFold input"));
        }
        let g = &self.geometry;
        let queries = g.canonical_stage_queries(stages)?;
        for stage in stages {
            stage_positions(&stage.table_indices, roots.len())
                .ok_or(Error("projected deferred duplicate or invalid index"))?;
        }
        let values = deferred::registered_values(stages, &queries, g.width)?;
        let layouts = match &g.inner {
            InnerParams::Plain(_) => {
                if supplied.is_some() {
                    return Err(Error("unexpected switching layout"));
                }
                None
            }
            InnerParams::Lifted(lp) => Some(deferred_lift_layouts(
                supplied,
                roots.len(),
                lp.num_rows,
                &queries,
                g.width,
            )?),
        };
        let counts = match &layouts {
            Some(l) => l.iter().map(|l| l.phys_rows).collect(),
            None => vec![1; roots.len()],
        };
        let tree_ids = roots.iter().map(|root| root.root).collect::<Vec<_>>();
        let child = g.begin_deferred_transcript::<H>(
            parent,
            &tree_ids,
            &deferred::index_sets(stages),
            &queries,
            &values,
            self.context,
        );
        Ok(Pending {
            queries,
            values,
            layouts,
            explicit: supplied.is_some(),
            counts,
            child,
        })
    }

    fn weights(&self, queries: &Queries, stages: &[Stage], gamma: E) -> Result<Vec<Vec<E>>, Error> {
        let g = &self.geometry;
        let low = g.logical_vars - g.lift_parameters().map_or(0, |lp| lp.lift_vars);
        queries
            .par_iter()
            .zip(stages)
            .map(|(queries, stage)| {
                let refs: Vec<_> = queries.iter().map(|q| &q[..low]).collect();
                let zero = vec![vec![F::zero(); g.width]; refs.len()];
                let mut w = g
                    .build_batched_weights_for(low, g.whir().num_vars, &refs, &zero, gamma)
                    .0;
                if let Some(n) = stage.ntt_poly_size {
                    apply_ntt_transpose_to_weights::<F, E>(n, &mut w)?;
                }
                Ok(w)
            })
            .collect()
    }
}

fn seed(child: &mut Transcript<E>, directory: &Directory, point: &[E], targets: &[E]) -> [u8; 64] {
    child.append_message(
        b"hayate/prs/batchfold/claims/v1",
        &(directory, point, targets),
    );
    let mut seed = [0; 64];
    child.get_challenge_bytes(b"hayate/prs/batchfold/seed/v1", &mut seed);
    seed
}

fn finish(
    parent: &mut Transcript<F>,
    child: &mut Transcript<E>,
    end: Digest512,
) -> Result<(), Error> {
    child.append_message(b"hayate/prs/batchfold/result/v1", &end);
    parent
        .finish_classical_child(child)
        .map_err(|_| Error("projected child transcript"))
}

impl Parameters {
    fn prove_deferred(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Root],
        states: &[&Source],
        stages: &[Stage],
        supplied: Option<&[LiftRowLayout]>,
    ) -> Result<Proof, Error> {
        let Pending {
            queries,
            values,
            layouts,
            explicit,
            counts,
            mut child,
        } = self.begin(parent, roots, stages, supplied)?;
        if states.len() != roots.len() {
            return Err(Error("projected source count"));
        }
        let mut directory = Directory {
            trees: vec![],
            slots: vec![],
            sizes: vec![],
        };
        let mut plain = Vec::new();
        let mut lift = Vec::new();
        let mut rows = Vec::new();
        let mut words = Vec::new();
        let mut trees: Vec<&MerkleTree<H>> = Vec::new();
        for ((state, root), &count) in states.iter().zip(roots).zip(&counts) {
            if state.context != self.context {
                return Err(Error("projected source context"));
            }
            let (bound, tree, slot, size) = match &state.inner {
                InnerState::Plain(st) if layouts.is_none() => {
                    plain.push(st);
                    rows.push(st.evals.as_slice());
                    words.push(st.codeword.as_slice());
                    (
                        st.bound_root,
                        st.tree.as_ref(),
                        st.group_index,
                        st.group_size,
                    )
                }
                InnerState::Lifted(st) if layouts.is_some() && st.phys_rows == count => {
                    let cached = if CACHE_LIFTED_ROWS { count } else { 0 };
                    if st.evals.len() != count * self.code.k() || st.row_codewords.len() != cached {
                        return Err(Error("missing projected rows"));
                    }
                    lift.push(st);
                    rows.extend(st.evals.chunks_exact(self.code.k()));
                    words.extend(st.row_codewords.iter().map(Vec::as_slice));
                    (
                        st.bound_root,
                        st.tree.as_ref(),
                        st.group_index,
                        st.group_size,
                    )
                }
                _ => return Err(Error("projected source layout mismatch")),
            };
            if bound != root.root {
                return Err(Error("projected commitment mismatch"));
            }
            if !directory.trees.contains(&tree.root) {
                trees.push(tree);
            }
            directory.trees.push(tree.root);
            directory.slots.push(slot);
            directory.sizes.push(size);
        }

        let groups = directory.resolve(self.context, roots, &counts)?;
        let g = &self.geometry;
        let (physical, rounds, point, eq, targets) = match (&g.inner, layouts) {
            (InnerParams::Plain(p), None) => {
                let gamma = deferred::plain_gamma(&mut child, stages);
                let weights = self.weights(&queries, stages, gamma)?;
                let r = reduce_plain(
                    p, &mut child, &plain, stages, &values, weights, gamma, g.width,
                )?;
                (Vec::new(), r.rounds, r.point, r.eq, r.openings)
            }
            (InnerParams::Lifted(lp), Some(layouts)) => {
                let physical =
                    g.physical_evaluations(lp, states, &lift, stages, &layouts, &queries, &values)?;
                let gamma = deferred::lift_gamma(&mut child, stages, explicit, &layouts, &physical);
                let weights = self.weights(&queries, stages, gamma)?;
                let r = reduce_lift(
                    lp, &mut child, &lift, stages, &layouts, &physical, weights, g.width, gamma,
                )?;
                (physical, r.rounds, r.point, r.eq, r.openings.concat())
            }
            _ => return Err(Error("projected prover layout")),
        };

        let seed = seed(&mut child, &directory, &point, &targets);
        let claim = Claim {
            seed: &seed,
            groups: &groups,
            point: &point,
            targets: &targets,
        };
        let (authentication, end) = self.code.prove(&claim, eq, &rows, &words, &trees);
        finish(parent, &mut child, end)?;
        Ok(Proof {
            directory,
            physical,
            rounds,
            targets,
            authentication,
        })
    }
}

impl Parameters {
    fn verify_deferred(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Root],
        stages: &[Stage],
        supplied: Option<&[LiftRowLayout]>,
        proof: &Proof,
    ) -> Result<(), Error> {
        let Pending {
            queries,
            values,
            layouts,
            explicit,
            counts,
            mut child,
        } = self.begin(parent, roots, stages, supplied)?;
        let g = &self.geometry;
        let vars = g.whir().num_vars;
        let total = counts
            .iter()
            .try_fold(0usize, |n, &count| n.checked_add(count));
        if proof.rounds.len() != vars || Some(proof.targets.len()) != total {
            return Err(Error("projected BatchFold dimensions"));
        }
        let groups = proof.directory.resolve(self.context, roots, &counts)?;
        let (gamma, support, sum, low) = match (&g.inner, &layouts) {
            (InnerParams::Plain(_), None) => {
                if !proof.physical.is_empty() {
                    return Err(Error("unexpected switching row claims"));
                }
                let gamma = deferred::plain_gamma(&mut child, stages);
                let rho = child.get_challenge(b"WHIR plain sparse BatchFold table v1");
                let (support, sum) = plain_statement(stages, &values, gamma, rho, g.width);
                (gamma, support, sum, g.logical_vars)
            }
            (InnerParams::Lifted(lp), Some(layouts)) => {
                let low = g.logical_vars - lp.lift_vars;
                let physical = deferred::physical_rows(
                    stages,
                    layouts,
                    &proof.physical,
                    g.width,
                    low,
                    lp.lift_vars,
                    &queries,
                    &values,
                )?;
                let gamma = deferred::lift_gamma(&mut child, stages, explicit, layouts, &physical);
                let rho = child.get_challenge(b"LiftWHIR sparse BatchFold row v1");
                let (support, sum) = statement(stages, layouts, &physical, g.width, gamma, rho);
                (gamma, support, sum, low)
            }
            _ => return Err(Error("projected verifier layout")),
        };
        let (point, sum) = verify_point(&mut child, sum, &proof.rounds);
        let weights = sparse_weights(g, stages, &queries, gamma, &point, low, vars)?;
        let terminal = if layouts.is_some() {
            let mut start = 0;
            let opened: Vec<_> = counts
                .iter()
                .map(|&n| {
                    let slice = proof.targets[start..start + n].to_vec();
                    start += n;
                    slice
                })
                .collect();
            sparse_terminal(&support, &weights, true, &opened, &[])
        } else {
            sparse_terminal(&support, &weights, false, &[], &proof.targets)
        };
        if terminal != sum {
            return Err(Error("projected BatchFold terminal equation"));
        }
        let seed = seed(&mut child, &proof.directory, &point, &proof.targets);
        let claim = Claim {
            seed: &seed,
            groups: &groups,
            point: &point,
            targets: &proof.targets,
        };
        let end = self
            .code
            .verify(&claim, &proof.authentication)
            .ok_or(Error("projected authentication"))?;
        finish(parent, &mut child, end)
    }
}

fn single_stage(count: usize, queries: &[Vec<MatrixPair<F>>], values: &[Vec<Vec<F>>]) -> Stage {
    Stage {
        table_indices: (0..count).collect(),
        queries: queries.to_vec(),
        values_per_table: values.to_vec(),
        ntt_poly_size: None,
    }
}

impl CanonicalPcs<F, H> for Parameters {
    type State = Source;
    type SingleProof = Proof;
    type BatchProof = Proof;
    type MultiRootProof = Proof;
    type Error = Error;

    const LINEAR_DOMAIN: &'static [u8] = b"hayate/prs/linear/v1";
    const ACCUMULATOR_DOMAIN: &'static [u8] = b"hayate/prs/accumulator/v1";
    const NTT_DOMAIN: &'static [u8] = b"hayate/prs/ntt/v1";
    const RELATION_DOMAIN: &'static [u8] = b"hayate/prs/relation/v1";
    const REGISTRY_DOMAIN: &'static [u8] = b"hayate/prs/registry/v1";
    const CLAIM_DOMAIN: &'static [u8] = b"hayate/prs/claim/v1";
    const SEAL_DOMAIN: &'static [u8] = b"hayate/prs/seal/v1";

    fn num_vars(&self) -> usize {
        self.geometry.logical_vars
    }
    fn width(&self) -> usize {
        self.geometry.width
    }
    fn context(&self) -> Result<Digest512, Error> {
        Ok(self.context)
    }
    fn has_batchfold(&self) -> bool {
        self.role % 2 == 0
    }
    fn lift_logical_rows(&self) -> Option<usize> {
        self.geometry.lift_parameters().map(|lp| lp.num_rows)
    }
    fn lift_row_len(&self) -> Option<usize> {
        self.geometry
            .lift_parameters()
            .map(|lp| 1 << lp.inner.num_vars)
    }
    fn table(state: &Source) -> &PackedTable<F> {
        &state.table
    }

    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        _rng: &mut R,
    ) -> Result<(Root, Source), Error> {
        let (mut roots, mut states) = self.commit_tables(vec![table.clone()], None)?;
        Ok((roots.remove(0), states.remove(0)))
    }
    fn commit_group<R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        _rng: &mut R,
    ) -> Result<(Vec<Root>, Vec<Source>), Error> {
        self.commit_tables(tables.to_vec(), None)
    }
    fn commit_group_with_layouts<R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        layouts: &[LiftRowLayout],
        _rng: &mut R,
    ) -> Result<(Vec<Root>, Vec<Source>), Error> {
        self.commit_tables(tables.to_vec(), Some(layouts))
    }
    fn commit_group_with_layouts_owned<R: Rng + CryptoRng>(
        &self,
        tables: Vec<PackedTable<F>>,
        layouts: &[LiftRowLayout],
        _rng: &mut R,
    ) -> Result<(Vec<Root>, Vec<Source>), Error> {
        self.commit_tables(tables, Some(layouts))
    }

    fn release_tables_for_batchfold_open(
        &self,
        states: &mut [Source],
        _: Option<&[LiftRowLayout]>,
    ) {
        states.par_iter_mut().for_each(|s| {
            s.table = PackedTable::new(0, 1, vec![F::zero()]).expect("empty placeholder");
        });
    }

    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Root,
        state: &Source,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Proof, Error> {
        self.open_many(t, root, state, &[query.to_vec()], &[value.to_vec()])
    }
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Root,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Proof,
    ) -> Result<(), Error> {
        self.verify_many(t, root, &[query.to_vec()], &[value.to_vec()], proof)
    }
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Root,
        state: &Source,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Proof, Error> {
        self.open_multi_root(t, &[root], &[state], queries, &[values.to_vec()])
    }
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Root,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Proof,
    ) -> Result<(), Error> {
        self.verify_multi_root(t, &[root], queries, &[values.to_vec()], proof)
    }
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Root],
        states: &[&Source],
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<Vec<F>>],
    ) -> Result<Proof, Error> {
        self.prove_deferred(
            t,
            roots,
            states,
            &[single_stage(roots.len(), queries, values)],
            None,
        )
    }
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Root],
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<Vec<F>>],
        proof: &Proof,
    ) -> Result<(), Error> {
        self.verify_deferred(
            t,
            roots,
            &[single_stage(roots.len(), queries, values)],
            None,
            proof,
        )
    }
    fn open_deferred_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Root],
        states: &[&Source],
        stages: &[Stage],
    ) -> Result<Proof, Error> {
        self.prove_deferred(t, roots, states, stages, None)
    }
    fn open_deferred_multi_root_with_layouts(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Root],
        states: &[&Source],
        stages: &[Stage],
        layouts: &[LiftRowLayout],
    ) -> Result<Proof, Error> {
        self.prove_deferred(t, roots, states, stages, Some(layouts))
    }
    fn deferred_witness_group(
        &self,
        proof: &Proof,
        early: usize,
        keys: usize,
        late: usize,
    ) -> bool {
        let d = &proof.directory;
        witness_group(&d.trees, &d.slots, &d.sizes, early, keys, late)
    }
    fn verify_deferred_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Root],
        stages: &[Stage],
        proof: &Proof,
    ) -> Result<(), Error> {
        self.verify_deferred(t, roots, stages, None, proof)
    }
    fn verify_deferred_multi_root_with_layouts(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Root],
        stages: &[Stage],
        layouts: &[LiftRowLayout],
        proof: &Proof,
    ) -> Result<(), Error> {
        self.verify_deferred(t, roots, stages, Some(layouts), proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn switching_roundtrip_checks_all_slots_and_table_counts() {
        let mut geometry = Geometry::<F, E>::new(8, 8, 4, 254).unwrap();
        geometry.enable_any_batchfold().unwrap();
        geometry.enable_unit_columns().unwrap();
        let code = Arc::new(Code::fixture(false));
        let params = Parameters::new(geometry, code, Digest512([55; 64]), 2).unwrap();
        let mut rng = StdRng::seed_from_u64(919);
        let tables = (0..3)
            .map(|_| {
                PackedTable::new(8, 8, (0..2048).map(|_| F::random(&mut rng)).collect()).unwrap()
            })
            .collect::<Vec<_>>();
        let q: Vec<_> = (0..8)
            .map(|_| {
                let mut matrix =
                    || Matrix::new(8, (0..64).map(|_| F::random(&mut rng)).collect()).unwrap();
                MatrixPair {
                    zero: matrix(),
                    one: matrix(),
                }
            })
            .collect();
        let known = tables
            .iter()
            .map(|t| vec![t.evaluate(&q).unwrap()])
            .collect();
        let stages = vec![Stage {
            table_indices: vec![0, 1, 2],
            queries: vec![q],
            values_per_table: known,
            ntt_poly_size: None,
        }];
        let (wroots, ws) = params
            .commit_group(&[tables[0].clone(), tables[2].clone()], &mut rng)
            .unwrap();
        let (key, ks) = params.commit(&tables[1], &mut rng).unwrap();
        let roots = [&wroots[0], &key, &wroots[1]];
        let states = [&ws[0], &ks, &ws[1]];
        let fresh = || Transcript::<F>::new_classical_atomic_columns(&[43; 64]);
        let mut parent = fresh();
        let proof = params
            .open_deferred_multi_root(&mut parent, &roots, &states, &stages)
            .unwrap();
        let mut verifier = fresh();
        params
            .verify_deferred_multi_root(&mut verifier, &roots, &stages, &proof)
            .unwrap();
        let next: F = parent.get_challenge(b"after opening");
        assert_eq!(next, verifier.get_challenge(b"after opening"));
        assert!(params.deferred_witness_group(&proof, 1, 1, 1));
        assert!(!params.deferred_witness_group(&proof, 2, 1, 0));
        assert!(
            params
                .verify_deferred_multi_root(
                    &mut fresh(),
                    &[roots[0], roots[2], roots[1]],
                    &stages,
                    &proof
                )
                .is_err()
        );
        let mut wrong = stages.clone();
        wrong[0].values_per_table[0][0][0] += F::new(1);
        assert!(
            params
                .verify_deferred_multi_root(&mut fresh(), &roots, &wrong, &proof)
                .is_err()
        );
        for case in 0..10 {
            let mut bad = proof.clone();
            match case {
                0 => bad.directory.slots[0] = 1,
                1 => bad.directory.sizes[0] = u32::MAX,
                2 => bad.directory.trees[1].0[0] ^= 1,
                3 => bad.directory.slots.swap(0, 2),
                4 => bad.targets[1] += E::from_base(F::new(1)),
                5 => {
                    bad.targets.pop();
                }
                6 => bad.physical.push(vec![]),
                7 => bad.rounds[0][1] += E::from_base(F::new(1)),
                8 => bad.rounds.clear(),
                _ => bad.directory.trees.clear(),
            }
            assert!(
                params
                    .verify_deferred_multi_root(&mut fresh(), &roots, &stages, &bad)
                    .is_err(),
                "accepted edit {case}"
            );
        }
    }

    #[test]
    fn slot_binds_entire_row_partition() {
        let context = Digest512([3; 64]);
        let root = Digest512([4; 64]);
        let d = Directory {
            trees: vec![root; 3],
            slots: vec![0, 1, 2],
            sizes: vec![3; 3],
        };
        let digest = group_digest(context, root, &[2, 1, 3]);
        let roots: Vec<_> = (0..3)
            .map(|i| Commitment {
                root: slot_digest(digest, i),
            })
            .collect();
        let refs = roots.iter().collect::<Vec<_>>();
        assert_eq!(
            d.resolve(context, &refs, &[2, 1, 3]).unwrap()[0].rows,
            (0..6).collect::<Vec<_>>()
        );
        assert!(d.resolve(context, &refs, &[1, 2, 3]).is_err());
        assert!(d.resolve(root, &refs, &[2, 1, 3]).is_err());
    }
}
