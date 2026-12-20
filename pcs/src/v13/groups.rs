//! Fixed public group schedule for the registered profile. Each fresh binding
//! reads one 64-byte digest. The first sixteen rotation entries reuse the plan.

use super::{Binding, ForkOracle, Section, Tree, binding};

type Hash = [u8; 64];

pub(crate) struct Contexts {
    pub(crate) lift: Hash,
    pub(crate) plain: Hash,
}

enum Roots {
    Key(Hash, Hash),
    Job(Hash, Hash, Hash, Hash),
}

impl Roots {
    fn select(&self, tree: Tree) -> Option<Hash> {
        match (self, tree) {
            (Self::Key(blind, _), Tree::Blind) => Some(*blind),
            (Self::Key(_, switch), Tree::Switch) => Some(*switch),
            (Self::Job(witness, _, _, _), Tree::Witness) => Some(*witness),
            (Self::Job(_, flags, _, _), Tree::Flags) => Some(*flags),
            (Self::Job(_, _, coefficients, _), Tree::Coefficients) => Some(*coefficients),
            (Self::Job(_, _, _, borrows), Tree::Borrows) => Some(*borrows),
            _ => None,
        }
    }
}

pub(super) fn put(dest: &mut [u8], offset: usize, bytes: &[u8]) -> usize {
    let end = offset + bytes.len();
    dest[offset..end].copy_from_slice(bytes);
    end
}

fn frame<const N: usize, D: ForkOracle>(
    domain: &D,
    len: &[u8; 8],
    tag: &[u8],
    ctx: &Hash,
    root: &Hash,
    slot: &[u8; 4],
    count: &[u8; 4],
) -> Hash {
    let mut msg = [0u8; N];
    let i = put(&mut msg, 0, len);
    let i = put(&mut msg, i, tag);
    let i = put(&mut msg, i, ctx);
    let i = put(&mut msg, i, root);
    let i = put(&mut msg, i, slot);
    put(&mut msg, i, count);
    domain.read64(&msg)
}

fn member<D: ForkOracle>(
    domain: &D,
    contexts: &Contexts,
    roots: &Roots,
    section: &Section,
    index: u32,
) -> Option<Hash> {
    match binding(section, index) {
        Some(Binding::Lift(k, len, tag, slot, count)) => {
            let Some(root) = roots.select(k) else {
                return None;
            };
            Some(frame::<183, _>(
                domain,
                &len,
                &tag,
                &contexts.lift,
                &root,
                &slot,
                &count,
            ))
        }
        Some(Binding::Plain(k, len, tag, slot, count)) => {
            let Some(root) = roots.select(k) else {
                return None;
            };
            Some(frame::<179, _>(
                domain,
                &len,
                &tag,
                &contexts.plain,
                &root,
                &slot,
                &count,
            ))
        }
        None => None,
    }
}

fn fill<D: ForkOracle>(
    domain: &D,
    contexts: &Contexts,
    roots: &Roots,
    section: Section,
    cached: &[Hash],
    out: &mut [Hash],
) -> bool {
    let mut i = 0;
    while i < out.len() {
        out[i] = if i < cached.len() {
            cached[i]
        } else {
            let Some(hash) = member(domain, contexts, roots, &section, i as u32) else {
                return false;
            };
            hash
        };
        i += 1;
    }
    true
}

pub(crate) struct Key {
    pub(crate) blind: [Hash; 16],
    pub(crate) switch: [Hash; 13],
}

pub(crate) fn key<D: ForkOracle>(
    domain: &D,
    contexts: &Contexts,
    blind: Hash,
    switch: Hash,
) -> Option<Key> {
    let roots = Roots::Key(blind, switch);
    let mut blind = [[0u8; 64]; 16];
    if !fill(domain, contexts, &roots, Section::Blind, &[], &mut blind) {
        return None;
    }
    let mut switch = [[0u8; 64]; 13];
    if !fill(domain, contexts, &roots, Section::Switch, &[], &mut switch) {
        return None;
    }
    Some(Key { blind, switch })
}

pub(crate) struct Job {
    pub(crate) plan: [Hash; 23],
    pub(crate) rotation: [Hash; 18],
    pub(crate) switching: [Hash; 25],
}

pub(crate) fn job<D: ForkOracle>(
    domain: &D,
    contexts: &Contexts,
    witness: Hash,
    flags: Hash,
    coefficients: Hash,
    borrows: Hash,
) -> Option<Job> {
    let roots = Roots::Job(witness, flags, coefficients, borrows);
    let mut plan = [[0u8; 64]; 23];
    if !fill(domain, contexts, &roots, Section::Plan, &[], &mut plan) {
        return None;
    }
    let mut rotation = [[0u8; 64]; 18];
    if !fill(
        domain,
        contexts,
        &roots,
        Section::Rotation,
        &plan[0..16],
        &mut rotation,
    ) {
        return None;
    }
    let mut switching = [[0u8; 64]; 25];
    if !fill(
        domain,
        contexts,
        &roots,
        Section::Switching,
        &[],
        &mut switching,
    ) {
        return None;
    }
    Some(Job {
        plan,
        rotation,
        switching,
    })
}
