//! Publish only the registered WHIR openings. The algebraic rounds
//! keep the full ordered draws. Only the opening paths remove repeats.
use super::{body, retained_tree::Tree, whir_path, whir_unique};

fn schedule<const N: usize>(ordered: &[usize; N], depth: usize) -> (Vec<usize>, Vec<Vec<usize>>) {
    let indices = whir_unique(ordered);
    let plan = whir_path(indices.clone(), depth);
    (indices, plan)
}

pub(crate) fn extension<const W: usize, const N: usize>(
    tree: &Tree<[[u64; 4]; W]>,
    ordered: &[usize; N],
    depth: usize,
) -> body::Opening<W> {
    let (indices, plan) = schedule(ordered, depth);
    let (blocks, path) = tree.opening(&indices, &plan);
    body::Opening { blocks, path }
}

/// The four installed rows and the mask share one draw and path plan.
pub(crate) fn base(
    aux: &Tree<[u64; 4]>,
    rotation: &Tree<[u64; 4]>,
    switching: &Tree<[u64; 4]>,
    installed: &Tree<[u64; 4]>,
    mask: &Tree<[u64; 16]>,
    ordered: &[usize; 106],
) -> body::Base {
    let (indices, plan) = schedule(ordered, 15);
    let (a, pa) = aux.opening(&indices, &plan);
    let (b, pb) = rotation.opening(&indices, &plan);
    let (c, pc) = switching.opening(&indices, &plan);
    let (d, pd) = installed.opening(&indices, &plan);
    let (masks, mask_path) = mask.opening(&indices, &plan);
    let mut paths = Vec::with_capacity(4);
    paths.push(pa);
    paths.push(pb);
    paths.push(pc);
    paths.push(pd);
    body::Base {
        rows: [a, b, c, d],
        masks,
        paths,
        mask_path,
    }
}
