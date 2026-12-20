//! Registration tree order. The runtime provides ordered parallel maps.
//! Leaves consume the encoded rows before the first parent pass.

use super::body::Hash;
use super::merkle::{self, Prefix};
use super::row_access::{self, Layout, Rows};

/// Results must be in index order. Each row and leaf may reuse scratch
/// left by a previous index on that worker. A parent level has half as
/// many entries as its input and starts grouping at index zero.
pub(crate) trait Parallel<D, R, Z> {
    fn encode(&self, source: &R, shape: &Layout) -> Vec<Vec<Z>>;
    fn leaves(&self, prefix: &D, shape: &Layout, symbols: Vec<Vec<Z>>) -> Vec<Hash>;
    fn parents(&self, domain: &D, level: u8, layer: Vec<Hash>) -> Vec<Hash>;
}

fn reduce<D, R, Z, P: Parallel<D, R, Z>>(
    pool: &P,
    domain: &D,
    depth: u32,
    mut layer: Vec<Hash>,
) -> Hash {
    let mut height = 0;
    while height < depth {
        height += 1;
        layer = pool.parents(domain, height as u8, layer);
    }
    layer[0]
}

pub(crate) fn root<D: Prefix, T, R: Rows<T>, Z, P: Parallel<D, R, Z>>(
    pool: &P,
    domain: &D,
    context: &Hash,
    source: &R,
) -> Hash {
    let shape = row_access::layout(source);
    let prefix = merkle::seed(domain, &shape.tag, context);
    let encoded = pool.encode(source, &shape);
    let layer = pool.leaves(&prefix, &shape, encoded);
    reduce::<D, R, Z, P>(pool, domain, shape.depth, layer)
}

use super::accumulator::Word;
use super::commitments::{BoundKey, SessionRoots};
use super::row_access::{Blind, Borrows, Coefficients, Flags, Switch, Witness};
use super::{ForkOracle, commitments, groups, pbs, profile_contexts};

/// Produce the two reusable roots and bind them to the fixed group
/// schedule under the very same key-domain state.
pub(crate) fn key<'a, T: Word + 'a, Z, D: Prefix + ForkOracle, P>(
    pool: &P,
    domain: &D,
    blind: &'a [[Vec<T>; 2]],
    switch: &'a [[Vec<T>; 2]],
) -> Option<BoundKey>
where
    P: Parallel<D, Blind<'a, T>, Z> + Parallel<D, Switch<'a, T>, Z>,
{
    let (lift, plain) = profile_contexts();
    let left = root(pool, domain, &lift, &Blind(blind));
    let right = root(pool, domain, &plain, &Switch(switch));
    commitments::bind(domain, groups::Contexts { lift, plain }, left, right)
}

pub(crate) trait Wrapped {
    fn wrap(digest: Hash) -> Self;
}

/// Only the four slot-specific trees depend on the retained trace.
/// Their order matches the registration group inputs.
pub(crate) fn session<'a, T: Word + 'a, Z, D: Prefix, P, G: Wrapped>(
    pool: &P,
    domain: &D,
    trace: &'a pbs::Trace<T>,
) -> SessionRoots<G>
where
    P: Parallel<D, Witness<'a, T>, Z>
        + Parallel<D, Flags<'a, T>, Z>
        + Parallel<D, Coefficients<'a, T>, Z>
        + Parallel<D, Borrows<'a, T>, Z>,
{
    let (lift, plain) = profile_contexts();
    SessionRoots {
        witness: G::wrap(root(pool, domain, &lift, &Witness(trace))),
        flags: G::wrap(root(pool, domain, &lift, &Flags(trace))),
        coefficients: G::wrap(root(pool, domain, &plain, &Coefficients(trace))),
        borrows: G::wrap(root(pool, domain, &plain, &Borrows(trace))),
    }
}

use super::commitments::{Digest, Packet};
use super::{Domain, product, retained, xof};

/// Frame the key exactly once per service.
pub(crate) fn initialize<'a, T: Word + 'a, Z, D: xof::Sponge, P>(
    pool: &P,
    blind: &'a [[Vec<T>; 2]],
    switch: &'a [[Vec<T>; 2]],
) -> Option<BoundKey>
where
    P: Parallel<D, Blind<'a, T>, Z> + Parallel<D, Switch<'a, T>, Z>,
{
    let base = xof::framed::<D>(Domain::Key);
    key(pool, &base, blind, switch)
}

/// Use the same framed slot for the retained PBS trace's four roots
/// and for the group positions bound to those roots.
pub(crate) fn packet<T, Z, D: xof::Sponge, P, G: Wrapped + Digest, N: pbs::Plan<T>>(
    pool: &P,
    domain: Domain,
    bound: &BoundKey,
    plan: &N,
    blind: &[[Vec<T>; 2]],
    switch: &[[Vec<T>; 2]],
    inputs: &retained::Pair,
) -> Option<Packet<G>>
where
    T: Word + product::Word,
    for<'a> P: Parallel<D, Witness<'a, T>, Z>
        + Parallel<D, Flags<'a, T>, Z>
        + Parallel<D, Coefficients<'a, T>, Z>
        + Parallel<D, Borrows<'a, T>, Z>,
{
    let setup = xof::framed::<D>(domain);
    let (trace, _) = pbs::evaluate(plan, blind, switch, inputs.words(), true);
    let roots = session(pool, &setup, &trace);
    bound.packet(&setup, roots)
}

use super::control::{Client, Prepared};

/// The three owned parts of an installed service. Both arrays have the
/// same trusted width and only the client owns registration entropy.
pub(crate) struct Installation<R, V, G> {
    pub(crate) bound: BoundKey,
    pub(crate) prepared: Prepared<V>,
    pub(crate) client: Client<R, retained::Pair, Packet<G>>,
}

pub(crate) fn start<'a, T: Word + 'a, Z, D: xof::Sponge, P, R, V, G>(
    pool: &P,
    blind: &'a [[Vec<T>; 2]],
    switch: &'a [[Vec<T>; 2]],
    rng: R,
    count: usize,
    balance: u128,
    retries: Option<u64>,
) -> Option<Installation<R, V, G>>
where
    P: Parallel<D, Blind<'a, T>, Z> + Parallel<D, Switch<'a, T>, Z>,
{
    let prepared = Prepared::new(count, retries);
    let Some(bound) = initialize(pool, blind, switch) else {
        return None;
    };
    let client = Client::new(rng, count, balance);
    Some(Installation {
        bound,
        prepared,
        client,
    })
}
