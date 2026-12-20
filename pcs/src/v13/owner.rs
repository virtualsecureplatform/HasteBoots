//! Concrete storage for the registered client and the retained verifier.
//! The two mutable projections below are the only borrows used by the
//! measured device. A remote operation can update the client. Preparation
//! can update the cache. Neither operation can replace the public key.
use super::{
    commitments::{BoundKey, Packet},
    control::{Client, Entropy, Prepared},
    device::Storage,
    resources::CappedResources,
    retained::{Pair, Registry},
    tree_fold::Installation,
};

/// Single-key service. Reserve the full submission price before verification.
/// The first out-of-range or unaffordable operation closes the interaction.
pub struct Service<B, R, P, D> {
    pub(crate) backend: B,
    pub(crate) client: Client<R, P, D>,
}

/// Canonical inputs and the concrete group schedule for one public key.
pub struct Registered<T> {
    pub(crate) tables: T,
    pub(crate) bound: BoundKey,
}

/// Key material and a verifier belonging to the same registry.
pub struct Native<K, V> {
    pub(crate) key: K,
    pub(crate) verifier: V,
}

/// One cache shared across all preparations and submissions.
pub struct Verifiers<J> {
    pub(crate) store: Prepared<Box<J>>,
}

pub(crate) type Tables<K, J> = Registered<Native<K, Verifiers<J>>>;
pub(crate) type Installed<K, J, R, D> = Service<Tables<K, J>, R, Pair, D>;

pub(crate) fn install<K, J, R, G>(
    key: K,
    setup: Installation<R, Box<J>, G>,
) -> Installed<K, J, R, Packet<G>> {
    Service {
        backend: Registered {
            tables: Native {
                key,
                verifier: Verifiers {
                    store: setup.prepared,
                },
            },
            bound: setup.bound,
        },
        client: setup.client,
    }
}

impl<K, J> Tables<K, J> {
    pub(crate) fn jobs(&self) -> &[Option<Box<J>>] {
        self.tables.verifier.store.entries()
    }
}

impl<K, J, R, D> Installed<K, J, R, D> {
    pub(crate) fn snapshot(&self) -> Option<CappedResources> {
        self.backend
            .tables
            .verifier
            .store
            .capped_resources(&self.client)
    }
}

impl<K, J, R: Entropy, D> Storage for Installed<K, J, R, D>
where
    Tables<K, J>: Registry<Pair, D, Job = J>,
{
    type Packet = D;
    type Salt = R;
    type Key = K;
    type Backend = Tables<K, J>;

    fn key(&self) -> &K {
        &self.backend.tables.key
    }

    fn remote(&mut self) -> (&mut Client<R, Pair, D>, &Self::Backend) {
        (&mut self.client, &self.backend)
    }

    fn local(&mut self) -> (&Client<R, Pair, D>, &K, &mut Prepared<Box<J>>) {
        let tables = &mut self.backend.tables;
        (&self.client, &tables.key, &mut tables.verifier.store)
    }
}
