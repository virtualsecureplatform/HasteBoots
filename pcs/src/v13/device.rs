//! Run the instruction clock against a single live registry. Only disjoint
//! projections of native storage and the public key callback live outside
//! this module. Both stream layouts follow the same remote path.
use super::{
    Command, Submitted,
    body::Fields,
    clock::{self, Access, Endpoint, Resume},
    control::{Client, Entropy, Oracle, Prepared, ProvingKey, Response, StreamSlice},
    retained::{Pair, RegisteredRequest, RegisteredSubmission, Registry},
};

type Proof = RegisteredRequest<Fields>;

/// Borrow the same client on every call. The prover may only update the
/// private cache and its stream. The remote verifier sees the immutable
/// registry while updating the client.
pub(crate) trait Storage {
    type Packet;
    type Salt: Entropy;
    type Key;
    type Backend: Registry<Pair, Self::Packet>;

    fn key(&self) -> &Self::Key;
    fn remote(&mut self) -> (&mut Client<Self::Salt, Pair, Self::Packet>, &Self::Backend);
    fn local(
        &mut self,
    ) -> (
        &Client<Self::Salt, Pair, Self::Packet>,
        &Self::Key,
        &mut Prepared<Box<<Self::Backend as Registry<Pair, Self::Packet>>::Job>>,
    );
}

/// Invoke a user continuation with only a shared view of the public key.
pub(crate) trait Inspect<K, S> {
    fn inspect(self, key: &K) -> S;
}

pub(crate) trait Source<C>: Sized {
    fn prepare(self, store: &mut C, index: usize) -> (Option<Proof>, Self);
}

pub(crate) struct Serial<R>(pub(crate) R);
pub(crate) struct Indexed<T>(pub(crate) T);

impl<C: Storage, R> Source<C> for Serial<R>
where
    C::Key:
        ProvingKey<R, Pair, C::Packet, Proof, Box<<C::Backend as Registry<Pair, C::Packet>>::Job>>,
{
    fn prepare(self, store: &mut C, index: usize) -> (Option<Proof>, Self) {
        let (client, key, cache) = store.local();
        let (proof, next) = cache.serial(client, index, key, self.0);
        (proof, Self(next))
    }
}

impl<C: Storage, T: StreamSlice> Source<C> for Indexed<T>
where
    C::Key: ProvingKey<
            T::WordSource,
            Pair,
            C::Packet,
            Proof,
            Box<<C::Backend as Registry<Pair, C::Packet>>::Job>,
        >,
{
    fn prepare(self, store: &mut C, index: usize) -> (Option<Proof>, Self) {
        let (client, key, cache) = store.local();
        let (proof, next) = cache.bank(client, index, key, self.0);
        (proof, Self(next))
    }
}

pub(crate) struct Port<C, P, O> {
    store: C,
    private: Option<P>,
    oracle: O,
}

impl<C, P, O> Port<C, P, O> {
    /// Recover both owners after a complete batch segment. The oracle
    /// adapter is stateless. A missing private stream closes the handle.
    pub(crate) fn finish(self) -> Option<(C, P)> {
        match self.private {
            Some(stream) => Some((self.store, stream)),
            None => None,
        }
    }

    pub(crate) fn new(store: C, private: P, oracle: O) -> Self {
        Self {
            store,
            private: Some(private),
            oracle,
        }
    }
}

impl<C: Storage, P: Source<C>, O: Oracle> Endpoint<C::Packet> for Port<C, P, O> {
    fn read(&mut self, input: &[u8], output: &mut [u8]) -> Option<()> {
        let (client, _) = self.store.remote();
        client.read(&self.oracle, input, output)
    }

    fn execute(
        &mut self,
        index: usize,
        command: Command<Pair, RegisteredSubmission>,
    ) -> Option<Response<'_, C::Packet>> {
        let (client, backend) = self.store.remote();
        client.execute(backend, index, command)
    }

    fn submit(&mut self, index: usize, request: Submitted<'_>) -> Option<Response<'_, C::Packet>> {
        let (client, backend) = self.store.remote();
        client.submit(backend, index, request)
    }

    fn prepare(&mut self, index: usize) -> Option<Proof> {
        let Some(source) = self.private.take() else {
            return None;
        };
        let (proof, next) = source.prepare(&mut self.store, index);
        self.private = Some(next);
        proof
    }
}

impl<C: Storage, P: Source<C>, O: Oracle, S, Q, T> Access<S, Q, clock::Request<T>> for Port<C, P, O>
where
    Q: Inspect<C::Key, S>,
    T: Resume<S, C::Packet>,
{
    fn public_key(&self, pending: Q) -> S {
        pending.inspect(self.store.key())
    }

    fn issue(&mut self, pending: clock::Request<T>) -> Option<S> {
        clock::dispatch(self, pending)
    }
}

impl<C: Storage, P, O> Port<C, P, O> {
    pub(crate) fn remaining(&mut self) -> u128 {
        self.store.remote().0.remaining()
    }
}
