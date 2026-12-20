//! Keep each batch journal, registered owner and private stream layout
//! together. Only a completed clock transition can restore the handle.
use super::{
    batch_client::{BatchState, Position},
    body::Fields,
    control::{Entropy, Oracle, ProvingKey, StreamSlice},
    device::{Indexed, Inspect, Serial},
    journal::Journal,
    ledger::RunStatus,
    owner::{Installed, Tables},
    resources::{CappedResources, ResourceWeights, WeightedCost},
    retained::{Pair, RegisteredRequest, Registry},
    traffic::{Measurement, SessionCost},
};

impl<P> StreamSlice for Vec<P> {
    type WordSource = P;

    fn view(&mut self) -> &mut [P] {
        self
    }
}

pub(crate) enum Streams<P> {
    Serial(P),
    Indexed(Vec<P>),
}

type Book<'a> = Journal<'a, BatchState<'a>>;

impl<P> Streams<P> {
    /// Determine the slot count from the input, checking the exact bank
    /// that will drive the batch before allocating the registry.
    pub(crate) fn journal<'a>(&self, pairs: &'a [u8]) -> Option<(usize, Book<'a>)> {
        let width = match self {
            Self::Serial(_) => None,
            Self::Indexed(bank) => Some(bank.len()),
        };
        Journal::batch(pairs, width)
    }
}

pub(crate) struct Batch<'a, K, J, R, D, P> {
    book: Book<'a>,
    live: Option<(Installed<K, J, R, D>, Streams<P>)>,
}

impl<'a, K, J, R, D, P> Batch<'a, K, J, R, D, P> {
    pub(crate) fn begin(book: Book<'a>, store: Installed<K, J, R, D>, streams: Streams<P>) -> Self {
        Self {
            book,
            live: Some((store, streams)),
        }
    }

    pub(crate) fn advance<O: Oracle, Q: Inspect<K, BatchState<'a>>>(
        &mut self,
        oracle: O,
        requested: u128,
    ) -> RunStatus
    where
        R: Entropy,
        Tables<K, J>: Registry<Pair, D, Job = J>,
        K: ProvingKey<P, Pair, D, RegisteredRequest<Fields>, Box<J>>,
    {
        let Some((store, streams)) = self.live.take() else {
            return RunStatus::Interrupted;
        };
        let (status, store, streams) = match streams {
            Streams::Serial(prover) => {
                let (status, port) = self.book.advance::<_, _, _, Q, Position<'a>>(
                    store,
                    Serial(prover),
                    oracle,
                    requested,
                );
                let Some((store, Serial(next))) = port.finish() else {
                    return RunStatus::Interrupted;
                };
                (status, store, Streams::Serial(next))
            }
            Streams::Indexed(bank) => {
                let (status, port) = self.book.advance::<_, _, _, Q, Position<'a>>(
                    store,
                    Indexed(bank),
                    oracle,
                    requested,
                );
                let Some((store, Indexed(next))) = port.finish() else {
                    return RunStatus::Interrupted;
                };
                (status, store, Streams::Indexed(next))
            }
        };
        self.live = Some((store, streams));
        status
    }

    pub(crate) fn status(&self) -> RunStatus {
        match &self.live {
            Some(_) => self.book.status(),
            None => RunStatus::Interrupted,
        }
    }

    pub(crate) fn state(&self) -> Option<&BatchState<'a>> {
        match &self.live {
            Some(_) => self.book.state(),
            None => None,
        }
    }

    pub(crate) fn remaining(&self) -> u128 {
        match &self.live {
            Some((store, _)) => store.client.remaining(),
            None => 0,
        }
    }

    pub(crate) fn measurement(&self) -> Option<&Measurement> {
        match &self.live {
            Some(_) => self.book.measurement(),
            None => None,
        }
    }

    pub(crate) fn resources(&self) -> Option<CappedResources> {
        let Some((store, _)) = &self.live else {
            return None;
        };
        match self.book.measurement() {
            Some(_) => store.snapshot(),
            None => None,
        }
    }

    pub(crate) fn reserve(&self) -> Option<WeightedCost> {
        match &self.live {
            Some(_) => self.book.reserve(),
            None => None,
        }
    }

    pub(crate) fn program(&self) -> Option<WeightedCost> {
        match &self.live {
            Some(_) => self.book.batch_program(),
            None => None,
        }
    }

    pub(crate) fn session(&self, weights: &ResourceWeights) -> Option<SessionCost> {
        match self.resources() {
            Some(snapshot) => self.book.batch_session(&snapshot, weights),
            None => None,
        }
    }
}
