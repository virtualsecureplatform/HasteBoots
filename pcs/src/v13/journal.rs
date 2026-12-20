//! Bind the charged advice and the live continuation for the entire
//! measured execution. The embedding selects storage and the private
//! word source. The owner controls grant, interruption and re-entry.

use super::{
    batch_client::{self, BatchState},
    batch_price,
    clock::{Machine, Request, Resume},
    control::Oracle,
    device::{Inspect, Port, Source, Storage},
    ledger::{Ledger, RunStatus},
    resources::{CappedResources, ResourceWeights, WeightedCost},
    traffic::{Measurement, SessionCost},
};

pub(crate) struct Journal<'a, S> {
    advice: &'a [u8],
    entry: Option<Ledger<S>>,
}

impl<'a, S> Journal<'a, S> {
    pub(crate) fn new(advice: &'a [u8], state: S) -> Self {
        Self {
            advice,
            entry: Some(Ledger::new(state)),
        }
    }

    pub(crate) fn status(&self) -> RunStatus {
        match &self.entry {
            Some(entry) => entry.status(),
            None => RunStatus::Interrupted,
        }
    }

    /// Remove the old continuation before invoking any user code. A
    /// panic leaves this journal closed, without a reusable receipt.
    pub(crate) fn advance<C, P, O, Q, T>(
        &mut self,
        store: C,
        source: P,
        oracle: O,
        requested: u128,
    ) -> (RunStatus, Port<C, P, O>)
    where
        C: Storage,
        P: Source<C>,
        O: Oracle,
        S: Machine<Q, Request<T>>,
        Q: Inspect<C::Key, S>,
        T: Resume<S, C::Packet>,
    {
        let port = Port::new(store, source, oracle);
        let Some(log) = self.entry.take() else {
            return (RunStatus::Interrupted, port);
        };
        let (next, port) = log.advance(port, requested);
        self.entry = next;
        (self.status(), port)
    }

    pub(crate) fn state(&self) -> Option<&S> {
        match &self.entry {
            Some(Ledger {
                state: Some(state), ..
            }) => Some(state),
            _ => None,
        }
    }

    pub(crate) fn into_state(self) -> Option<S> {
        match self.entry {
            Some(entry) => entry.state,
            None => None,
        }
    }

    pub(crate) fn measurement(&self) -> Option<&Measurement> {
        match &self.entry {
            Some(entry) => Some(&entry.receipt),
            None => None,
        }
    }

    pub(crate) fn program(&self, additional: u128) -> Option<WeightedCost> {
        let Some(receipt) = self.measurement() else {
            return None;
        };
        receipt.program_cost(self.advice, additional)
    }

    pub(crate) fn session(
        &self,
        snapshot: &CappedResources,
        weights: &ResourceWeights,
        additional: u128,
    ) -> Option<SessionCost> {
        let Some(receipt) = self.measurement() else {
            return None;
        };
        receipt.session_cost(snapshot, weights, self.advice, additional)
    }
}

impl<'a> Journal<'a, BatchState<'a>> {
    /// Reject partial records or an indexed bank of the wrong width
    /// before constructing a registry. Serial streams have no width.
    pub(crate) fn batch(pairs: &'a [u8], bank: Option<usize>) -> Option<(usize, Self)> {
        let Some(count) = batch_client::width(pairs) else {
            return None;
        };
        match bank {
            Some(n) if n != count => None,
            _ => Some((count, Self::new(pairs, BatchState::begin(pairs)))),
        }
    }

    pub(crate) fn reserve(&self) -> Option<WeightedCost> {
        let Some(receipt) = self.measurement() else {
            return None;
        };
        batch_price::reserve(receipt)
    }

    pub(crate) fn batch_program(&self) -> Option<WeightedCost> {
        let Some(receipt) = self.measurement() else {
            return None;
        };
        batch_price::program(receipt, self.advice)
    }

    pub(crate) fn batch_session(
        &self,
        snapshot: &CappedResources,
        weights: &ResourceWeights,
    ) -> Option<SessionCost> {
        let Some(receipt) = self.measurement() else {
            return None;
        };
        batch_price::session(receipt, snapshot, weights, self.advice)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batch_admission_binds_the_original_input_and_width() {
        let data = vec![0; 2 * 8 * 1458];
        assert!(Journal::batch(&data[1..], None).is_none());
        assert!(Journal::batch(&data, Some(1)).is_none());
        assert!(Journal::batch(&data, Some(3)).is_none());
        for bank in [None, Some(2)] {
            let (count, journal) = Journal::batch(&data, bank).unwrap();
            assert_eq!(count, 2);
            let state = journal.state().unwrap();
            assert_eq!(state.accepted(), 0);
            assert!(!state.complete());
            assert_eq!(journal.batch_program().unwrap().low, data.len() as u128);
            assert!(matches!(journal.status(), RunStatus::Running));
        }
        let (count, journal) = Journal::batch(&[], Some(0)).unwrap();
        assert_eq!(count, 0);
        assert!(journal.state().unwrap().complete());
        assert_eq!(journal.batch_program().unwrap().low, 0);
    }

    #[test]
    fn closed_journal_exposes_neither_state_nor_costs() {
        let (_, mut journal) = Journal::batch(&[], None).unwrap();
        journal.entry = None;
        assert!(matches!(journal.status(), RunStatus::Interrupted));
        assert!(journal.measurement().is_none());
        assert!(journal.state().is_none());
        assert!(journal.program(9).is_none());
        assert!(journal.reserve().is_none());
        assert!(journal.batch_program().is_none());
        assert!(journal.into_state().is_none());
    }
}
