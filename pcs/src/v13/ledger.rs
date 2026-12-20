//! A resumable, single-program measurement. Bind the continuation to the
//! running totals, cap the lifetime horizon and never re-enter a terminal
//! program. Zero fuel does not inspect the machine.
use super::{
    clock::{Machine, Request, Resume},
    control::Oracle,
    device::{Inspect, Port, Source, Storage},
    traffic::{self, Measurement},
};

/// Status of a complete measured session.
#[derive(Clone, Copy, Debug)]
pub enum RunStatus {
    /// Another step may be requested.
    Running,
    /// The machine decoded a halt instruction.
    Halted,
    /// The registry denied a request and returned no continuation.
    Denied,
    /// All u128::MAX available instruction slots were consumed.
    Exhausted,
    /// A step was interrupted, for example by a panicking callback.
    /// The session is closed and has no complete measurement.
    Interrupted,
}

pub(crate) struct Ledger<S> {
    pub(crate) state: Option<S>,
    pub(crate) fuel: u128,
    pub(crate) receipt: Measurement,
}

impl<S> Ledger<S> {
    pub(crate) fn new(state: S) -> Self {
        Self {
            state: Some(state),
            fuel: 0,
            receipt: traffic::empty(),
        }
    }

    pub(crate) fn status(&self) -> RunStatus {
        if self.state.is_none() {
            return RunStatus::Denied;
        }
        let ticks = self.receipt.ticks();
        if ticks.steps + ticks.keys + ticks.calls < self.fuel {
            return RunStatus::Halted;
        }
        if self.fuel == u128::MAX {
            return RunStatus::Exhausted;
        }
        RunStatus::Running
    }

    fn grant(&self, requested: u128) -> u128 {
        match self.status() {
            RunStatus::Running => {
                let remaining = u128::MAX - self.fuel;
                if requested < remaining {
                    requested
                } else {
                    remaining
                }
            }
            _ => 0,
        }
    }

    /// The owner takes the ledger before entering callbacks. Restore only
    /// a completely accounted successor, paired with the resulting port.
    pub(crate) fn advance<C, P, O, Q, T>(
        self,
        port: Port<C, P, O>,
        requested: u128,
    ) -> (Option<Self>, Port<C, P, O>)
    where
        C: Storage,
        P: Source<C>,
        O: Oracle,
        S: Machine<Q, Request<T>>,
        Q: Inspect<C::Key, S>,
        T: Resume<S, C::Packet>,
    {
        let grant = self.grant(requested);
        if grant == 0 {
            return (Some(self), port);
        }
        let Some(state) = self.state else {
            return (None, port);
        };
        let ((state, segment), port) = traffic::measure(port, state, grant);
        let Some(receipt) = self.receipt.checked_sum(&segment) else {
            return (None, port);
        };
        let ledger = Self {
            state,
            fuel: self.fuel + grant,
            receipt,
        };
        (Some(ledger), port)
    }
}
