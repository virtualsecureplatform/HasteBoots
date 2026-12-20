//! Charge calls to a host separately from protocol work. A grant may be
//! zero or may reach a client that is already terminal. It still enters
//! this counter. No overflow can turn a paid call into a free one.
use super::{
    batch_client::BatchState,
    body::Fields,
    clock::{Machine, Request, Resume},
    control::{Entropy, Oracle, ProvingKey},
    device::Inspect,
    ledger::RunStatus,
    owner::Tables,
    resources::{ResourceWeights, WeightedCost},
    retained::{Pair, RegisteredRequest, Registry},
    runner::Session,
    traffic::SessionCost,
};

/// A cumulative quote for one execution, including the supplied external
/// work and the allowance per call to `advance`. The two prices use the
/// same overhead. Choose one of them to avoid double charging.
pub struct ExecutionCost {
    /// Number of grants, including zero and terminal calls.
    pub grants: u128,
    /// Additional controller cost already included in both prices.
    pub overhead: WeightedCost,
    /// Controller plus admission credits.
    pub program: WeightedCost,
    /// Controller plus weighted service operations.
    pub session: SessionCost,
}

pub(crate) struct Accounted<C> {
    pub(crate) inner: C,
    grants: Option<u128>,
}

impl<C> Accounted<C> {
    pub(crate) fn begin(inner: C) -> Self {
        Self {
            inner,
            grants: Some(0),
        }
    }

    fn enter(&mut self) {
        if let Some(n) = self.grants {
            self.grants = n.checked_add(1);
        }
    }
}

fn price(
    grants: u128,
    per_grant: u32,
    external: u128,
    base: WeightedCost,
    allowance: SessionCost,
) -> Option<ExecutionCost> {
    let mut overhead = WeightedCost {
        low: external,
        high: 0,
    };
    overhead.add(grants, per_grant);
    let Some(program) = base.checked_sum(&overhead) else {
        return None;
    };
    let Some(controller) = allowance.controller.checked_sum(&overhead) else {
        return None;
    };
    let Some(total) = allowance.total.checked_sum(&overhead) else {
        return None;
    };
    let session = SessionCost {
        controller,
        service: allowance.service,
        total,
    };
    Some(ExecutionCost {
        grants,
        overhead,
        program,
        session,
    })
}

impl<'a, K, J, R, D, P, S> Accounted<Session<'a, K, J, R, D, P, S>> {
    pub(crate) fn advance<O: Oracle, Q: Inspect<K, S>, T>(
        &mut self,
        oracle: O,
        fuel: u128,
    ) -> RunStatus
    where
        S: Machine<Q, Request<T>>,
        T: Resume<S, D>,
        R: Entropy,
        Tables<K, J>: Registry<Pair, D, Job = J>,
        K: ProvingKey<P, Pair, D, RegisteredRequest<Fields>, Box<J>>,
    {
        self.enter();
        self.inner.advance::<O, Q, T>(oracle, fuel)
    }

    pub(crate) fn program_quote(
        &self,
        weights: &ResourceWeights,
        per_grant: u32,
        external: u128,
    ) -> Option<ExecutionCost> {
        let Some(grants) = self.grants else {
            return None;
        };
        let Some(program) = self.inner.program_cost(0) else {
            return None;
        };
        let Some(allowance) = self.inner.session_cost(weights, 0) else {
            return None;
        };
        price(grants, per_grant, external, program, allowance)
    }
}

impl<'a, K, J, R, D, P> Accounted<Session<'a, K, J, R, D, P, BatchState<'a>>> {
    pub(crate) fn quote(
        &self,
        weights: &ResourceWeights,
        per_grant: u32,
        external: u128,
    ) -> Option<ExecutionCost> {
        let Some(grants) = self.grants else {
            return None;
        };
        let Some(program) = self.inner.program() else {
            return None;
        };
        let Some(allowance) = self.inner.session(weights) else {
            return None;
        };
        price(grants, per_grant, external, program, allowance)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn amount(low: u128) -> WeightedCost {
        WeightedCost { low, high: 0 }
    }

    #[test]
    fn count_overflow_disables_pricing_permanently() {
        let mut calls = Accounted {
            inner: false,
            grants: Some(u128::MAX - 1),
        };
        calls.enter();
        assert_eq!(calls.grants, Some(u128::MAX));
        calls.enter();
        assert_eq!(calls.grants, None);
        calls.enter();
        assert_eq!(calls.grants, None);
    }

    #[test]
    fn maximum_overhead_and_low_limb_carry() {
        let base = 1_u128 << 32;
        let allowance = SessionCost {
            controller: amount(base - 1),
            service: amount(7),
            total: amount(base + 6),
        };
        let quote = price(u128::MAX, u32::MAX, u128::MAX, amount(base), allowance).unwrap();
        assert_eq!(quote.grants, u128::MAX);
        assert_eq!(
            (quote.overhead.high, quote.overhead.low),
            (base - 1, u128::MAX - (base - 1))
        );
        assert_eq!((quote.program.high, quote.program.low), (base, 0));
        let s = quote.session;
        assert_eq!((s.controller.high, s.controller.low), (base - 1, u128::MAX));
        assert_eq!((s.service.high, s.service.low), (0, 7));
        assert_eq!((s.total.high, s.total.low), (base, 6));
    }
}
