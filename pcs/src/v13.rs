//! Experimental salted registration layer for Protocol 13.
//!
//! A service owns a single registry and prepaid allowance. It does not adapt
//! the older, single-shot prover. A backend must implement the registered
//! packet and verifier with the supplied domains, under one fixed setup.
//! Expose only the command and read methods to clients. Providing an
//! arbitrary backend does not give it the security properties of the model.

mod batch;
mod binding;
mod body_bytes;
pub mod fold;
pub mod gate;
mod kernel;
pub mod multiplicity;
pub mod native;
pub mod replay;
pub mod rows;
pub mod veil;
pub use kernel::work::{ServiceWork, Volume};
pub use kernel::{Backend, Command, Domain, Next, Program, Reply, Salt, body};
use rand::CryptoRng;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

impl Domain {
    /// Start a fresh oracle input. Append the message without another length prefix.
    pub fn shake(self) -> Shake256 {
        let (domain, session) = kernel::domain_prefix(self);
        let mut hash = Shake256::default();
        hash.update(&[domain]);
        if let Some((slot, salt, tag)) = session {
            hash.update(&slot);
            hash.update(&salt);
            hash.update(&[tag]);
        }
        hash
    }
}

/// Client-visible result. The service retains the original packet.
pub enum Response<'a, D> {
    /// Successful first registration.
    Issued(Salt, &'a D),
    /// Missing or duplicate registration.
    Invalid,
    /// Result of checking a submission on a registered slot.
    Decision(bool),
}

/// Single-key service. Reserve the full submission price before verification.
/// The first out-of-range or unaffordable operation closes the interaction.
pub struct Service<B, R, P, D> {
    backend: B,
    rng: R,
    slots: Vec<Option<(P, Salt, D)>>,
    balance: u128,
    stopped: bool,
    work: ServiceWork,
}

impl<B, R: CryptoRng, P, D> Service<B, R, P, D> {
    /// `count` and `balance` are trusted configuration. Use a private independent RNG.
    pub fn new(backend: B, rng: R, count: usize, balance: u128) -> Self {
        Self {
            backend,
            rng,
            slots: std::iter::repeat_with(|| None).take(count).collect(),
            balance,
            stopped: false,
            work: ServiceWork::new(),
        }
    }

    /// Unspent protocol work, including any balance left at a failed reservation.
    pub fn remaining(&self) -> u128 {
        self.balance
    }

    /// Aggregate public resources of the funded calls in this session.
    /// Local proof preparation and verification scratch are separate.
    pub fn work(&self) -> &ServiceWork {
        &self.work
    }

    /// Read from the raw shared oracle starting at offset zero. Clients can
    /// request a longer prefix for arbitrary offsets. The caller owns the buffer.
    pub fn read(&mut self, message: &[u8], output: &mut [u8]) -> Option<()> {
        if self.stopped {
            return None;
        }
        self.stopped = true;
        self.balance = kernel::read(self.balance)?;
        self.work.add_read(message.len(), output.len());
        let mut hash = Shake256::default();
        hash.update(message);
        hash.finalize_xof().read(output);
        self.stopped = false;
        Some(())
    }

    /// Register or verify on one slot. Only a new registration needs entropy.
    pub fn execute<Q>(&mut self, index: usize, cmd: Command<P, Q>) -> Option<Response<'_, D>>
    where
        B: Backend<P, D, Q>,
    {
        self.execute_measured(index, cmd, None)
    }

    fn execute_measured<Q>(
        &mut self,
        index: usize,
        cmd: Command<P, Q>,
        fields: Option<usize>,
    ) -> Option<Response<'_, D>>
    where
        B: Backend<P, D, Q>,
    {
        if self.stopped {
            return None;
        }
        self.stopped = true;
        let mut salt = [0; 32];
        let registration = matches!(cmd, Command::Register(_));
        if registration && self.balance >= 2 && self.slots.get(index)?.is_none() {
            self.rng.fill_bytes(&mut salt);
        }
        let reply = kernel::dispatch(
            &self.backend,
            &mut self.balance,
            &mut self.slots,
            index,
            salt,
            cmd,
        )?;
        if registration {
            self.work.add_registration(matches!(reply, Reply::Install));
        } else {
            self.work.add_submission(fields);
        }
        let response = match reply {
            Reply::Install => {
                let (_, stored, packet) = self.slots[index].as_ref()?;
                Response::Issued(*stored, packet)
            }
            Reply::Invalid => Response::Invalid,
            Reply::Decision(bit) => Response::Decision(bit),
        };
        self.stopped = false;
        Some(response)
    }
}
