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
pub use kernel::control::Response;
pub use kernel::mining::MiningWork;
pub use kernel::resources::{CappedResources, ResourceWeights, WeightedCost};
pub use kernel::work::{
    NativeNttWork, OracleWork, PrivateWork, RemoteWork, ServiceWork, TransformWork, Volume,
    WorkBound,
};
pub use kernel::{Backend, Command, Domain, Next, Program, Reply, Salt, body};
use rand::CryptoRng;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

impl kernel::xof::Sponge for Shake256 {
    type Reader = sha3::Shake256Reader;

    fn empty() -> Self {
        Self::default()
    }

    fn snapshot(&self) -> Self {
        self.clone()
    }

    fn push(&mut self, input: &[u8]) {
        self.update(input);
    }

    fn reader(self) -> Self::Reader {
        self.finalize_xof()
    }

    fn read(reader: &mut Self::Reader, output: &mut [u8]) {
        reader.read(output);
    }
}

impl Domain {
    /// Start a fresh oracle input. Append the message without another length prefix.
    pub fn shake(self) -> Shake256 {
        kernel::xof::framed(self)
    }
}

impl<R: CryptoRng> kernel::control::Entropy for R {
    fn draw(&mut self) -> Salt {
        let mut salt = [0; 32];
        self.fill_bytes(&mut salt);
        salt
    }
}

struct RawShake;

impl kernel::control::Oracle for RawShake {
    fn prefix(&self, message: &[u8], output: &mut [u8]) {
        kernel::xof::raw::<Shake256>(message, output);
    }
}

/// Single-key service. Reserve the full submission price before verification.
/// The first out-of-range or unaffordable operation closes the interaction.
pub struct Service<B, R, P, D> {
    backend: B,
    rng: R,
    slots: Vec<Option<(P, Salt, D)>>,
    account: kernel::control::Account,
}

impl<B, R: CryptoRng, P, D> Service<B, R, P, D> {
    /// `count` and `balance` are trusted configuration. Use a private independent RNG.
    pub fn new(backend: B, rng: R, count: usize, balance: u128) -> Self {
        let (slots, account) = kernel::control::start(count, balance);
        Self {
            backend,
            rng,
            slots,
            account,
        }
    }

    /// Unspent protocol work, including any balance left at a failed reservation.
    pub fn remaining(&self) -> u128 {
        self.account.balance
    }

    /// Aggregate public resources of the funded calls in this session.
    /// Local proof preparation and verification scratch are separate.
    pub fn work(&self) -> &ServiceWork {
        &self.account.work
    }

    /// Sum admission credits, one step per paid call and raw oracle
    /// traffic. Excludes local transitions and proof transport.
    pub fn remote_work(&self) -> RemoteWork {
        self.account.work.remote()
    }

    /// Read from the raw shared oracle starting at offset zero. Clients can
    /// request a longer prefix for arbitrary offsets. The caller owns the buffer.
    pub fn read(&mut self, message: &[u8], output: &mut [u8]) -> Option<()> {
        kernel::control::query(&RawShake, &mut self.account, message, output).then_some(())
    }

    /// Register or verify on one slot. Only a new registration needs entropy.
    pub fn execute<Q>(&mut self, index: usize, cmd: Command<P, Q>) -> Option<Response<'_, D>>
    where
        B: Backend<P, D, Q>,
    {
        let reply = kernel::control::execute(
            &self.backend,
            &mut self.rng,
            &mut self.account,
            &mut self.slots,
            index,
            cmd,
        )?;
        kernel::control::response(&self.slots, index, reply)
    }
}
