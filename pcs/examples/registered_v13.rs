//! Registered Protocol 13 with a zero test key. Run in release mode.
//! Replace both key matrices and the ciphertexts with trusted application
//! data for integration. This fixture provides no encryption security.

use algebra::{Field, Goldilocks};
use pcs::v13::{
    Command, ResourceWeights, Response,
    body::Fields,
    clock::{Instruction, Machine, Request, Resume},
    native::{Packet, Pair, RegisteredRequest},
    rows::{ProgramInput, PublicKey, RunStatus},
};
use rand::{SeedableRng, rngs::StdRng};
use std::rc::Rc;

const INPUT: [u64; 1458] = [0; 1458];
const SUBMIT: u128 = 110_580_000_000_001;

struct Published {
    output: [u64; 729],
    proof: Vec<u8>,
}

#[derive(Clone)]
enum Exchange {
    Register,
    Prepare,
    Submit(Rc<Published>),
    Truncated(Rc<Published>),
    Done(usize),
}

type Lookup = fn(&PublicKey) -> Exchange;

impl Machine<Lookup, Request<Self>> for Exchange {
    fn decode(&self) -> Instruction<Self, Lookup, Request<Self>> {
        let call = match self {
            Self::Register => Request::Execute(
                self.clone(),
                0,
                Box::new(Command::Register(Pair::new(INPUT).unwrap())),
            ),
            Self::Prepare => Request::Prepare(self.clone(), 0),
            Self::Submit(msg) | Self::Truncated(msg) => {
                let n = msg.proof.len() - usize::from(matches!(self, Self::Truncated(_)));
                Request::Submit(
                    self.clone(),
                    0,
                    Box::new(INPUT),
                    Box::new(msg.output),
                    msg.proof[..n].to_vec(),
                )
            }
            Self::Done(_) => return Instruction::Halt,
        };
        Instruction::Issue(call)
    }
}

impl Resume<Self, Packet> for Exchange {
    fn read(self, _: Vec<u8>) -> Self {
        unreachable!("this exchange makes no explicit oracle reads")
    }

    fn response(self, reply: Response<'_, Packet>) -> Self {
        match (self, reply) {
            (Self::Register, Response::Issued(_, _)) => Self::Prepare,
            (Self::Submit(msg), Response::Decision(true)) => Self::Truncated(msg),
            (Self::Truncated(msg), Response::Decision(false)) => Self::Done(msg.proof.len()),
            _ => panic!("unexpected service response"),
        }
    }

    fn prepared(self, proof: Option<RegisteredRequest<Fields>>) -> Self {
        // The trusted service retains private verification state. The client
        // needs only the output and serialized proof for this registration.
        assert!(matches!(self, Self::Prepare));
        let request = proof.expect("local preparation failed");
        Self::Submit(Rc::new(Published {
            output: *request.output.words(),
            proof: request.proof.to_bytes().expect("registered encoding"),
        }))
    }
}

fn main() {
    let row = std::array::from_fn(|_| vec![Goldilocks::new(0); 1024]);
    let key = PublicKey::new(vec![row.clone(); 728 * 16], vec![row; 13]).unwrap();
    let salt_rng = StdRng::from_os_rng();
    let prover = StdRng::from_os_rng();

    // One slot, one preparation attempt, one registration and two submissions.
    let balance = 2 + 2 * SUBMIT;
    let program = ProgramInput::load(&[], |_| Exchange::Register);
    let mut session = if std::env::args().nth(1).as_deref() == Some("--indexed") {
        key.metered_indexed(salt_rng, balance, 0, vec![prover], program)
    } else {
        key.metered_serial(salt_rng, 1, balance, 0, prover, program)
    };

    // The owner retains the same private streams, verifier, program state
    // and cumulative receipt across this fuel boundary.
    assert!(matches!(session.advance(2), RunStatus::Running));
    assert_eq!(session.measurement().unwrap().prepaid(), 2);
    assert!(matches!(session.advance(3), RunStatus::Halted));
    let measured = session.measurement().unwrap();
    assert_eq!((measured.ticks().calls, measured.decoded()), (4, 5));
    assert_eq!(measured.prepaid(), balance);
    assert_eq!(session.remaining(), 0);
    let payload = measured.payload().as_ref().unwrap();
    assert_eq!((payload.sent.high, payload.received.high), (0, 0));
    let (sent, received) = (payload.sent.low, payload.received.low);

    // This fixture leaves preprocessing and callback work unpriced.
    // The program budget includes admission credit.
    let price = session.program_cost(0).unwrap();
    assert_eq!((price.high, price.low), (0, balance + 5 + sent + received));

    // A weighted quote replaces those credits with the service allowance.
    // Here each private word and each logical SHAKE block has weight one.
    let report = session.resources().unwrap();
    assert_eq!(
        (report.remote.requests, report.remote.prepaid),
        (3, balance)
    );
    assert_eq!(
        (report.private.attempts, report.transforms.evaluations),
        (1, 2)
    );
    let prices = ResourceWeights {
        private_word: 1,
        rate_block: 1,
        ..Default::default()
    };
    let quote = session.session_cost(&prices, 0).unwrap();
    assert_eq!(
        (quote.controller.high, quote.controller.low),
        (0, 5 + sent + received)
    );
    assert_eq!(quote.service.high, 0);
    assert_eq!(quote.service.low, report.weighted_cost(&prices).low);
    assert_eq!(
        (quote.total.high, quote.total.low),
        (0, quote.controller.low + quote.service.low)
    );
    // The two grants of 2 and 3 are distinct from the four service
    // calls and five decodes. Illustrate an additional host fee of 17
    // per grant and a cumulative 113 units for unmetered work.
    let execution = session.execution_cost(&prices, 17, 113).unwrap();
    assert_eq!(execution.grants, 2);
    assert_eq!(execution.overhead.low, 147);
    assert_eq!(execution.program.low, price.low + 147);
    assert_eq!(execution.session.controller.low, quote.controller.low + 147);
    assert_eq!(execution.session.service.low, quote.service.low);
    assert_eq!(execution.session.total.low, quote.total.low + 147);

    let Some(Exchange::Done(bytes)) = session.into_state() else {
        panic!("exchange incomplete")
    };
    assert_eq!(
        sent,
        8 * 1458 + 2 * 8 * (1458 + 729) + 2 * bytes as u128 - 1
    );
    assert_eq!(received, 32 + 95 * 64 + 8 * 729 + bytes as u128 + 2);
    println!("Accepted {bytes} proof bytes and rejected a truncated submission.");
    println!(
        "Sent {sent} bytes and received {received}. Measured {} program units.",
        price.low
    );
    println!(
        "The {}-unit quote includes {} units for private words and SHAKE blocks.",
        quote.total.low, quote.service.low
    );
}
