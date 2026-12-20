# Registered Protocol 13

Run [the measured batch](../pcs/examples/registered_batch.rs) to verify
a result across a pause and inspect its work reports. The
[programmable exchange](../pcs/examples/registered_v13.rs) also tests a
truncated submission. Both examples use a zero key for testing only.

```sh
cargo run --locked --release -p pcs --example registered_batch
cargo run --locked --release -p pcs --example registered_batch -- --indexed
cargo run --locked --release -p pcs --example registered_v13
cargo run --locked --release -p pcs --example registered_v13 -- --indexed
```

The registered service uses the Goldilocks transcript and proof encoding
modeled by the registered Lean game. Keep its packets and proofs separate
from the single-shot prover. This is a **trusted installation** model.
The local prover computes an expected result and installs private
verification state under the same key, registered inputs, slot and salt.
A remote party can submit proof bytes but cannot supply the verifier,
choose a salt or install an expected output. A deployment that delegates
installation to an untrusted prover needs a different security argument.

## Measured batch client

Use `PublicKey::batch_serial` with one chronological private word stream,
or `batch_indexed` with one independent stream per input record. Use an
independent salt generator in either case. Both consume the key and borrow
a byte slice. Each 11,664-byte record contains the left and right arrays of
729 little-endian field words. The constructor checks record alignment and
the indexed stream count. It leaves field checks to the measured client.

Each successful record uses three contacts in order. Register the pair,
prepare its proof with one local attempt, then submit the encoded result.
Budget **110,580,000,000,003 credits** per pair. For a complete run, allow
three instructions per pair plus one final halt check. Call `advance(2)`
to pause at the first prepared result. Copy any needed output from
`state().pending()` before advancing again. Use it only after
`state().accepted()` has advanced past that slot.

A halted client may have stopped at a noncanonical word or a failed
preparation. Check `state().complete()` to distinguish success. The
accepted count covers a consecutive prefix. A denial removes the state.
An empty input completes without a contact.

The client prices its own controller work. Both `program_cost()` and
`session_cost(&weights)` include advice, decode and payload units plus
`controller_reserve()`. The reserve adds 13,122 units per decode for pair
reads and checking, and three units per received byte for proof handling.
It covers a proof even if submission is deferred to a later call. Each
price covers the whole prefix. Read the latest receipt once. The program
price includes remote credits and the session price includes the weighted
service allowance.

To include the host, use
[`execution_cost(&weights, per_grant, external)`](../pcs/src/v13/execution.rs).
It returns the number of calls to `advance` and adds
`grants * per_grant + external` to each of the two prices. Choose one
price. Include input acquisition, key material, observation, transport
and other external work in a single cumulative `external` charge. Calls
with zero fuel and calls after termination still count. More than
`u128::MAX` calls permanently disable this extra quote. The protocol
prices remain available on a live handle.

For custom schedules, repeat submissions or retries, use the lower-level
interfaces below.

### Checking a receipt

For a certified run with `n` canonical records and enough credit, let
`G` be the sum of the grants to `advance`. The count of accepted records
is `min(G, 3*n) / 3`, rounded down. The client completes at `G >= 3*n`.
At exactly that cutoff the status is still `Running`. One further
instruction observes `Halted` and charges for the final decode. The
distinction applies even to an empty batch.

Let `B` be the sum of the proof lengths returned by `proof.to_bytes()`
over the completed batch. The [receipt checks](../pcs/tests/v13_service/registered_batch.rs)
exercise these cumulative amounts across multiple grants.

| Quantity | Amount at completion |
| --- | --- |
| Sent payload | `29160*n + B` bytes |
| Received payload | `11945*n + B` bytes |
| Controller | `127973*n + 5*B`, plus `13123` once halt has been observed |
| Program | Controller plus `110580000000003*n` credits |
| Session | Controller plus one weighted service allowance |

Use `high * 2^128 + low` to read a 256-bit price. During a pause a
prepared proof may already have contributed to received bytes while
its submission is still pending. The denial of a submission counts the
sent bytes and leaves the unpaid submission credit unspent.

The [batch example](../pcs/examples/registered_batch.rs) grants 2, 1
and 1 instructions. Its three calls to `advance` yield four decodes.
At an illustrative price of 17 per call and 113 external units, both
execution prices include 164 extra units and the service charge is
unchanged.

The matching FormalProof4FHE results are `registeredOwnedSerial`
and `registeredOwnedIndexed`. On the certified event,
`OwnedCoverage.execution` relates the returned batch handle, its
`ExecutionReceipt` and both prices to the same history for every list
of grants. These are conditional results. They require a trusted key and installation,
the specified computation and transform callbacks, and bounds on the
hash and private sampling distributions. External work and the choice
of operation weights remain the caller's responsibility.

### Failure and interruption

The [owner](../pcs/src/v13/runner.rs) restores the registry and the
successor stream or bank together after a grant. A normal preparation
failure leaves an incomplete, halted batch with a receipt once the halt
check runs. If a callback unwinds through `advance`, the batch loses the
registry and streams. Its status becomes `Interrupted`, its usable balance
is zero and all state, measurement and cost queries return `None`. Discard
the batch in this case. Rust panic handling is outside the Lean model.

## One key, many registrations

1. Build [`PublicKey`](../pcs/src/v13/rows.rs) from trusted coefficient
   matrices. Supply 728 groups of 16 blind rotation rows, then 13
   switching rows. Each row contains two polynomials of 1024 Goldilocks
   coefficients. The constructor checks dimensions and the transform
   convention. Key generation and provenance are caller responsibilities.
2. Choose a fixed slot count, an initial `u128` balance and a registry-wide
   `u64` retry allowance. Call `registered_service_with_retries` with an
   independent private salt generator. A zero allowance permits one start
   on each fresh slot. `registered_service` leaves retries unlimited.
3. Use `Pair::new` for two canonical 729-word ciphertexts in left, right
   order. Each contains 728 mask words followed by the body. Register it
   with `register_pair` and retain the slot index. `Issued` exposes the
   fresh salt and a borrowed public packet. Duplicate registration leaves
   the original entry intact.
4. On the trusted side, choose **one** private randomness interface for the
   registry. Keep a dedicated generator across calls to `prove_registered`,
   or keep independent generators at stable slot indices for
   `prove_indexed`. Keep them separate from the salt generator. The
   probability theorems cover these schedules individually. The two
   methods share the enforced retry limit even if mixed. An attempt that
   starts and fails spends its ticket. A missing stream does not.
5. Return the public `output` and `proof.to_bytes()` on success. Pass the
   original input words, 729 output words and the complete `Fields`
   encoding to `submit_bytes`. The proof includes the prior section and
   multiplicity body. [Transport encoding](../pcs/src/v13/body_bytes.rs)
   and hash framing have distinct roles. The decoder caps the proof at
   532,009 bytes. Only `Some(Response::Decision(true))` means acceptance.

Expose only registration, submissions and optional public oracle reads
to clients. Keep the service, its generators and the local proving
interface under the same trusted owner. Arbitrary `Service::new` backends
are outside this claim.

## One measured program

Use [`PublicKey::metered_serial` or `metered_indexed`](../pcs/src/v13/rows/metered.rs)
for a single trusted driver that resumes on fuel boundaries. The indexed
constructor uses the length of the prover vector as the slot count. Both
constructors install a capped registry once. They own the generators,
the live verifier cache, the continuation and the cumulative receipt.
Keep those capabilities on the trusted side.

Load the initial state with `ProgramInput::load(advice, load)`. The session
retains a borrow of the same bytes for accounting. Implement
[`clock::Machine` and `clock::Resume`](../pcs/src/v13/clock.rs) for the driver.
A step can change local state, inspect the public key or issue a single
request. Use the returned state to carry forward prior replies. The proof
models deterministic transitions on that state. Represent any additional
inputs, randomness or mutable history explicitly.

Call `advance(fuel)` as often as needed. Zero fuel leaves the state
unchanged. The total available horizon saturates at `u128::MAX`.

| Status | Meaning |
| --- | --- |
| `Running` | The last call used its allowance. A later call may decode a halt. |
| `Halted` | The program decoded a halt. The measurement includes that decode once. |
| `Denied` | The service refused a request. Its input traffic and the final contact count. |
| `Exhausted` | The whole lifetime instruction allowance was used. |
| `Interrupted` | The owner has been lost, for example after a caught callback panic. Usable credit is zero and no quote is available. Discard the session. |

Only `Running` permits more execution. Inspect the receipt before consuming
the session with `into_state()`. A denial or interruption leaves no state.
The [example](../pcs/examples/registered_v13.rs) uses two segments, with
the first ending after local preparation and the second checking two
submissions and halting. The grants of 2 and 3 yield four service calls
and five decodes. Even after a denial, `remaining()` reports the unspent
balance.

The FormalProof4FHE theorems `registeredProgramSerial` and
`registeredProgramIndexed` cover the two layouts under the stated
hash, private sampling and callback assumptions. `ProgramCoverage`
uses one history for all grant lists. `ProgramReturn` connects each
returned handle to the same registry, receipt and service work.

### Reading the costs

* `measurement()` gives actual instruction counts, decodes, the change
  in credit and structural payload bytes in both directions. Submitted
  bytes include rejected and denied requests. Received bytes include
  locally prepared output words and proof bytes. Framing outside these
  payloads needs its own accounting.
* `program_cost(additional)` charges one unit per advice byte, decode,
  transferred byte and admission credit, plus the supplied external work.
* `resources()` obtains one cumulative snapshot, including setup and the
  full private attempt allowance. Avoid summing snapshots across calls.
* `session_cost(&weights, additional)` replaces the admission term with
  [weighted service work](../pcs/src/v13/resources.rs). Its `controller`,
  `service` and `total` fields are exact 256-bit integers represented by
  `high * 2^128 + low`. Choose weights in the same units. Zero weights
  omit work. Avoid charging overlapping operations twice.
* `execution_cost(&weights, per_grant, external)` gives both alternative
  prices. Each already includes `grants * per_grant + external`.
  The example charges 17 units per grant and 113 external units for
  a total of 147 host units. Zero-fuel and terminal calls count.

Pass the cumulative costs of preprocessing, program loading, callbacks
and other external computation as `additional` or `external` for the
chosen quote. The Rust clock does not
enforce a bound on computations inside callbacks. A structural payload
size exceeding `usize` makes the cost queries unavailable. More than
`u128::MAX` grants disable only the combined execution quote. The lower-level
`measure_serial` and `measure_indexed` methods leave the caller responsible
for keeping the same program, private streams, registry and adjacent
receipts. A matching credit count alone cannot establish that provenance.

## Admission and reporting

| Remote operation | Prepaid credits | What the service counts |
| --- | ---: | --- |
| `read` | 2 | Every funded prefix request, including repeats |
| `register_pair` | 2 | Every funded attempt, including duplicates |
| `submit_bytes` or typed submission | 110,580,000,000,001 | Every funded attempt, including invalid or rejected requests |

An out-of-range remote index or insufficient credit closes the service
without a reply. An empty in-range slot on submission or a duplicate
registration returns `Invalid`. A malformed proof on an occupied slot
receives a paid negative decision. Local proving consumes no remote
credit. Set transport and memory limits independently. In particular,
a raw oracle read costs two credits regardless of buffer length.

[`work()` and the reports](../pcs/src/v13/work.rs) have different units.

* `work()` counts funded calls and traffic. `installations` counts fresh
  registrations, including those with no proof yet. A `Volume` represents
  `high * 2^64 + low`.
* `work_bound()` reserves for one key setup, paid remote calls and one
  successful local proof per fresh registration. It includes logical
  oracle traffic and proof bytes. Failed local proofs are excluded.
* `capped_work()` bounds private sampling and transform work, including
  failed attempts. It returns `None` for an uncapped registry. With `r`
  fresh registrations and allowance `c`, reserve for at most `r + c`
  local starts and `2*r + c` PBS evaluations. The separate
  `private_work_bound` and `transform_work_bound` methods take a proposed
  limit for planning and do not enforce it.
* `capped_oracle_work()` includes mining and failed local attempts.
  `capped_work_bound()` adds the public and key work. Use
  `capped_resources()` to read all reports together. The aggregate totals
  already include their component reports.

These are logical operation bounds. They omit costs such as CPU
instructions, memory allocation, thread scheduling and network framing.
Treat the security estimates as conditional on the hash, sampling and
implementation assumptions described in the companion FormalProof4FHE
guide `docs/RegisteredV13Service.md`.

## Reproduce the checks

```sh
cargo test --locked -p pcs --test v13_service
cargo test --locked -p pcs --release --lib v13:: -- --include-ignored
cargo test --locked -p pcs --release --test v13_service -- --include-ignored --test-threads=1
```

The second command includes the full-size registered jobs and independent
coefficient-domain comparison. The last command checks serial and indexed
two-record replay, empty input and denial at the last contact. On builds
with unwinding it also checks failed and interrupted private draws. Allow enough
memory for the commitment trees.
Run `scripts/check-whir-v13-service --source ../HasteBoots` from
FormalProof4FHE to check the matching extraction, adapters and Lean proofs.
The [development record](round7-deferred-prover.md) gives individual
proof obligations and cost breakdowns.
