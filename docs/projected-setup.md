# Projected setup and verification

The `hayate_codes` example implements an experimental weighted opening. For a reproducible benchmark, `recursive switching` and `recursive rotation` still use seed 470. The fixed seed does not instantiate the random setup in the security theorem.

## Fresh public weights

Use a new file name. The same file supplies both roles.

```sh
cargo build --release --locked -p pcs --example hayate_codes --features hash-audit
bin=target/release/examples/hayate_codes
"$bin" setup projected.bin
"$bin" recursive switching projected.bin
"$bin" recursive rotation projected.bin
"$bin" receipt switching chunked key.hpr projected.bin
"$bin" receipt rotation direct main.hpr projected.bin
```

The setup and recursive commands also work without the `hash-audit` feature. The receipt command logs an honest test case, including setup hashing, bincode proof bytes, verifier hashes and every eight-byte challenge read. It omits prover computation. The proof, message and statement in the example are test fixtures.

`setup` reads the operating system's random source in blocks of at most 2,048 words. It interprets each consecutive eight bytes as a little-endian unsigned integer and discards values at least \(2^{64}-2^{32}+1\). It stops once it has written 8,495,104 canonical words. An I/O failure stops the command. Discard any incomplete output file.

## File format

The 67,960,832 bytes contain only the six arrays in this order. Offsets count words from zero. Each row stores the free coefficients in increasing window order. The coefficient at position zero is always one and is implicit.

| Role | Row length | Rows of projection weights | Words per row | Start | Words |
| --- | ---: | ---: | ---: | ---: | ---: |
| Switching | 2,048 | 8,192 | 7 | 0 | 57,344 |
| Switching | 256 | 2,048 | 8 | 57,344 | 16,384 |
| Rotation | 262,144 | 1,048,576 | 7 | 73,728 | 7,340,032 |
| Rotation | 16,384 | 131,072 | 7 | 7,413,760 | 917,504 |
| Rotation | 1,024 | 16,384 | 8 | 8,331,264 | 131,072 |
| Rotation | 128 | 4,096 | 8 | 8,462,336 | 32,768 |

The loader checks the entire file, including the unused role. Each role reconstructs its schedule and roots locally and hashes its own header and arrays under `hayate/prs/setup/v1`. Distribute the expected setup independently of any proof. Parsing and hashing alone cannot establish uniform generation or prevent selective resampling.

In FormalProof4FHE, `HayateSwitchIndependent` proves the ordering and uniform distribution under independent ideal bytes. `HayateSwitchFresh` states the binding and extraction bounds in the shared ideal byte oracle model. These results do not certify the OS random generator, a concrete SHAKE implementation, or the compiled binary.

## Complete bootstrapping comparison

The opt-in `projected-pbs` feature replaces both the rotation LiftWHIR
and switching WHIR openings, including the evaluation-key and witness
commitments. The ordinary executable and its proof format stay available.
The benchmark runs encrypted NAND gates with the paper's degree-six
Goldilocks extension, SHAKE256 with 512-bit digests, N = 1,024, LWE
dimension 728, width eight, blowup four, unit columns and no proof of work.
Both backends use the same physical row extraction, NTT claims and
BatchFold reduction. The ordinary run uses the 254-draw initial schedule.
The projected run uses the six weight arrays above, with 210 initial
draws per role and the recursive schedules in
[`setup.rs`](../pcs/src/projected/setup.rs).

From the repository root, in Bash on Linux with Python 3.11 or later,
select eight distinct physical cores on the local machine. Each backend
gets its own process. A single public file is reused across proof pairs.
The runner creates a new output file and refuses to overwrite one.

```bash
set -eu
out=$(mktemp -d)
cargo build --release --locked -p pcs --example hayate_codes
target/release/examples/hayate_codes setup "$out/weights.bin"
cargo build --release --locked -p vfhe --features projected-pbs --example projected_pbs
exe=target/release/examples/projected_pbs
python3 tools/bench_projected_pbs.py "$exe" "$out/weights.bin" "$out/paired.csv" \
  --cpus 0-7 --threads 8 --pairs 12 --gates 1 2 4 --repeats 5
```

For one pair, substitute `--pairs 1 --gates 2 --layouts 17`. To test
one backend directly, use `"$exe" projected 17 2 42 5 "$out/weights.bin"`
or `"$exe" whir 17 2 42 5`. The numeric arguments are layout, number
of independent gates, public fixture seed and number of repeat checks.
The seeds are for measurements only. Never use these keys in a deployment.

To retain encoded rotation rows for **both** protocols, rebuild with
`--features projected-pbs,pcs/lift-codeword-cache`. With the default
settings, large projected trees are hashed in batches on hosts with
streaming SHAKE support. Otherwise the encoder hashes all rows together.
Both paths discard the rotation codewords and reconstruct the sampled
windows from the retained rows at opening. The cache changes the work
and peak memory, while leaving the wire format unchanged.

### Reuse a prepared key

To measure a verifier handling many different proofs, keep the same
binary and weight file as the first command above. For instance, this
runs four key pairs with 32 distinct two-gate batches per backend and key.

```bash
python3 tools/bench_projected_pbs.py "$exe" "$out/weights.bin" "$out/reuse.csv" \
  --cpus 0-7 --threads 8 --pairs 4 --gates 2 --layouts 17 --repeats 5 --proofs-per-key 32
```

Each process preprocesses one key, advances the encryption stream
across batches and cycles through all four NAND inputs. It saves
the ciphertexts and encoded proofs in memory. It releases the
encryption keys and prover state before verifying the entire sequence
in order. Repeat passes and rejection controls follow the first pass.
The driver checks that both backends saw the same inputs at each
position and that all proofs within a sequence are distinct.

When `--proofs-per-key` exceeds one, the CSV adds `proof_index`
(starting at one), `proofs_per_key` and `through_ns`. The last is
elapsed time from the start of the first verification pass through
that proof, including building public statement views, decoding,
verifying, dropping the decoded proof and recording timings.
To include setup, add `profile_ns` and `preprocess_ns` **once**
to the last `through_ns` of interest. The driver repeats these
two shared costs in the rows for the key. The high-water RSS also
belongs to the process and includes all retained proof bytes.

### What each row measures

* `profile_ns` covers parameter construction. For the projected run this
  includes reading, checking and hashing the public file. File generation
  is separate. `preprocess_ns` covers preprocessing the public evaluation
  key. `setup_bytes` counts the serialized verifier material for this key.
  A projected verifier also needs the independent 67,960,832-byte file.
* `evaluate_ns` covers fixture encryption, NAND evaluation with traces
  and decryption checks. `prove_ns` measures one complete consuming
  prover call. `rotation_ns` is its rotation opening stage and `ks_ns`
  is the entire switching stage. Both are included in the total.
  `encode_ns` measures proof serialization and `bytes` counts the result.
* `decode_ns`, `verify_ns` and `wire_ns` contain a first check followed
  by the repeat checks on that proof. Every check decodes the bytes anew.
  The wire time includes decoding and complete PBS verification using
  the preprocessed key. It excludes transport and disk I/O. The decoder
  uses standard bincode, a 64 MiB decoder limit and full consumption.
  `peak_kib` is Linux process high-water RSS through the last check,
  including the prover. It cannot be interpreted as verifier-only memory.
* Key generation, fingerprinting and negative controls are untimed.
  The harness requires correct decryption, accepts the honest proof,
  and rejects a changed profile, changed output, decodable proof edit
  and trailing bytes. `instance` fingerprints all public NTT key
  coefficients and input and output ciphertexts. The driver checks
  that these match across each pair before writing either row.

### Scope of the experiment

The projected descriptor binds both setup digests and a new transcript
suite. The underlying WHIR specification supplies the matrix geometry.
`into_projected` accepts only the matching degree-six, blowup-four
BatchFold parameters. Its result cannot be passed back through the WHIR
factories. At the common BatchFold point the verifier folds a factored
equality tensor. It authenticates every key and witness tree in slot
order and combines claims in table order, using an independent scalar
for each physical row. This permits a total row count that is not a
power of two.

The joint opening has a different transcript and statement from the
standalone dense-weight experiment. The existing single-opening analysis
does not certify the joint protocol or the complete projected PBS verifier.
The new backend is experimental and makes no PQ128 claim.
