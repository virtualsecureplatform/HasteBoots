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
