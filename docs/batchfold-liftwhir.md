# Experimental sparse BatchFold opening for HasteBoots

Use `--batchfold` to try a non-hiding variant of the v13 main opening.
It changes the proof and Fiat–Shamir transcript. The default v13 and v14
profiles keep their existing openings. **No bit-security rating applies
to the experiment.**

## What transfers from Batch, Pack, and Prove

[Batch, Pack, and Prove](https://opencryptology.org/2026/2878)
(also in `refs/2026-2878.pdf`) reduces evaluations at different points
to one common point, then batches authentication. Our adaptation accepts
the more general ordered matrix functionals used by HasteBoots, including
transposed NTTs. LiftWHIR authenticates the result. The original
commitments remain unchanged in construction.

The public lists of requested tables already give us the support of the
stage-to-row relation. We iterate those lists and the corresponding physical
rows directly. This borrows the sparse representation idea from Section 6.
There is no private wiring oracle and hence no separate SparsePack index
argument. Similarly, we can use the coefficient representation directly
because the committed rows are already over the base field. This avoids
constructing a second oracle for unpacked values. We retain the current
field-based decomposition and lookup arguments. The CKKS range proof,
ring-native GKR and replacement of LiftWHIR with BaseFold would each
change additional relations and require separate security analysis.

## Reduction

The setup selects the profile before the prover starts. The experimental
suite string changes the parent profile digest and a marker changes the
main PCS context. The verifier checks the expected proof variant from its
own parameters. The new enum variant comes last, preserving the previous
variant numbers. The ordinary parameter encoding omits the new marker.

1. Keep the original layout checks and top-variable folds. Bind the
   ordered queries, table indices, public outputs, virtual NTT metadata,
   layouts and physical evaluations. Sample the existing lane challenge
   $\gamma$ and a separate row challenge $\rho$.
2. Number **requested** occurrences $i$ in stage, table-list, physical-row
   order. Let $a_i$ be the physical row and $s_i$ its stage. Compress the
   supplied query lanes of that occurrence in query-major order with
   powers of $\gamma$ into $y_i$. The existing weight builder gives the
   corresponding vector $W_s$ for each stage.
3. Set $A_s = \sum_{i:s_i=s}\rho^i a_i$. Check

   $$
   \sum_s\sum_{b\in\{0,1\}^d} A_s(b) W_s(b) = \sum_i \rho^i y_i .
   $$

   The two factors are multilinear extensions **separately**. Their
   product has individual degree at most two. Each round sends the
   constant and quadratic coefficients. For running claim $S$, recover
   the linear coefficient as $S-2c_0-c_2$. Absorb the two coefficients
   and round index before drawing that round's variable.
4. At the resulting point $r$, the prover sends one evaluation per
   physical row. The verifier evaluates each $W_s(r)$ from the queries,
   recomputes the sparse linear combinations of the row evaluations and
   checks the terminal equation. LiftWHIR binds the common-point claims
   before its DEEP challenges and authenticates them with the single
   weight vector $\operatorname{eq}(r,\cdot)$.
5. The prover computes each common-point evaluation from the packed
   row. The first ten bits at native size select one coefficient in a
   1,024-word polynomial. Higher bits select the polynomial. It takes
   the dot product with the low equality vector in each block and
   combines the results with the high equality vector. The full shared
   vector is still materialized once for LiftWHIR authentication.

For the measured six-stage, 186-row layout the native stage counts are
54, 96, 54, 54, 36 and 12 physical rows. This gives 306 requested
occurrences and $6\cdot186-306=810$ missing evaluations in the old proof.
The experiment replaces the 810 extension elements with 186 openings
and 36 coefficients across 18 rounds. At 32 bytes per element the saving
is 18,816 bytes before vector framing and variations in Merkle paths.

## Proof boundary

`FormalProof4FHE/HasteBoots/WhirBatchFold.lean` proves the packed
block identity, sparse aggregation, commutation with folding, round
compression, honest sumcheck completeness, the terminal identity and
recovery of the compressed row claims given correct authenticated
openings and no challenge hitting a nonzero discrepancy polynomial.
For fixed prefixes the number of exceptional row challenges is at most
305 at this geometry, and at most two per quadratic round.

A deployment proof still needs the lane reduction, adaptive ROM
accounting for these messages and challenge labels, linkage to actual
authenticated rows, and Lean-to-Rust correspondence. The existing
fixed-budget soundness theorem applies to its original verifier. A v14
adaptation would have to hide the new intermediate messages and include
their joint leakage in its simulation argument.

## Reproduction

From the HasteBoots checkout, build once and run the paired comparison.

```sh
CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --locked --release -p vfhe --features pcs/lift-codeword-cache \
  --example native_whir_pbs_benchmark
python3 tools/bench_batchfold.py --pairs 10 --threads 20 > /tmp/batchfold.csv
cargo test --locked --release -p pcs --lib batchfold
```

The runner alternates the two orders. Each process generates a native
NAND trace, proves it, serializes and decodes the proof and verifies it.
Proving time excludes preprocessing, trace generation and verification.

## Native results

[Ten alternating pairs](batchfold-comparison.csv) ran from the same
release executable at commit `694ce02` with 20 Rayon threads on an
Intel Core i9-9900X after the Lean budget check finished. All proofs
verified. The table gives medians per profile. The benchmark prints
individual timings to the nearest 0.01 s.

| Metric | v13 | Experimental BatchFold |
|---|---:|---:|
| Preprocessing (s) | 0.630 | 0.640 |
| Proving (s) | 2.005 | 2.040 |
| Main opening within proving (s) | 0.435 | 0.460 |
| Verification (s) | 0.055 | 0.055 |
| Serialized proof (bytes) | 1,182,942 | 1,167,902 |
| Peak RSS (MiB) | 4,282.6 | 4,285.0 |

The proof shrank in every pair, with a 1.27% reduction between profile
medians. The main opening took longer in every pair. The median of
paired proving time differences was +0.04 s. Keep v13 as the default
for proving speed and correspondence. These measurements are specific
to this workload and shared host. An [earlier six pairs](batchfold-concurrent.csv)
overlapped the Lean check and showed noisier timing. Those 12 proofs
also verified and the size reduction held in each pair.
