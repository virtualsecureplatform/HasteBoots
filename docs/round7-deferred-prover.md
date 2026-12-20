# Round 7 deferred prover experiments

The prover computes independent stage weights in parallel. For each table it
collects only unqueried stages, evaluates their inner products together on
each physical row, then returns results in table, stage, row order. Protocol 13
borrows these claims during folding. Protocol 14 still assigns masks and
writes the transcript serially. Indexed Rayon collection preserves order.

Packed ZeroCheck now stores the equality weights for an n-bit suffix as two
tables of sizes 2^ceil(n/2) and 2^floor(n/2) per lane. For 20 bits this is
2,048 field elements in place of 1,048,576 per lane. Recovering a weight
takes one multiplication. The mixed table after the first challenge still
has full size. This storage calculation applies only to the unmixed weights.

## LiftWHIR opening costs

The v13 and v14 provers share two optimizations. Both leave the verifier,
query schedule, transcript format, masking draws and grinding difficulty
unchanged.

* For a single width-four query with at least 12 low variables, precompute
  the first eight matrix folds as four dot products per 256-cell block.
  The 32 KiB of Goldilocks weights are reused across all blocks and physical
  rows of the stage. When a virtual NTT fits in a block, transpose it onto
  the weights once. Larger NTTs and multi-query stages keep their original
  paths. In particular, the 16-query stage already shares prefix work.
* The optional `pcs/lift-codeword-cache` feature retains the codewords that
  supplied the grouped Merkle tree. Opening copies the selected columns
  from those rows, saving a second pass through encoding and FFTs. The
  default streams large groups to limit memory. Single-table commitments
  still recompute on demand. The extra live storage per cached group is
  the physical row count times the encoded row length times the field
  element size, plus vector metadata. It lasts as long as the prover state.
  Budget separately for each concurrent proof and retained setup.

To benchmark the high-memory configuration, run

```sh
cargo run --release --locked -p vfhe --features pcs/lift-codeword-cache --example native_whir_pbs_benchmark
cargo run --release --locked -p vfhe --features pcs/lift-codeword-cache --example native_whir_pbs_benchmark -- --zk
```

Omit the feature flag for the lower-memory configuration.

### Native measurements

Medians from [36 full-size runs](opening-comparison.csv), six per cell,
on an Intel Core i9-9900X with 20 Rayon workers. Each round used a
different permutation of the three modes. Both protocols used SHAKE256-512,
N = 1,024, LWE dimension 728, width four, blowup four, 106 initial
queries and 18 grinding bits. Every proof verified.

| Version | Mode | Prove (s) | Main opening (s) | Peak RSS (MiB) |
| --- | --- | ---: | ---: | ---: |
| 13 | Baseline | 2.615 | 0.970 | 2,853 |
| 13 | Blocked, default | 2.570 | 0.925 | 2,837 |
| 13 | Blocked with cache | 2.100 | 0.465 | 4,290 |
| 14 | Baseline | 3.180 | 1.090 | 3,173 |
| 14 | Blocked, default | 3.125 | 1.040 | 3,161 |
| 14 | Blocked with cache | 2.635 | 0.560 | 4,589 |

The baseline used the paths at `4c2e6d0`. The comparison used one
temporary instrumented binary with runtime selection of those paths,
blocked evaluation and codeword retention. The shipped code selects
retention at compile time. The experiment used Rust 1.98.0, native CPU
instructions, `CARGO_PROFILE_RELEASE_LTO=false` and
`CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. No builds ran during this
comparison. The normal release profile enables LTO and uses one codegen
unit. Treat the percentages as local estimates.

The five single-query stages together fell from 97 to 56 ms in v13 and
96 to 58 ms in v14. The end-to-end improvement from blocking alone is
small relative to run variation. Caching cuts the total median proving
time by 19.7% and 17.1% relative to baseline, respectively, for about
1.4 GiB of additional peak RSS. Proving time excludes key preprocessing,
NAND trace generation and verification. Timings in seconds were printed
to two decimal places before taking medians. Proof sizes vary across runs.

In FormalProof4FHE, `MatrixQuerySplit.foldAll_eq_block_dots` proves the
ordered matrix identity. `WhirCodewordCache.openings` proves that
distributing the flat list of encoded rows by table height preserves
every read of those rows. The latter uses the same encoder input,
including the original masking tail. Rust tests independently compare
blocked and direct evaluation, explicit and transposed NTTs, and cached
and recomputed column values. The source guard checks the cache routing.
These checks leave the full Lean-to-Rust correspondence obligation open.

### Protocol choice before correspondence

Keep the current protocol for the correspondence work. A full switch to
[BatchFold](https://opencryptology.org/2026/2878) would require a new
commitment argument and a mapping from CKKS ring arithmetic to this
PBS relation. [Boolean GKR](https://opencryptology.org/2025/717) needs
a costed Boolean representation for the current field operations.
The query-aware masks of [GoZK](https://opencryptology.org/2026/2019)
would require a fresh analysis of all joint, adaptive observations
in v14. None of these papers gives an immediate reduction in the
measured opening cost under the present proof. The new optimizations
reuse existing matrix and codeword computations.

The [sparse BatchFold experiment](batchfold-liftwhir.md) keeps LiftWHIR
and changes the main deferred opening in a separate non-hiding profile.
The security budget below excludes this experimental verifier.

## Security scope

[Soundness with public data derived from the parent](#soundness-with-public-data-derived-from-the-parent)
gives the 80-bit classical random-oracle theorem for the modified Lean
verifier, including adaptive scalar prequeries, and its deployment limits.

The default stays at 106 initial queries and 18 grinding bits. The benchmark
accepts `--pow17` for classical Protocol 13. Halving expected nonce attempts
per grinding step does not imply a comparable change in total proving time.
The exact rational comparison in FormalProof4FHE places 17 bits below the
2^-129 error cutoff. At 16 bits the bound exceeds that cutoff, which alone
does not imply an attack.

The parameter comparison above is distinct from the probability of
failure across repeated oracle queries. [Extraction using one
execution](#extraction-using-one-execution) describes the `2^-81`
bound, the size limits and the prelude check for that theorem.

In the sibling FormalProof4FHE checkout, run

```sh
scripts/in-container lake build FormalProof4FHETest.HasteBootsWhirRoundsAudit FormalProof4FHETest.HasteBootsWhirMachineAudit FormalProof4FHETest.HasteBootsDeferredAudit FormalProof4FHETest.HasteBootsNoPow
```

* `HasteBoots/DeferredProver.lean` proves the field identities for split
  weights, mixing, and transposed batched sums with masks.
* `HasteBoots/WhirRoundState.lean` follows the state-function approach of
  [ePrint 2025/1993](https://eprint.iacr.org/2025/1993). It derives global
  coverage and per-observation bounds from endpoints and disjoint prefix
  histories with bounded bad-answer sets. Only distinct unseen byte
  coordinates contribute entropy.
* `FormalProof4FHETest/HasteBootsNoPow.lean` checks the parameter ledger and
  conditional random-oracle work bounds. The 17-bit result requires its own
  coverage and flip estimates.

## Machine reduction and remaining obligations

`FormalProof4FHE/HasteBoots/WhirMachinePrefixes.lean` derives the partition
from the actual execution logs of `OracleMachine.take` for a countable tape
space with measurable singletons. The observation budget Q counts start,
read and hash commands. A suspended run has no accepting decision. A
completed run retains its decision. The label on suspended states must be
supplied for the protocol under analysis.

The two work theorems use the Round 7 error ledgers. For a false statement
the initial label must be negative and the machine must exclude immediate
acceptance. Each reachable negative prefix needs one of three proofs.

* A cached or deterministic step preserves the negative label.
* A fresh hash can flip the label only by matching a previously observed
  digest. The number of targets is bounded by the prefix length.
* The count of fresh answers that can flip the label is small enough for
  the protocol ledger. The answer space excludes every cached coordinate.

## What the round proofs establish

The Lean files below are in `FormalProof4FHE/HasteBoots` inside the
FormalProof4FHE checkout. The rounds audit checks their axiom dependencies.

### Grinding and queries

`WhirJointQueries` models the raw little-endian nonce in the grinding input
and the variable-length encoded nonce in the transcript. It counts the
joint event of passing the grinding test and drawing only allowed indices.
The sampler draws with replacement, masks each 64-bit word and sorts and
deduplicates the results. Repeated indices do not reduce the exponent in
the probability bound for this event.

`WhirNonceSearch` charges each nonce on first access to either relevant
input, including partial reads in either order. `WhirSharedShake` proves
the result for a single ideal XOF shared by grinding and transcript queries.
The 51-byte grinding input and longer framed query input are distinct.
For one fixed transcript and 32-byte seed, a fixed agreement set of
fraction at most a, t draws and b in {17, 18}, the probability of passing
grinding and sampling only fully agreeing blocks is at most

    (Q + 1) × a^t / 2^b.

Q counts machine observations. The extra trial covers the final output
nonce even if neither input was observed. This adaptive bound fixes the
seed before the search. A separate fresh-trial result handles seed
sampling. Combining searches across adaptive transcript prefixes remains
open.

### Interpolation and folding

`WhirInterpolation` proves the first-order interpolation step in
Proposition C.2 of `refs/2026-2056.pdf` from the certificate inequalities.
`WhirLine` extends the construction to received words affine in a challenge,
removing common factors so the coefficient vector stays nonzero at every
challenge. Every sufficiently close low-degree polynomial satisfies the
resulting equation.

`WhirClassicalRounds` checks all 17 classical schedule entries, including
the Protocol 14 masked first round and final auxiliary round. It checks
the numerical inequalities for Lemma C.1. The arithmetic helpers `list_cap` and
`exceptional_cap` accept the corresponding mathematical estimates.
For candidates outside the interpolation solutions,
`outside_search` derives the whole-block sampling bound above using the
schedule's query count, block layout and 18-bit grinding.

### Fixed-word list size

`WhirCounting.gold_list` derives the fixed-word list cap from a geometric
property of regular solutions. It constructs the polynomial in X, Y₀ and
Y₁ from the interpolation vector and proves that the vector can be recovered.
It splits the solutions by successive Hasse derivatives in Y₁, counts the
ordinary tail by polynomial roots and adds the regular-stage contributions.
`limits` checks that all 17 entries have derivative degree at most 21,
so Goldilocks characteristic suffices for the derivative split.

`WhirTaylor.gold_list` discharges the `Geometry` hypothesis for the
Goldilocks schedules. This hypothesis asks for a cover of the regular
solutions by families of bounded total degree. For each family of weight
w, a condition P(x) = y must hold everywhere on the family or at most
w times. `incidence` proves the agreement count from that property for
any received word at distinct evaluation points. The cover construction
is proved below. For lines of received words, `WhirOrdinary.gold_full`
also bounds the number of exceptional challenges for all 17 schedules.

For the final auxiliary round, `aux_last_list` bypasses the cover entirely.
At 16,384 distinct points, at most 163 polynomials of degree below 128 can
each agree with a fixed word in at least 1,489 positions. The proof counts
pairwise intersections of agreement sets and applies Cauchy–Schwarz.
This shorter argument applies only to a fixed word.

### Correlated agreement across rows and folds

`WhirAgreement` derives the transfers in Sections 6.1–6.3 of
`refs/2026-2056.pdf` from a scalar line estimate. For each eligible
set of columns, membership in a submodule means some degree-bounded
polynomial agrees on those columns. The exceptional set works for all
column sets and candidate polynomials at once.

* `interleaved` selects one projection that preserves every bad challenge.
  The exceptional count is independent of the interleaving width.
* `gold_affine_full` treats an offset plus an arbitrary number of rows
  with independent uniform coefficients. With q the field size, the
  line-to-affine transfer costs a factor q/(q−1). The strict inequalities
  checked by `all_spare` for all 17 entries leave room for this factor
  within `errBeyondJohnson`.
* `gold_tensor_full` treats h successive binary multilinear folds, with
  a shared scalar at each layer. The resulting bound is at most h times
  `errBeyondJohnson`. Both full-agreement theorems reconstruct the
  polynomial and prove equality of the entire agreement set with the
  simultaneous agreement set of the witnesses.

`scalar_of_graphs` connects the normalized first-order interpolant to
the scalar line estimate. Each position outside a graph's common
agreement set produces at most one accidental scalar. Lean counts these
scalars and combines the three error terms with exact denominators.

### Finite incidence and ordinary solutions

`WhirIncidence.graphs_of_sections` derives `GraphEstimate` from local
geometric conditions in `Sections`. For a family of solutions, a proper
slice consists of the members satisfying a column equation that fails
somewhere in the family. Lean counts incidences between members and
columns, allowing overlapping families with a total degree budget.

* `reconstruct` shows that two distinct solutions sharing more than D
  column equations determine an affine graph containing every solution
  of degree at most D satisfying those equations.
* `graph_count` bounds the number of regular witness graphs from proper
  column slices. `off_count` bounds the number of remaining challenges
  by applying the incidence argument twice, to surfaces and their curves.
* `peak` bounds the exceptional specializations of the leading coefficient
  by Z. `split` sends solutions to a regular derivative stage or to the
  ordinary equation, including when specialization lowers the degree.
* `ordinary_graph_count` separates any b+1 distinct affine graphs at a
  single challenge and applies the polynomial root bound. For ordinary
  degree bound b = 0, `ordinary_bound` needs no geometric input.
  `sizes` verifies Z + (J+1)² is below the quartic Goldilocks field size
  for all 17 schedule entries.

`WhirIncidence.gold_scalar` takes `Sections`, which includes a separate
cover of regular witness graphs. The following reduction removes that
cover when the fixed-word geometry is available.

### Counting witness graphs with the fixed-word proof

`WhirFiber.gold_scalar` uses `WhirCounting.Geometry` and
`WhirFiber.Residual`. The former is the same hypothesis used for
fixed-word lists. Lean constructs the partition into eligible solution
graphs and remaining points in both the ordinary and regular cases.

For a derivative stage i, an eligible regular graph solves the stage
equation at every challenge and is regular somewhere. Restricting the
derivative of this equation to the graph gives a nonzero polynomial in
the challenge of degree at most Z. For t such graphs, at most tZ + t²
challenges can cause a singularity or a collision. If there were too
many graphs, `branch_count` could pick a subset just one above the
allowed count and specialize it at a single challenge avoiding all
these exceptions. The resulting distinct polynomials agree with one
word on at least L columns each, contradicting the fixed-word bound.

The fixed-word degree allowance uses the certificate order B. When the
actual order d is smaller, `WhirIncidence.allocate` charges the preliminary
exceptions against unused capacity in the joint bound at B.
`WhirFiber.sizes` checks the field size and this inequality for every
d < B in all 17 schedule entries. These steps preserve the existing
exceptional-challenge bound.

The fixed-word curve cover is proved below. The sharper estimate in
`WhirFiber` takes two hypotheses. For positive ordinary degree b, `Tail`
requires a degeneracy set of size at most (2b−1)Z and a curve cover
outside that set and the ordinary solution graphs. For d > 0, `Joint`
requires a surface cover outside the regular solution graphs. The
degree budgets, bounds on proper slices and bounds for pieces contained
in high-agreement graphs (`thin`) are part of those hypotheses.
`WhirOrdinary` bypasses both hypotheses for the scheduled bounds.

### Plane intersections and fixed-word covers

`WhirPlane.intersection` bounds the number of distinct common zeros
of a prime plane polynomial and a second polynomial it does not divide.
The two degree conventions give the following bounds.

| Bounds on the two polynomials | Maximum number of common zeros |
| --- | --- |
| Separate variable degrees (a,r) and (b,c) | ac + rb |
| Total and second-variable degrees (a,r) and (b,c), with c ≤ b | ac + r(b−c) |

The proof uses interpolation on a finite set of distinct points and
rank–nullity for the linear map (u,v) ↦ pu−qv. Primality identifies
the kernel as multiples of (q,p). Counting the allowed monomials gives
the bounds over the original field. `cover_chart` factors a nonzero
equation and adds the costs of the prime factors. On each factor, a
test polynomial either vanishes everywhere or passes the intersection
bound.

`WhirPlane.geometry` applies the second bound to the fixed-word proof.
For an embedding φ of F[X] into a field E, the candidate P maps to
(φ(P), φ(P′)). Lean proves injectivity, constructs the equation from
the Hasse derivative of the interpolant and proves its nonvanishing
and degree bounds. At stage i the resulting intersection allowance is
exactly `WhirCounting.fiber`.

`WhirPlane.Taylor` asks for a polynomial in
these two coordinates testing P(x) = y on regular solutions. With
τ = 2D−3, it must have total degree at most b = 1 + τ(J−i−1) and
second-variable degree at most min(b, τ(B−i−1) + D).

### Taylor reconstruction on regular solutions

`WhirTaylor.reconstruction` proves the required test exists. The two
coordinates are the polynomials P and P′, embedded in the fraction
field of F[X]. Write S for the partial derivative of the stage equation
with respect to the second coordinate. Regularity gives S ≠ 0 after
substitution. Differentiating the equation expresses S P″ in terms of
the two coordinates.

`scaled` implements differentiation along a solution while clearing one
factor of S. For each l ≥ 2, `numerator` constructs an expression for
S^(2l−3) P^(l), where P^(l) denotes the l-th derivative. `padded`
brings all derivatives to the same denominator S^τ. The Taylor sum
about X, evaluated at x, then tests P(x) = y with the degree bounds
above. `sizes` and `factorial` justify every factorial inverse for all
17 entries, including the 228 extra coefficients in the masked round.

`WhirTaylor.gold_geometry` supplies the cover for fixed words and for
the regular graph count. `WhirTaylor.gold_scalar` retains the two parts
of `WhirFiber.Residual`.

### Ordinary solutions without a geometric hypothesis

`WhirOrdinary.ordinary` handles the leading equation in the message
variable. The exceptional set from `peak` covers at most Z challenges
where the equation can vanish identically. At every other challenge,
`split` puts each root into a regular Hasse derivative stage. This uses
J below the field characteristic, verified by `sizes`.

The two plane coordinates are now the constant challenge z and the
polynomial P. For S the derivative of the stage equation in P, Taylor
reconstruction of the l-th derivative of P uses the denominator S^(2l−1)
for l ≥ 1. Write t = Z + J and M = 1 + (2D−1)(t−1). The equation
has total degree at most t and the test P(x) = f(x) + z g(x) has
total degree at most M. The plane intersection argument gives a
cover of cost at most tM per stage.

`thin_of_off` restricts the original equation to an affine graph. Its
degree in z is at most t, so a graph that does not solve the equation
identically contains at most t of the remaining points. The cover
assigns at least M ≥ t to each prime factor. This proves the required
bound even for pieces contained in a high-agreement graph.

### Joint solutions and the scheduled line bound

`WhirSpace` works with separate degree bounds for three variables.
For degree boxes a, b and c, write mix(a,b,c) for the sum of
aᵢ bⱼ cₖ over the six permutations (i,j,k) of the coordinates.
For a prime polynomial p and a polynomial q not divisible by p,
`section_bound` bounds the total number of selected points on proper
sections of the components of p = q = 0 by mix(a,b,c). Here a and b
bound p and q, and each component can use its own test of degree box c.

The proof compares two dimension bounds. Multiples of p and q, with
their common multiples counted once, give an upper bound on the
quotient dimension in a degree box. Interpolation at the selected
points, component separators and powers of the tests give a lower
bound. Comparing growth rates gives the section bound. `line_test`
handles components contained in affine graphs.

`WhirJointGeometry.stage_cover` maps (z,P) to (z,P,P′) over the
fraction field of F[X]. At derivative stage i the equation has degree
box a = (Z,J−i,B−i). With τ = 2D−3, Taylor reconstruction gives the
test P(x) = f(x) + z g(x) degree box
c = (1+τZ,1+τ(J−i−1),τ(B−i−1)+D). The stage costs mix(a,c,c).
`joint` sums these costs over i < d to bound the exceptional challenges
outside the witness graphs.

`WhirOrdinary.gold_extra` combines this bound with the ordinary exceptions
and accidental agreements on witness graphs. The budget reserves one
additional exceptional challenge per graph for a linear claim check.
`gold_full` specializes to empty additional sets. `all_checked` verifies
the strict bound below n²·2³² for all 228 schedule and derivative-order
combinations across the 17 schedules. This suffices for the existing
budget without proving the sharper estimates of Lemmas 4.3 and C.1.
`gold_line`, `affine` and `folds` need no geometric hypothesis.
For arbitrary evaluation points they require distinctness.

### Bit-reversed evaluation domains

`WhirDomain.checked` derives distinctness from the half-power check in
`pcs/src/whir.rs`. For a round with b domain bits after s squarings,
the check w^(2^(b+s−1)) = −1 gives initial order 2^(b+s). Squaring s
times gives order 2^b. The 64-bit index reversal permutes the exponents
below 2^b, and the embedding into the quartic field preserves distinctness.

`WhirDomain.scheduled` proves the line bound for every scheduled round
both for the checked Goldilocks root tower and for any initial root
passing the half-power check with the corresponding domain size.
The latter avoids assuming that the Rust backend chooses a particular
primitive root. The arithmetic proof does not verify execution of the
Rust parameter checks or the FFT.

### Sequential LiftWHIR row challenges

Rust requests one scalar per row using `LiftWHIR row fold r` or
`LiftWHIR multi-root row fold r`. For a fixed label and profile,
`WhirRowSearch.correlated` bounds the probability of any failed row
agreement transfer in Q mixed-oracle observations by

    Q × (n²·2³² − 1) / goldExt4Size.

This bound covers every row count and every close polynomial for one
fixed domain, certificate and mapping from transcript prefixes to
accumulator and next row. The mapping must be fixed before sampling
the oracle. At a particular prefix the next scalar can affect all
agreement sets simultaneously. If a final accumulator belongs to a
code subspace and a row does not, consider the last such row. The
subsequent rows lie in that subspace, so the accumulator immediately
after that row already belonged to it. This gives a scalar line
exception at that request. If all rows belong, the initial offset must
also belong. This argument avoids assuming independent uniform
challenges after conditioning on the final transcript.

`Chain` passes each completed typed request's returned transcript to
the next draw. It requires each request's observations to occur in
the machine log. `read` proves that completion entails a positive read.
`charge` counts the first exposure of each stream, including earlier
digest probes and reads at other offsets. No extra row-count factor
is needed because Q already counts the observations of the execution
including verification.

### Recovering the row accumulator

`WhirRowReplay.correlated` proves the same bound for a zero initial
accumulator given a fixed initial transcript length L and a table of
rows indexed by the initial transcript bytes. It removes the need for
an accumulator supplied at every prefix. The initial bytes, number of
rows and polynomial candidate can vary within the same event.

Every completed typed request extends the transcript by a fixed number
of bytes. The receipt contains a 16-byte length and 64-byte digest
regardless of how many coefficients were rejected. Removing successive
extensions recovers the earlier stream inputs. The auxiliary execution
replays their coefficient reads to rebuild the partial sum. It never
inverts a digest or reads a receipt stream. All replayed stream inputs
are strictly shorter than the current input. This preserves freshness
at first exposure, even if the machine probes later requests first.
The extra reads belong to the probability proof and do not increase Q.

`reconstruct` proves that for each completed chain, all sufficiently
large replay budgets recover the actual partial sums. `bound` takes
an increasing union over the budget at which recovery stabilizes.
No common retry cap is required. `transfer` proves that the recovered
polynomials combine to the candidate itself, and that their simultaneous
agreement set is exactly the candidate's agreement set.

`WhirRowReplay.affine` allows an initial offset word determined by the
initial transcript. It recovers a polynomial for that word as well as
for each row. The offset must be fixed before the draws. In particular,
this theorem alone does not handle the blinded OTP or combined tail
appended after the multi-root challenges in the masked verifier.

### False row claims and Boolean tables

`WhirRowClaims.checked` augments each word with a vector of claims.
One polynomial must both agree on the selected positions and satisfy
every claim under a linear map T. On a graph u + z v, suppose the
claimed vector is a + z b and T(v) ≠ b. Two distinct successful z
would give (z₁ − z₂)(T(v) − b) = 0, a contradiction. Thus the one
additional exception in `gold_extra` suffices for the entire vector.
This keeps the previous n²·2³² bound even with multiple evaluations.

`WhirRowReplay.bound` permits the subspaces to depend on the initial
transcript bytes. During replay the first L bytes select the original
linear map. `WhirRowClaims.correlated` recovers witnesses for the
offset and all rows with the correct individual claims, the same
simultaneous agreement set, and the specified polynomial combination.

`WhirBooleanRows` models the low-half/high-half subtraction in
`evals_to_monomial_coeffs_serial`. Both inverse identities hold on
the first 2^d entries. The dot product of a decoded row with the
Boolean equality weights at (z,z²,z⁴,…) is the monomial polynomial
evaluated at z when its degree is below 2^d. `batch` proves the
corresponding identity for adding a scaled DEEP table to the weights.
These are algebraic identities. The Rust memory layout, parallel
implementation and FFT still need refinement proofs.

`WhirBooleanRows.false_row` applies to certificates with k = 2^d.
Outside the same exceptional event, if any row or the initial offset
has no close polynomial satisfying its weighted claim and all its
DEEP claims, the folded word has no such polynomial either. This
conclusion concerns the simultaneous claims before gamma batching.

### Gamma batching and the masked tail

`WhirGamma.two` handles both adaptive DEEP batching challenges. For
each candidate let a, b and c be the differences between its weighted
and two DEEP evaluations and the corresponding claims. If
a + g b + h c = 0 despite a false claim, either c is nonzero and h
is uniquely determined by the earlier values, or c is zero and b is
nonzero and g is uniquely determined. There are at most 2³⁶ close
candidates. Each challenge contributes at most Q·2³⁶ / goldExt4Size.

The proof reconstructs the folded word at the first exposure of the
relevant stream. For the second gamma it also replays the first gamma.
These reads touch strictly shorter stream inputs and preserve freshness
even for out-of-order prequeries. The row chain fixes the first part
of the input. An arbitrary suffix can follow the rows before the first
gamma, including the combined tail and aggregate OTP.

For row length N = 2^d, `WhirMaskedTail` maps an inner candidate p
and a tail T of degree below j to P = p + X^N T. It proves that P
has degree below N+j, matches the original folded word at exactly the
positions where p matches the corrected word, and has the same weighted
Boolean evaluation. At a DEEP point z, adding z^N T(z) restores the
original equation. This accounts for both tail subtractions in sigma.
The candidate list bounds P directly, so the proof allows the tail
to depend on the row challenges. The case j = 0 requires T = 0.

`WhirLiftBatch.sound` combines these results. If the mask or any row
lacks a close polynomial satisfying all three claims, the corrected
word has no close polynomial satisfying the scalar sumcheck target
outside an event of probability at most

    Q × (n²·2³² − 1 + 2·2³⁶) / goldExt4Size ≤ Q / 2¹⁸³.

`scheduled` instantiates the multi-root implication at the initial
entries of the five schedules, including j = 228 for the masked main
entry. `single` covers the single-root path with one gamma charge.
These are per-instance bounds for fixed public dimensions and a fixed
mapping from initial transcript bytes to rows, claims, weights and
DEEP points. They cover the transition into the initial sumcheck.

`blinded` allows a supplied aggregate OTP after the row draws.
It isolates a precise alternative to a false inner claim. The supplied
OTP must differ from the mask pad plus the same linear combination of
row pads.

`WhirOtp` models the deferred linear check emitted in
`pcs/src/matrix_weighted/whir.rs`. The four mask coordinates are
followed by the terms for each physical row and stage. A term in row
i and stage s has its coefficient multiplied by tᵢ βˢ. Repeated
offsets are preserved. `recorded` proves that the expression formed
by reconstructing the coefficients and subtracting the right-hand side
as in `snarks/src/zk_aux.rs` vanishes exactly when all four coordinate
equations hold. `check_iff` identifies these equations with the required
aggregate OTP equality.

`authenticated` uses a zero residual to eliminate the OTP mismatch
alternative. The memory assignment, offsets and stage terms must be
fixed by the initial prefix.

### Auxiliary batch and OTP authentication

`WhirAuxBatch.sound` recovers all n linear equations, the masked gate
sumcheck endpoints and all sixteen cross evaluations from four correct
combined openings. `opened_checked` distributes the shared weight vector
over the four base-field rows to obtain these checks. The proof requires
the nonzero gate multiplier checked in `zk_aux.rs` and the two diagonal
identities in `Cross.Bound`. The blind slots and dummy anchor
contribute to the constant coefficient, so extracting the n higher
coefficients requires no promise that these slots vanish.

`WhirPriorScalars.charge` replays earlier scalar requests from the same
oracle at specified transcript positions. For fixed prefix lengths,
read plan and prefix-dependent data, the three challenges contribute
at most Q(n + 5 + 3)/|K| in total. The root fold and stage bounds use
one incorrect coordinate as a witness. For n ≤ 2048, `numeric` bounds
this contribution by Q/2^244.

`WhirAuxBatch.combined` uses the same query log for the auxiliary and
masked lift proofs. It derives the zero residual when the ledger contains
the OTP equation on the same memory. The lift adds Q/2^183. Applying
this result to Rust still requires proving the ledger and pad layout,
the diagonal identities, correctness of the combined openings and the
equation count for the numeric bound. The masked gate sumcheck below
uses the extracted rows. Actual tail openings still require verification.

Applying this theorem to the Rust verifier still requires binding the
committed rows to the initial transcript, establishing initial lengths
and log coverage, and budgeting the different labels and domains. Relating
the multilinear folds to the verifier's polynomial representation also
remains open.

### Shared multi-root sumcheck

`WhirSharedSumcheck.combined` replaces the four opening equalities
in the masked lift proof with a shared transcript and row binding
conditions. It covers the auxiliary caller with no blinded sigma
subtraction. The ZK mask occupies index four, including its claim.

* `unbatch` recovers each claim from the powers of eta.
* `rounds` handles the quadratic Boolean sum, Horner evaluation and
  adjacent-pair folding of both the row and its weights.
* `shift_back` recovers the previous weighted claim and all point
  equations. The OOD claim has exponent one. Repeated queries retain
  their own exponents.
* `suffix` proves the weight update for a shift term through the
  remaining alphas, using the squared point and accumulated equality
  factors in the final weight loop.

For one fixed replay plan and prefix-dependent state functions the
additional algebraic error is bounded by Q(4 + 2 + M)/|K|, where M
bounds the number of points in each shift. Each challenge label is
charged across the entire log. The auxiliary schedule has at most
106 queries per round, so M = 107 includes the OOD point. The
resulting contribution is at most Q/2^249.

The proof requires `Bridge` to identify consecutive rows once all
point equations hold and `Final` to identify the final polynomial
with the last folded row in addition to the verifier's dot-product
check. The fixed-seed reduction below supplies these identities under
explicit hypotheses on the opened blocks. The Rust instantiation must
derive the prefix data, including query indices and committed row
representatives, and show that the trace and weight reconstruction
match the verifier. The bound above excludes these remaining steps.

### Folded comparisons

`WhirCosetEvaluation.exact_fold` uses the low-bit reversal identity
for the 64-bit index to pair x with −x in each contiguous block.
The masked inverse exponent yields the reciprocal. The coset butterfly
on those evaluations gives the adjacent-pair Boolean fold at x².
Iteration gives the final evaluation at the bit-reversed block index
with the generator raised to the block size. `batch_shift` and
`batch_test` distribute eta batching across the block fold, including
the extension-field mask. `pow_eval` checks the final evaluation loop.

For fixed rows, challenges, seed and exceptional block set,
`WhirCosetEvaluation.bridge` and `terminal` derive `Bridge` and `Final`
from sampled block checks and the corresponding sumcheck trace.
The shift table may depend on the sampled indices. Outside the
exceptional blocks each queried block must open the chosen encoding.
For E exceptional blocks, 2^b blocks, d remaining variables, t draws
and grinding cutoff C, the error per search is bounded by
(Q+1)(C/2^24)((E+2^d−1)/2^b)^t. This includes adaptive nonce selection
and deduplication. A wrong candidate can agree on at most 2^d−1
of the other blocks by the polynomial root bound.

For example, `scheduled_bound` gives (Q+1)/2^200 for each of the four
auxiliary rounds if E ≤ 2^b/64 and C ≤ 2^7. This example does not
establish that arbitrary commitments meet that distance threshold.
The separate reduction below handles arbitrary received words.

`WhirCosetFold.folded_search` separately handles equality after folding.
Fix both block arrays before the challenges, with nonzero inverse points
and 2 invertible in the field F. For N blocks and k binary folds, at most
a fraction N × k / |F| of challenge vectors can hide any differing block.
Outside that set, the same search bound applies to folded comparisons.
This fraction is a probability bound for uniform challenge vectors.
Rust draws the scalars sequentially, with a new sumcheck message before
each draw. The following proof handles those steps separately.

### Proximity extraction from arbitrary words

`WhirFoldTransfer.combined` starts from an arbitrary received word
partitioned into blocks of 2^k entries. It proves the existence of a
Boolean row whose encoding agrees with that word at the certificate
threshold and whose k folds equal the proposed target on its entire
remaining cube. There is no input bound on corrupted blocks. This is
an existence guarantee. It does not single out a unique original row.

The proof transfers the full-domain line theorem to the folded
domain. Raising the points in a contiguous block to 2^k gives one
point. Interpolating on 2^d such points and lifting by substitution
identifies the full polynomial on 2^(d+k) nodes. The Boolean corner
values of the k folds then recover each matching block through the
invertible butterflies. Interleaving the recovered rows gives the
witness for the original word.

For one auxiliary round, the bound is Q/2^189 + (Q+1)/2^130.
`scheduled` checks the four parameter sets against their existing
certificates. The first term charges sequential sumcheck challenges
across the log. The second charges joint grinding and sampled positions
at 17 or 18 grinding bits, including a possible unqueried output.
The two terms use the same oracle. The proof requires the generator
half-power identity and the following links to an execution.

* `Draws` ties each remaining Boolean fold table to replay of the
  prefix and earlier scalar receipts at that alpha request.
* `covered` requires a fixed selector to recover the attempt at
  the last instant before the first digest or index probe, or at
  output if both remain unread. Recovery must hold for all sufficiently
  large finite auxiliary logs as described below. This includes the
  seed, nonce, received word, folding challenges and candidate target.
* `valid` checks grinding and equality on the sampled blocks of
  that word. The Rust instantiation must authenticate those blocks.

The per-round bound alone does not give an end-to-end security level.

### Candidate selection and the four auxiliary rounds

`WhirOodBinding.chain` runs backward from the final polynomial check
through the four auxiliary rounds with folding factors 2, 3, 3 and 1.
All rounds share one machine and oracle. `WhirFoldTransfer.fixed`
allows adjacent rounds to use the same list certificate at their
common commitment. The intermediate nodes carry a committed word,
weights and a claim. The proof chooses a witness for each node.

The out-of-domain (OOD) point follows the next root in
`verify_shared_multi_root_inner`. The list of close polynomials for
that root has at most 2^36 entries. With d remaining variables, at
most 2^72(2^d−1) points can make different list entries agree. For
d ≤ 13 the contribution is at most Q/2^170 per OOD draw label in
one transition. After excluding collisions, the OOD answer selects a
single target. The first-probe selector therefore only supplies the
ticket data, including that answer, the prefix, the earlier scalar
view and the previous word. The proof derives the target. The list
size multiplies the algebraic sumcheck and shift errors but does not
multiply the sampled query error.

`chain_numeric` bounds the four-round contribution by
Q/2^168 + (Q+1)/2^128. The conclusion is a close polynomial for the
initial combined word whose decoded row has the claimed weighted
sum. It is conditional on the block and shift traces for all close
candidates, replay and first-probe coverage, and the sampled values
coming from the specified words. The Rust instantiation still needs
to prove those links, including Merkle authentication and generator
selection. This bound excludes the authentication and eta reductions
below.

### Multiproof binding

`WhirMultiProof` models the ordered sibling scan, level and index
tags, and exact consumption of auxiliary hashes. The checker requires
strictly increasing indices and a single final root. Kernel examples
exercise paired leaves, a right sibling, missing and surplus hashes,
swapped leaves, duplicate indices and an incorrect root.

Given a root and a cache at commitment time, the proof fixes a word
before seeing the sample. At depth d there are at most 2^(d+1)−1
target digests. An accepted opening that disagrees with this word
implies a collision in the old cache or a new input hitting one of
those targets. The proof covers WHB1, WHG1 and WHE1 with fixed
shapes, retaining the raw 64-bit storage of field elements.
`bound_descriptor` handles the additional commitment to the grouped
tree, slot and size. `base_linked`, `ext_linked` and `ext_final` use
these opening checks to establish the sampled word relations.

`WhirMerkleCache.adaptive_openings` bounds the probability that any
accepted opening violates either the recovered descriptor or the
fixed word. For one commitment at positive depth d and Q machine
commands the bound is Q · max(Q, 2^(d+1)) / 2^512. The checkpoint
is the first prefix satisfying a predicate on the machine history,
defaulting to the final prefix. The context and public commitment
may depend on that prefix. No union over possible checkpoint times
or sampled leaves is needed.

The analysis reveals the first 64 bytes of each input at its first
nonempty stream read or hash, even for a partial read at an offset.
These extra bytes are available only to the proof. They leave the
machine history unchanged. Before the checkpoint, each fresh input
is charged against earlier digests. Afterwards it is charged against
the public commitment and the recovered tree. Both use the same
ideal SHAKE stream as transcript challenges.

`WhirAuthenticatedChain.combined` includes the authentication cost
for n checkpoints of depths 1 through 15 in the four-round bound.
It adds n · Q · max(Q, 2^16) / 2^512. For up to eight checkpoints
and Q ≤ 2^128, `auxiliary` bounds this addition by Q / 2^381.
The resulting event gives both the cache guarantees for all slots
and the four-round implication. `group_accept` and `ext_accept`
derive the opening premises from the corresponding verified proofs.

The query ordering, lookup and shared opening shapes are covered
below. Connecting the Rust execution still requires proofs about
serde correspondence, commitment checkpoints and actual hash
invocations. The four-round implication still requires its
transcript and algebraic premises.

### Ranking repeated WHIR queries

The multi-root WHIR and LiftWHIR prover and verifier use
`ranked_queries` in `pcs/src/whir.rs`. Each intermediate query
gets a draw number before sorting. The scan appends each distinct
block once and writes the position of that block back at the draw
number. The gamma loop reads the folded values through these ranks.
A repeated block shares its opening but contributes separately for
each draw. The final round only needs the sorted unique leaves.

For at most 256 draws with block numbers below `2^24`, the sort key
uses the high 24 bits of a `u32` for the block and the low eight bits
for the draw number. The fallback sorts full-width pairs.
`WhirRankedQueries.profile` checks the compact bounds for successful
draws with widths up to 24 and counts up to 256. This covers the
intermediate pairs (15, 106), (13, 78) and (12, 47).

`key_eq` and `decode_eq` check the bit-vector operations.
`sorted` and `compact_sort` prove correctness for any sorted
permutation. `correct` instantiates both branches with a concrete
sort. `rows` and `extension` connect the ranks to the authenticated
base rows, mask and extension openings. `found` rules out a missing
folded value on a successful exchange. `shift` proves equality with
the update used by the WHIR proof, including duplicate draws.

The proof models the algorithm and uses the order and permutation
properties of sorting. It does not verify the Rust standard library,
compiler, allocation or parallel execution. The Rust test
`ranked_queries_preserve_all_draws` compares both branches to the
previous sort, deduplication and binary search.

### Shared opening payloads

`WhirOpeningPayload` starts after decoding individual field elements
and digests. It models the four-root masked shared WHIR profile.
`parse_iff` checks that there are four base rows, each with one
four-element block per unique leaf, and one 16-element mask block
per unique leaf. `decode` checks the corresponding outer count and
width of `2^k` quartic elements for extension openings. The proofs
cover empty lists, duplicates in the original query sequence and
incorrect inner lengths.

`read_rows` and `read_extension` connect each draw to its original
nested list entry. `mask_lane` verifies the slice from `4*d` to
`4*(d+1)` used for each basis lane. The checks operate on lists
and leave path verification to the typed verifier. For each world
and observation log, `base_iff` and `ext_iff` equate successful
checks on nested lists with success on their typed openings.
This does not characterize the log on rejection. Rust serde,
allocation and the distinct physical row layout of LiftWHIR still
need separate correspondence proofs.

### Canonical shared proof bytes

`WhirProofBytes.codec` models the complete inner
`SharedMultiRootProof<Goldilocks, GoldilocksExtension4, Digest512>`
for the masked four-root profile. The outer protocol provides
multiplicities, gate messages, cross terms and flags separately.
The codec follows the Rust field order, including the mask before
the initial sumcheck and the final nonce after the last opening.
It tracks both eight-element intermediate extension openings and
the two-element final opening. The first intermediate round carries
no extension opening. Its sumcheck belongs to the next stage in the
Lean verifier.

Goldilocks uses the raw eight-byte little-endian word. The codec
preserves words above the modulus. Quartic elements have a length
prefix of four, whereas a sumcheck polynomial has three consecutive
quartic fields without an extra count. Digests take 64 bytes.
`read_prefix` leaves the caller's suffix untouched on encoded inputs.
`exact_read` additionally requires full consumption and identical
re-encoding, including minimal length headers.

`WhirWireRecovery.recover` and `inverse` relate these fields to the
typed verifier input. `WhirWireBounds.machine` proves that every
successful execution of the modeled continuation has a unique
canonical shared proof segment. This holds with any initial PCS
fields in the decoder template. The argument bounds all variable
vector lengths from the verification checks. There are at most
four base paths. Each Merkle level uses at most one auxiliary
digest per current entry and never increases the entry count.
The depth and distinct in-range leaves give a bound of
`32 * 2^32` auxiliary digests per proof, which fits a 64-bit count.

### Auxiliary batch and matrix proof bytes

The auxiliary caller in `snarks/src/zk_aux.rs` reads an untagged
`AuxBatchProof`. Its two roots also appear in the parent's finish
frame. `WhirEnvelope.batch` encodes those roots, the linear gate
claim, a vector of cubics, a fixed terminal array, 12 cross terms
and the shared proof. Each cubic and the terminal array have four
consecutive quartic elements. Only the vector has a count.

`WhirEnvelope.parent_machine` proves that an accepted modeled
execution has exactly one canonical auxiliary batch for its parent
if and only if the gate round count equals
`ceil(log2(max(4, num_gates)))`. The reader checks both roots and
the round count. The parent supplies a 64-bit gate count, so the
round count is at most 64. This describes mathematical padding.
The theorem does not justify overflowing native size arithmetic.
Earlier multiplicity messages and representation flags remain
external to this batch.

Separately, `WhirEnvelope.codec` handles all six matrix-weighted
`MultiRootProof` tags with runtime vector lengths. It preserves both
LiftWHIR DEEP matrices, optional extension openings, the optional
ZK opening and its tail quotient. Tag 4 carries an aggregate OTP
that the matrix verifier subtracts after eta. The auxiliary batch
has no such subtraction. The enum result covers serialization only.

From FormalProof4FHE run `scripts/check-whir-proof-bytes` with
HasteBoots in the sibling directory or pass its path as an argument.
The Rust example serializes and decodes a 5,607-byte shared proof,
six matrix proofs and a 6,562-byte auxiliary batch. Lean independently
encodes the same data, compares all 30,721 bytes and checks boundaries
and rejection cases. The examples exercise integer width transitions
and raw field words near the 64-bit limit. They are serialization
fixtures with no claim of cryptographic validity.

The unique spelling result concerns the exact Lean reader. Ordinary
serde prefix decoding can consume a different amount of input.
Equivalence for all native deserializer inputs, resource behavior,
the enclosing SNARK and LiftWHIR verification remain outside this theorem.

### From one eta batch to five polynomials

The shared verifier uses the coefficients 1, η, η², η³ and η⁴ for
four base words and the mask. The challenge is a single extension
field element. The independent-coefficient affine theorem would not
justify this step.

`WhirEtaInterpolation.quartic_interpolant` allocates four times as
many coefficients to each source and constraint in the line
certificate. A jet of order r costs 4r. This scales both sides of
the strict dimension inequality by four and gives challenge-degree
budget 4Z+3. Normalization keeps the interpolant nonzero at every
specialization.

`WhirEtaAgreement.common_bound` handles families with more than D
common columns. If one word lies outside the restricted code, a
linear functional that vanishes on the code gives a nonzero quartic.
Otherwise each word has a unique witness on those columns. Each
additional column can cause at most four accidental agreements.
Four more exceptional values suffice for checking the weighted claims.
The total allowance is 4n+4. For families with fewer common columns,
`WhirEtaGeometry` and `WhirEtaCounting` use the plane and space
section bounds with quartic column tests, then apply incidence once
or twice. The initial schedule satisfies n−D ≤ 4(A−D).

For n = 131072, D = 32767 and A = 62259, `WhirEtaCounting.auxiliary`
gives fewer than 2^85 exceptional values. Outside them, every close
combined polynomial has five witnesses with the same simultaneous
agreement set. Each has degree below 32768. A correct combined
weighted claim implies all five separate weighted claims.

`WhirStoppedCache` replays the machine up to the first observation
of the challenge input. It proves that the cache and the replay of
prior scalars leave that input untouched. The frame can depend on
that cache, the transcript prefix and recovered earlier scalars.
`WhirEtaTransfer.sound` adds Q/2^170 for eta to the authenticated
four-round bound. `grouped_link` instantiates the word layout for
the four grouped roots and the mask.

`WhirEtaBase.authenticated` specializes this implication to the
shared weight vector and four rows of claimed evaluations. The
generator's half-order equation implies that Frobenius fixes every
domain point. For a base word, the extracted polynomial and its
Frobenius image agree on more points than their degree, so their
coefficients and decoded rows lie in Goldilocks. The mask remains
extension-valued. The result includes the four-by-four matrix opening
in `WhirAuxBatch.Opened`, with actual entries computed from the
extracted rows.

The caller still has to relate the transcript to this frame, including
the commitments at the first probe, the weights and claims. The
result requires the four-round chain and its replay conditions.

### Binding the extracted matrix to beta

`WhirBetaCandidates` accounts for the possibility that the prover
selects a different close polynomial after observing beta. Each
of the four base words has at most 2^36 candidates. A wrong row of
the claimed matrix gives a nonzero polynomial of degree at most
three. A union over rows and their individual lists therefore costs
at most 4 · 2^36 · 3 exceptional beta values. No enumeration of
tuples of four polynomials is needed. The shared-machine charge is
at most Q/2^215.

`WhirCacheAgreement` compares two caches by extending each to the
final cache. If no new input reaches a protected target, the entire
recovered word stays the same, including positions never opened.
The same argument applies to the group descriptor. For both beta
and eta, `four` protects the four commitments selected from every
observed challenge prefix. Each of these two charges is at most
Q/2^254 for Q ≤ 2^128. The argument permits either order of first
observation.

`WhirBatchBridge.sound` concludes that all 16 claimed matrix entries
match the entries computed from the extracted Goldilocks rows. Its
total bound for the steps above is

    (Q+1)/2^128 + Q · (2^-168 + 2^-381 + 2^-170 + 2^-215 + 2·2^-254).

This implication assumes completed receipts, replay of the prior
scalars, matching public commitments and recovery of the same beta,
weights and claimed matrix from the eta prefix. The chain must use
the resulting combined word, initial state and agreement threshold.
The next step connects this matrix to the earlier ledger and pads.

### From the batch opening to auxiliary equations

`WhirStageReplay` replays gamma_lin, gamma_fold and beta from the
eta prefix and completed challenge receipts. `WhirStageWeights`
models accumulation at repeated offsets and assignment of four blind
coordinates per row. The usable prefix ends at index 32264 (exclusive).
The assignment preserves all contributions in that prefix, regardless
of the contents of the blind slots.

`WhirJointPairs` counts pairs of polynomials of degree below 2^15
that match the two stopped-cache rows on at least 62,259 **common**
positions out of 2^17. The extraction's five rows already share
that many positions. `covers` uses this fact and the two row bindings
to recover both decoded memories from one pair.

The pair list has at most 2^33 entries. Otherwise take 2^33 + 1
distinct pairs and project each pair (p, r) to p + z r. Each two
different pairs collide for at most one z. The field has more
elements than the square of the subset size, so some z separates
all of them. At their common positions the projected polynomials
match the corresponding linear combination of the two rows.
This contradicts the scalar list bound for the first auxiliary
round. The proof chooses z locally and requires no oracle draw.

`WhirLedgerCandidates` charges this joint list at each gamma
observation, allowing the extraction to select rows after the
challenges. `WhirLedgerTransfer.sound` recovers every
linear equation, the four terminal openings and the initial and final
masked claim equations for the same extraction. For Q ≤ 2^128 and
at most 2048 equations, `numeric` bounds the additional cost by

    Q · (2^-211 + 2^-219 + 2·2^-254).

The 2048 limit is sufficient for this particular estimate. The
combined causal verifier proof below uses the general bound directly
and needs no 2048-equation check.

`WhirGateLayout.valid` derives the weight bounds from the modeled
allocation and index checks in `zk_aux.rs`. The capacity allows at
most 12 gate rounds. `concrete` expands the terminal identities with
all padded gate-C slots included. `pad_check` recovers the four
coordinate checks and the pad identity for each registered OTP equation.
`WhirLedgerPads` models the loop that registers a list of blinded
checks between two blocks of other equations. For each encoded wire
in the list, the proof handles conversion of the four coordinates and
the omission of zero coefficients by `add_raw_aux`. It permits repeated
offsets.

`WhirGateMask.initial` proves that the initial claim equals rho times
the sum of the extracted mask over the Boolean cube. Pairing each
point with its complement gives the weight 2^(k-1) for each positive
power of a coordinate. The constant coefficient has weight 2^k.

### Masked gate sumcheck

`WhirGateCubic` uses the little-endian bit order of `build_eq_table`.
For extracted rows a and g, define the gate discrepancy at y by

    D(y) = A(y) B(y) - (C(y) - M(y)).

A and B evaluate the affine gate inputs from a. C reads the padded
gate output from g and M reads its mask from a. At the Boolean point
for gate j, each term selects its own row j. The masked expression

    eq(r,y) D(y) + rho · mask(y)

has degree at most three in each coordinate of y. This follows from
the two affine factors in the product, the linear equality factor and
the cubic powers in the mask. The proof includes coordinates whose
mask coefficients are zero.

`WhirGateSteps` follows the four-coefficient Horner evaluation and
Boolean sum in `CubicPoly`. After fixing i coordinates, summing over
the full cube counts each suffix 2^i times. The proof carries this
factor through the recurrence and cancels it using the nonzero field
element 2. A false round can agree with the honest polynomial at
most three challenges. Reversing the rounds and subtracting the
initial mask sum gives a zero weighted sum of gate discrepancies.
This sum is affine in each coordinate of r. At each r request, a
single nonzero suffix polynomial bounds the exceptional set by one
value. Reversing those requests proves D vanishes at every gate.

`WhirGateTransfer.sound` charges both challenge labels for the same
2^33 candidate pair bound used in the ledger proof. For Q ≤ 2^128 its
additional cost over `WhirLedgerTransfer.budget` is at most

    Q · (2^-222 + 2^-221 + 2·2^-254).

Q already counts all machine commands. The bound uses a fixed reader
that identifies the round and its inputs from each observed prefix.
`WhirGateReplay.sound` constructs the reader from a layout and proves
the earlier views agree with the final view on every completed draw.
Given ordered receipts, the verifier recurrence and the opening chain,
one extraction satisfies all linear equations, the terminal checks
and every multiplication gate, including the dummy gates.

### Auxiliary transcript bytes and mask opening

`WhirGateWire` models the standard bincode payloads in the classical
transcript. Each Goldilocks word uses the eight bytes of its raw
representative, including lazy representatives. A quartic scalar has
a one-byte sequence length and four such words. The Merkle leaf format
uses a different length encoding. Each gate polynomial payload has a
one-byte round ordinal and four quartic coefficients, for 133 bytes.
The ordinal fits this branch because gate capacity limits the loop to
12 rounds.

`WhirGateLoop` reconstructs the gate challenge positions from the
completed draws and the frames absorbed between them. `WhirGatePlan`
recovers the raw polynomial coefficients, linear gate claim, terminal
values and sampled challenges at the root fold. It also derives the
initial and final claims from the verifier's loop. Its checks are the
nonzero rho test and the Boolean-sum comparison at each step.

`WhirAuxWire.sound` starts from a child transcript of known length.
It reads both multiplication claims and all twelve cross evaluations,
derives the request positions through beta, and constructs the matrix
used by the extraction. The two multiplication claims form a tuple.
The cross evaluations form a vector with a count byte.

`WhirAuxMask.sound` recovers the 64-byte mask root and 33-byte claim
from the final frame before eta. Outside the charged event, every
block verified against that root at depth 15 agrees with the word
recovered from the cache at the first eta observation. The added cost
is one `WhirCacheAgreement.risk Q`, equal to

    Q² · max(Q, 2^16) / 2^512.

### Shared instance and authenticated openings

`WhirGroupSlots` models the four-row group resolver. Each singleton
gets its own entry, even when two singleton roots coincide. Joint
groups use the tree root as their key. Inserting a member checks the
slot range, group width and vacancy. Once every slot is filled, each
slot maps back to a distinct row, so all group sizes are at most four.
The proof uses the order of first insertion for group multiproofs and
slot order within each leaf.

`WhirInstanceFrame` encodes the context, commitment roots, tree roots,
slot indices, group sizes and four claims in the shared instance frame.
For accepted groups the payload is 721 bytes. The two root vectors
take 257 bytes each, the index and size vectors take five bytes each,
the context takes 64 bytes, and the claims take 133 bytes. Equal
framed prefixes determine all these fields, including raw field
representatives, and leave identical suffixes.

`WhirOpeningRows` proves that folding the combined row agrees with
folding the four authenticated base blocks and four mask lanes
separately. The shift starts with the out-of-domain point and includes
every sampled query in order. Repeated queries share a Merkle opening
but retain their own powers of gamma.

`WhirSharedPath.sound` takes the instance and mask frames immediately
after beta. It derives the initial weight, sigma, and all four opening
chain links from the modeled checks, with the same error budget as
`WhirAuxMask.sound`. The result also identifies the descriptor for
each commitment in the cache at the first eta observation.

`WhirFinalPath.scheduled` specializes this result to the four auxiliary
rounds. It uses the checked agreement certificates, derives the eta
threshold by equality and obtains the three later domain roots by
squaring the initial root. The setup takes the half-order check from
the parameter constructor and a grinding width of 17 or 18 bits.

`WhirPublicRounds` decodes the three coefficients of each framed
sumcheck polynomial. One public replay supplies both the fold draws
and the traces for every candidate row. The same construction derives
candidate shifts from a public shift record. `WhirFinalWeights` proves
that compacting the initial weights in place and adding saved constraints
at offsets 2, 5 and 8 gives the sequential weights on all 64 entries.
The final dot-product comparison then implies the required state invariant.

`WhirClaimWords.scheduled` also computes the four beta-weighted claims
from the stage data. Goldilocks serialization writes the raw 64-bit
word, so a coefficient may have two encodings. One bit per coefficient
selects the higher representative when it fits. `WhirClaimWords.complete`
proves that this covers exactly the raw claim arrays satisfying the
field equations. The transcript still has to contain those exact bytes.

### Classical parent fork and auxiliary verifier

`WhirAuxFork` models the finish tuple in Rust order, with three variable
length integers followed by the aux, BR, KS and gate_c digests. The
seed request identifies the complete valid parent frame list and tuple
for a fixed profile. The typed extension fork preserves the seed header
through the zero-count identity request.

`WhirSeedOrder` charges at most `2 q² / 2^512` for digest collisions
and premature seed guesses in the shared ideal stream model. The guess
set includes the pending key itself. Outside these events, a child
challenge with an observed fork has a unique parent in the cache
immediately before the challenge's first exposure. `WhirForkCache`
protects all four roots together across challenge labels. Its numerical
bound fits the existing beta and eta cache allowance for `q ≤ 2^128`.

`WhirForkVerifier.machine` permits an adaptive prelude and a continuation
after eta. The prelude fixes the round messages, positional block arrays
and authentication paths. The verifier checks the group layout, number
of multiproofs and root bindings after beta and before eta. The continuation
uses the checked slot table. Completion of the modeled pipeline supplies the fork log,
the typed scalar requests, both gate loops, the nonzero rho check,
the cubic recurrence, and the instance and mask frames. It uses the
same error bound as `WhirClaimWords.scheduled`. Suspended requests
cannot count as successful draws. The theorem does not bound retries
or show that a fixed fuel suffices.

`WhirMultiplicity.machine` specializes this to two registered multiplicity
openings. It fills the BR and KS equation positions in the circuit,
uses the same registered claims in the child transcript, and derives
both weighted lookup identities from the same extraction. Group weights
start at delta¹, including when repetitions reuse a table segment. The
constant term retains the multiplicity pad and stage blind minus the
auxiliary pad.

`WhirLookupGroups.machine` separates both batched identities using the
same extracted words. The constant coefficient must vanish, and each
group's reciprocal sum must equal the sum over its unmasked slots.
For each lookup, `WhirDeltaParent` recovers the auxiliary and multiplicity
commitments before delta. `WhirDeltaGroups` bounds the exceptional delta
values over jointly admissible pairs by 2^33 times the group count.
This allows the extraction to select a pair after seeing delta.
`WhirDeltaTransfer` relates that selection to the earlier cache.
For q ≤ 2^128 and at most 2^16 groups per lookup including repetitions,
`WhirLookupGroups.numeric` bounds the additional error by q / 2^165.
The group limits are hypotheses. The full bound also includes the
earlier gate and cache terms.

`WhirLookupWeights.generated` starts from table rows, hash challenges
and lists of reciprocal draws. Given a successful first acceptable draw
for each registered group, the modeled prefix product and reverse scan
succeed. Scatter addition followed by multiplication by delta gives
the installed vector on the table segment, even for overlapping offsets.
`WhirLookupWeights.rejected` characterizes batch inversion failure exactly
by the presence of a zero denominator.

For a fixed plan of scalar labels and byte positions per branch,
`WhirDeltaExecution.machine` derives both `WhirDeltaTransfer.Receipt`
proofs from successful execution. The model checks the positions,
executes the typed child fork and scalar draws through delta, and runs
the weight builder. The KS branch may depend on the BR result.
`WhirDeltaExecution.Linked` requires the finish step to preserve both
registrations, the commitment roots, the upfront frame index and the
group limits. The circuit template and lookup registrations must be
fixed functions of the recovered parent record.

### Lookup registration with reciprocal retries

`WhirLookupRegistration.machine` derives both receipts with variable
retry counts. Its inputs include the public request keys, multiplicity
offset and layer count for each branch. Both lookups use the same
upfront auxiliary commitment and frame index. The auxiliary finish
tuple uses that commitment and both multiplicity roots.

- `WhirLookupLayout` scans requests in order, retaining the first
  occurrence of each pair of table contents and repetition count.
  It computes the flattened group and row offsets and maps each request
  repetition back to its representative.
- `WhirLookupRetry` executes the typed hash draw and repeats the typed
  reciprocal draw until the value and all shifted table entries are
  nonzero. For any successful execution, replay recovers the same
  values and the end position. Exhausting the attempt budget fails.
  The theorem works for any fixed finite budget and gives no guarantee
  of completion within that budget.
- `WhirDeltaTransfer` allows the replay plan to depend on the bytes
  before delta. The proof considers both labels at candidate positions
  and reads only requests that fit. Only the reconstructed registration
  must stabilize. Unused streams need no termination assumption.
  This scan is part of the proof and adds no Rust verifier work.
- `WhirLookupTop` recovers the masked sums from the top frame at the
  position found by replay. The auxiliary allocation reserves the
  multiplicity segment and pad, then the layer masks. Each repetition
  allocates seven quartic slots with the sum at base offset 16.

For a layout fitting the 32,264 usable base elements, deduplication
cannot increase the number of repetitions. Each repetition consumes
28 elements. `WhirLookupRegistration.group_limit` thus bounds each
branch by 1,152 groups. `WhirLookupRegistration.numeric` bounds the
additional error by q / 2^172 for q ≤ 2^128 with no separate group cap.
The earlier gate and cache terms still apply.

### GKR fraction gates and inner layers

`WhirGkrLink.machine` specializes the lookup theorem to a circuit with
both sets of GKR gates. It returns the typed layer checks, the top
fraction identities and the two endpoint equations of every inner
layer. Both branches use the same extracted auxiliary and gate words.

- `WhirAuxBuilder` constructs linear equations and multiplication gates
  from masked values and four-coefficient pads. `WhirTopCircuit` and
  `WhirGkrCircuit` prove that the installed BR and KS rows occupy
  distinct positions and preserve both multiplicity equations for
  the specified allocation order.
- `WhirTopFraction` derives the product denominator, its inverse and
  the nonzero factors from five gates and three equations per request
  repetition. Its unmasked sum equals p₀/q₀ + p₁/q₁. Grouping these
  fractions gives the reciprocal sum for the extracted multiplicities.
- `WhirGkrLayout` and `WhirGkrLayer` account for three product gates
  per inner row, the alternating powers of alpha, the folded parent
  values, the equality polynomial and the mask coefficients. The
  first claim equals the batched parent value plus the scaled Boolean
  mask sum. The last claim equals the equality-weighted child products
  plus the scaled mask evaluation.
- `WhirGkrExecution` runs the first fold, mask challenge and ordered
  layers. Each cubic's Boolean sum must equal the current claim before
  the typed rho request. The last fold follows the child evaluations.
  `WhirGkrLink.recorded` recovers the exact prefix at delta, including
  the bytes supplied by the terminal source continuation.

The circuit fits at most 4,096 gates. Each top repetition uses five
gates even when requests share a table. `WhirTopCircuit.combined_limit`
therefore bounds the sum of BR and KS group counts by 819.
`WhirTopCircuit.numeric` bounds the **additional lookup error** by
q / 2^174 for q ≤ 2^128. The gate and cache terms remain in the bound.

`WhirGkrLink.Connected` requires each successful branch to use the
modeled layer program and its observed top data, table challenges,
layer data and delta to agree with the circuit plan reconstructed
from the parent. This implies `WhirLookupRegistration.Agrees`.
It still needs a proof for the Rust verifier, including public inputs,
row widths, allocation bounds and parent and child transcript links.

### Checking the prelude link

`WhirTerminalMachine.Link` relates both completed lookup branches to
the job reconstructed from the final parent. The prelude type accepts
arbitrary programs for the two branches and the finish step, so its
type alone cannot guarantee this relationship.

`WhirPreludeAudit.checked` keeps both branches and the original
finish step. Before releasing a successful result it checks that
the two layer programs match the registered terminal sessions and
replays the table, layer, terminal and delta requests against the
same shared oracle. It compares each recovered tuple with the plan
selected by the actual parent. `linked` proves the link for this
construction. `reflects` shows that every successful return value was
already a result of the original prelude in the same world.

The optional release condition on `Prelude` defaults to `none`.
In that case `before` is the original `rawBefore` program. With a
condition, `monitor` records the observations and tests the condition
at the end. The link obligation applies only to worlds the condition
allows.

The earlier extraction theorems cover four cases. For the bounds
using a single execution, see [Extraction using one execution](#extraction-using-one-execution).

- `WhirCheckedMachine.machine` needs no link hypothesis. Its
  program includes the checks, and its query limit and disagreement
  term refer to that program. It may reject a result accepted by
  an inconsistent prelude.
- `WhirCheckedMachine.certified` applies directly to the original
  program with its original query budget. It requires a finite
  certificate for the particular prelude and job assignment.
  `WhirPreludeCases.exact_link` proves that this certificate is
  necessary and sufficient for the raw link.
- `WhirLocalMachine.machine` evaluates the check on the recorded
  transcript, preserving any existing condition. It requires no link
  certificate. The prelude makes exactly the same oracle calls even
  when the check rejects. Rejection can stop later verifier stages.
- `WhirMachineTransfer.machine` keeps the original pipeline and
  adds the probability of `loss` to the bound. This event requires
  both acceptance within the query limit and a failed transcript
  check. The auxiliary reader and cache disagreement term still use
  the locally checked distribution. `no_loss` proves the event empty
  given the finite certificate. Without further restrictions on the
  programs this probability could be large.

`WhirLossMass.exact_mass` expresses the extra probability as a
finite sum. For each distinct failing log accepted within the budget,
count the distinct shared byte coordinates it reads, say `d`. Its
contribution is `256^(-d)`. Hash requests use offsets 0 through 63
of the same stream, so overlaps count once. The proof partitions
worlds by truncated transcript and replays one representative per
log. `zero_iff` gives a narrower certificate for zero loss. It only
needs to exclude failures on accepted runs of the full pipeline.

The raw link certificate checks one replay per distinct successful
original log. `WhirPreludeCases.candidates` branches over all answers of the
declared length. `tape` reconstructs the oracle from returned bytes,
mapping a hash to offsets 0 through 63 and filling unused coordinates
with zero. Replaying the original prelude filters out impossible logs,
including inconsistent responses on overlapping reads. `realized`
proves that the remaining logs are exactly those of successful runs.
`WhirPreludeAudit.stable` shows why one representative suffices even
for adaptive branches.

`WhirPreludeReplay.overhead` proves that a successful checked prelude
appends a sublist of the original log. Thus the number of calls is at
most doubled, and the set of shared oracle coordinates is unchanged.
`local_result` gives a second, local evaluation of the check with
exactly the original log and the guarded return value. On runs
passing the local check, `WhirMachineTransfer.same` extends equality to the full execution.
`WhirPrefixCongruence` recovers the truncated logs, next requests,
and final and frozen caches from the complete observation log.
These facts allow extraction to use the original machine history.

These are proof constructions. Exhaustive enumeration can be enormous,
and equality of arbitrary program-valued functions uses classical
logic. No native verifier change or certificate for a specific Rust
execution is claimed. The cache disagreement term remains in all four
machine bounds.

### Terminal sources and lifted physical rows

`WhirLiftTerminal.machine` uses the same extraction and exceptional
set as the terminal verifier. Its `Link` requires the terminal session
and observed inputs to agree with the reconstructed plan. Given this
link and the final path conditions, the following checks hold in both
BR and KS.

- `WhirTerminalWire` frames the source message, including unused zero
  entries and raw Goldilocks representatives. The recorded delta
  request uses the prefix ending in this frame.
- `WhirTerminalCircuit` installs projection, alias, numerator and
  denominator equations between the layer and multiplicity checks.
  `WhirGkrTerminal` evaluates the prefix mask and compressed columns at
  the final point, including when there are no inner layers.
- `WhirUsedSources` selects the first used source per digest within
  one parameter context. The equations imply that repeated sources
  agree after unmasking. `WhirPulled` recovers scalar evaluations from
  the lane projection and row fold.
- `WhirLiftSource` combines matrix weights for repeated physical rows.
  `WhirLiftTerminal` proves the registered equations survive the other
  circuit updates. A false terminal denominator implies a logical row
  mismatch for a representative source.
- `WhirLiftPhysical.transfer` constructs logical tables from physical
  rows and the layout. A mismatch requires a wrong physical lane,
  even when some addresses are mapped to zero.

For the deferred gamma challenge, `WhirLiftPhysical.trials` bounds
the probability of cancellation by q b h / |K| for b candidate rows
with at most h + 1 coefficients each, allowing zero padding. It requires
a replayable candidate reconstruction that avoids the challenged stream
and stabilizes on the relevant data. `denominator` requires coverage of
each row by a candidate whose batched values agree. The joint list proof
below supplies a replayable reconstruction for one main batch. Its
application requires matching the verifier weights and claims to the
coefficient arrays and checking the dimensions.

### Propagation through the LogUp-GKR layers

`WhirGkrRewind` builds the numerator and denominator tree from the
leaves. At a layer it evaluates the two child halves, forms the
cross products and multiplies by the equality polynomial. Adding the
ZK mask preserves degree at most three in each sumcheck coordinate.
Rewinding the recorded cubic recurrence recovers the parent sum.
The Boolean mask sum cancels against the initial equation. Alpha
separates the alternating numerator and denominator terms, and mu
separates the two halves. The induction includes the initial mu when
there are zero inner layers.

`WhirGkrTree` uses the packed scalar address order for the leaf table.
Both tuple compression and affine columns commute with evaluation.
The top inverse checks force every leaf denominator to be nonzero.
The grouped identity equates the registered multiplicity expression
with the sum of the active leaf fractions for that group.

For a fixed candidate the number of challenges that conceal an error
is at most one for mu, twice the request repetition count for alpha,
and three for rho. The gate capacity bounds twice the combined
repetition count by 1,638. `WhirGkrTrials.machine` applies the three
bounds to observed transcript requests for both branches. With B
candidate sets per prefix and tag, it adds at most
q B (1 + 1,638 + 3) / |K| to the previous machine bound. Outside
the exceptional set, a false grouped identity for covered physical
tables implies an incorrect physical lane.

### Reconstructing GKR candidates at each request

`WhirGkrBooks.machine` constructs the readers used in the probability
argument. It takes one source table list per branch. A list can depend
on the decoded parent, the hash cache before the request and the
earlier lookup table challenges. The proof includes the following
steps for both branches.

- `WhirGkrMemory` recovers the parent from the child seed and freezes
  the auxiliary commitment. Outside the charged cache events the
  extracted auxiliary memory occurs in a list of at most 2^36 entries.
  Earlier scalar reads avoid the current stream. Even speculative
  reads that never finish eventually stabilize in their scalar value.
- `WhirGkrSchedule` derives the byte offsets from the successful
  program, including variable-length ordinals. Each challenge tag
  and position selects at most one round.
- `WhirGkrTape` decodes the retry challenges, top evaluations, child
  messages and cubic coefficients. It recovers the cancellation tests
  from these bytes and prior draws. For rho only the coordinates
  preceding the current round are needed.
- `WhirGkrBooks.cached_source` reduces coverage to matching the public
  schema and one joint assignment of scalar tables for the distinct
  used digests at each required prefix. The list index may change
  between prefixes. `fixed_source` removes the list condition for a
  schema and table assignment fixed before sampling, provided they
  agree with the physical tables being compared.

For L and R source assignments in the two lists, the **additional**
GKR term is bounded by four fork cache budgets plus
q (L + R) 2^36 × 1,642 / |K|. This replaces the abstract reader term
above. For q ≤ 2^128, Lean checks q / 2^207 when L = R = 1 and
q / 2^172 when L + R ≤ 2^36. The earlier gate, cache and lookup terms
remain. These estimates alone do not give an end-to-end security level.

### Joint lists for committed LiftWHIR sources

`WhirLiftFreeze.machine` constructs both source lists and removes the
cache stability premise from the reduction. For each branch, it fixes
the schema, digest layout and commitment groups as functions of the
decoded parent. The following steps apply to any number of rows.

- `WhirJointList` packs the rows as coefficients of a formal
  indeterminate over the quartic field. The resulting polynomial in
  the code variable retains the degree bound. Packing is injective and
  commutes with evaluation, so the scalar list theorem applies to all
  rows together when they agree on a common set of positions.
- `WhirJointSource` decodes the low coefficients below the VEIL tail,
  places physical rows and lanes, and covers every used representative
  with the same list index.
- `WhirLiftCache` proves injectivity of the modeled single and grouped
  root encodings and the fixed-shape block encoding. Under cache
  protection, verified multiproofs recover the sampled cells.
- `WhirLiftFreeze` bounds changes to the reconstructed words for every
  relevant challenge prefix. It charges the first request for each key,
  including speculative requests. An unrequested key uses the final
  cache by definition.

For a 2^20-point domain, depth 19 and two entries per block,
`mainDomain` uses 2^18 low coefficients and 228 tail coefficients.
Agreement on at least 498,073 **common** positions yields at most 2^36
joint assignments per branch. For q ≤ 2^128 and at most 2^64 commitment
groups per branch, `WhirLiftFreeze.numeric` bounds the additional GKR
and source cache terms together by q / 2^171. The gate, earlier cache
and lookup terms still apply.

For a single batch, `WhirJointBatch.from_inner` derives the common
agreement and tail bounds from `WhirLiftBatch.inner` and the completed
challenge draws. It retains the shared positions in the correlated
row proof. Interpolation over Goldilocks shows that each selected
polynomial has base-field coefficients. Division by X^(2^18) separates
the VEIL tail. The extracted rows meet the unblinded weighted claims
and the two DEEP claims. This uses the existing row and gamma budget
of q / 2^183 for one batch with fixed prefix length and prefix-indexed
inputs. The theorem covers rows in that same batch. Combining rows
from separate batches needs its own common agreement argument.

`WhirJointWeights.verify` connects this result to the physical lane
check. It expands the matrix weights into scalar addresses and proves
that one weighted dot product equals the gamma combination of lane
evaluations. `protect` constructs at most 2^36 joint assignments using
the cache before the deferred gamma request and proves stability.
For any fixed assignment with an incorrect row, all rows must pass at
the same gamma. Fix one incorrect row before considering gamma. Its
nonzero difference polynomial has degree at most h and must vanish
at every gamma that hides the error. `WhirJointWeights.Simultaneous.single`
therefore charges at most h values for the entire assignment, regardless
of the number of rows. The list still covers an assignment selected
after gamma.

The additional gamma term is q × 2^36 × h / |K| for a nonempty batch,
plus the parent and cache costs in `WhirJointWeights.cost`. The
cancellation term vanishes for an empty batch. For q ≤ 2^128,
g ≤ 2^64 groups and h ≤ 2^64, `numeric` bounds this cost with the inner
batch term by q / 2^155 per application. This includes the q / 2^183
charge above. It is additional to the machine bound. These caps are
hypotheses on the instance.

For a branch satisfying `WhirLiftFreeze.Result`, the conclusion now
includes the GKR identity for the extracted physical rows. Applying
it to the verifier still requires all of the following.

- Establish the inner claim and the completed draws, including the
  deferred gamma request on a prefix extending the parent transcript.
- Match the prefix-indexed rows to the reconstructed cache words
  and the public schema, groups and physical placement to the verifier.
- Recover the coefficient arrays and unblinded claims from the parent,
  gamma prefix and earlier cache. Prove the compressed weights and
  claims match the batch and that every required lane occurs at the
  correct coefficient (`Covers`).

### Deferred multi-stage LiftWHIR

`WhirStageWire.finish` gives a second route to the GKR identity for
one full main batch. This route treats gamma and beta as separate
draws. It permits a cross evaluation for an unqueried table to be
supplied after gamma. The proof follows the row and cross frames in
`pcs/src/matrix_weighted/whir.rs`.

- `WhirStageRows` indexes the gamma coefficients in query-major,
  lane-minor order. A queried row uses the pad address
  `off + row * width + lane`. Missing rows have quartic cross
  claims. Beta separates stages before gamma separates the queried
  lanes. Only the selected stage must have identity transpose.
- `WhirStageTrial.safe` protects both draws, including when the
  auxiliary memory is recovered later. It enumerates at most 2^36
  candidate memories together with at most 2^36 source assignments.
  The beta reader replays gamma from the preceding transcript. Beta
  checks every row, including cross claims. After beta separates the
  stages, gamma checks all queried rows in the selected stage. This
  set of rows is fixed by the gamma prefix. Missing rows impose no
  gamma equality.
- `WhirStageWire` proves injectivity and length independence of the
  modeled nested vectors at fixed public shape. It decodes the rows
  and cross claims and recovers the gamma position from the beta
  prefix. The registered query, physical row numbers and pad offsets
  determine lane coverage. The digest layout is independent of the
  masked values. The four recorded OTP equations imply that unblinding
  after mixing gives the same row as mixing the unblinded inputs.

For a nonempty batch with h + 1 gamma coefficients and t + 1 stages,
the two cancellation terms together are at most q × 2^72 × (h + t) / |K|.
With no rows both cancellation terms vanish.
`WhirStageTrial.numeric` bounds these terms, the charged cache events
and the inner batch term together by q / 2^135 when q ≤ 2^128,
g ≤ 2^64 groups and either r = 0 or h + t ≤ 2^48. This is a conditional
per-application estimate. `WhirStageTrial.bounded` also covers
decoders that cannot supply a present row, regardless of r, h or t.
In that case the inner batch measurement still applies. A failure
of the circuit identity would supply a registered row discrepancy.
Registration would then supply a present row, contradicting the
decoder restriction. The machine budget still applies.

The construction takes a fixed public shape, stage book, registration,
and a fixed map from the row-fold prefix to the batch inputs. It uses
one registered schema and digest layout across the relevant parents.
The actual verifier still has to justify these choices, the size caps,
the location and completion of the draws, and the match of the batch
packet, beta, auxiliary memory and cache words. It also has to supply
the recorded OTP equation and the masked inner claim. For the cache and
extraction premises, see [Extraction using one execution](#extraction-using-one-execution).
The stage payloads now have explicit byte readers. The Rust proof
parser and the serde implementation still require separate verification.

### Auxiliary WHIR continuation

`WhirContinuation.machine` instantiates the post-eta continuation in
the two-branch machine theorem. For this program it replaces the
`WhirFinalPath.Run` premise with `WhirContinuation.Reads` on the
successful trace. The reduction preserves the existing machine budget.

- `WhirProofProgram` hashes the leaves and internal nodes through the
  shared oracle. A successful tree check consumes the entire sibling
  list and terminates at the single expected root. The logged hashes
  imply `WhirMultiProof.Verified` in the final cache. The base check
  validates the row lengths before grouped openings and the mask length
  before authenticating the four mask lanes.
- `WhirBindingOrder.machine` splits the actual machine log into the
  prefix through commitment validation, the eta draw and the continuation.
  The prefix cache alone suffices for all four root bindings. This is the
  verifier's eta draw. An adaptive prelude can query the same key earlier,
  so the first-exposure argument still needs the cache protection bound.
- `WhirProofRounds` frames each root and out-of-domain evaluation and
  requests the point, PoW seed, nonce digest, query bytes and shift
  challenge. The last round checks the extension opening, each unique
  coset and the accumulated product against sigma over all 64 entries.
- `WhirProofLoop` derives the Boolean sum checks, alpha draws and Horner
  updates from the sumcheck program. The constraint update uses the
  ordered draws including repetitions. Authentication uses the sorted,
  deduplicated indices.
- `WhirAlphaPlan` computes a block's alpha request positions from the
  starting byte length and public counters. Successful execution gives
  `Ready` for that plan on the completed transcript and every extension.
  At earlier prefixes, `earlier` gives the view with unfinished requests
  zeroed.
- `WhirAlphaReader.scan` decodes each completed polynomial from the
  transcript, folds the word and updates the state with the corresponding
  challenge. It stops before the pending challenge. `install` appends a
  block's alpha requests to a prior plan. For this configuration, `block`
  derives the full sumcheck trace from successful execution, a completed
  prior plan and an initializer that recovers the starting word and state.
- `WhirBlockAccess` also supports a plan that interleaves the alpha slots
  with other requests. It proves uniqueness of a ready view and derives
  the point view by truncating the post-query view. Its `Start` predicate
  specifies the slot mapping, offset, reader wiring and initializer at
  the start of a block.
- `WhirContinuation` chains the four rounds from the post-eta transcript.
  It selects the three intermediate tree roots from the completed
  pipeline result and uses final-cache snapshots at depths 13, 12 and
  13. This removes the independent snapshot registration premise.
  Showing that the earlier readers recover the same words is still
  required.

`WhirBoundaryMachine.machine` derives `Reads` from `Boundaries` and the
successful program trace with the same error bound. It uses one ready
scalar view after each of the three query phases and one at the end of
the last sumcheck. It derives replay at every intermediate polynomial.

`WhirViewMachine.machine` removes the four scalar view premises.
`WhirTotalView.bound` bounds the probability of fewer than four accepted
Goldilocks coefficients in the first `n + 4` candidate positions at
a fixed key by `16 * (1/8)^n`. Taking the limit and a countable union
over finite byte strings gives a single null set. Outside it, every
scalar request has an eventual result, including requests selected
adaptively. The canonical view uses these results for completed slots
and zero for unfinished slots. The proof supplies no uniform finite fuel
cap. The actual verifier still has to finish within its configured fuel.

`WhirShiftMachine.machine` also derives the three shift updates.
`WhirShiftBytes` recovers the sampled point from its scalar slot, the
out-of-domain evaluation from its frame and the ordered query indices
from the final query receipt. It runs the sumcheck reader to completion
to recover the shift's base state. `WhirShiftMachine.build` reconstructs
the destination and update from the transcript, scalar view and a
response reader. Only the responses at queried indices need to agree
with the openings. The machine error bound is unchanged.

`WhirAnswerMachine.machine` derives response agreement from the checked
openings. `WhirFoldAnswers` folds the initial word at the recovered
alphas. Every ordered draw belongs to the authenticated index set,
including repeated draws. The first round uses the four protected
commitments and mask at eta. The next two rounds use binding against
the collision-free final cache. The proof separately charges those
events, so its conservative bound adds `WhirAnswerCache.cost q` to
the shift theorem's budget. `WhirAnswerCache.numeric` bounds the
increase by `3 * q / 2^254` when `q ≤ 2^128`. This is at most
`3 / 2^126` at the upper limit. The proof has not merged potentially
overlapping charges with the earlier cache argument.

`WhirSchedule.machine` uses that same conservative bound. It constructs
the four readers from the round geometry and each block's starting
offset, prior requests and initializer. It generates the alpha and
point slots, proves the point position using the lengths of the actual
sumcheck receipts, and installs the folded response and shift readers.
The terminal block only uses its alpha slots and prior requests.

`WhirNonceOffsets.start` derives the first block offset from an accepted
prefix. This uses the child size, gate trace, beta receipt, 721-byte
instance payload for validated groups, mask frame and eta receipt.
`advanced` derives the next offset from the sumcheck frames and receipts,
round root, point, evaluation, seed, nonce, queries and gamma receipt.
The nonce in the transcript uses the variable integer encoding with
length 1, 3, 5 or 9 bytes. The PoW hash input uses eight nonce bytes.

`WhirNonceSchedule.machine` removes the four starting offset premises.
The first three nonces determine all later block offsets. The final
nonce has no subsequent sumcheck. The proof takes a union over all
64 length combinations before selecting the one for the accepted proof.
`same_program`, `same_check` and `same_frame` show that these choices
preserve the modeled continuation, verifier check and extraction frame.
Only the proof readers change. The variable-offset theorem charges
**64 times the entire fixed-schedule bound**, including the cache term.
The fixed-schedule union costs six bits in the bound.

`WhirDynamicSchedule.machine` removes that factor using a single
schedule. `WhirNonceLocator.advance` reads the first byte of the framed
nonce at the position determined by the previous offset. It proves
that this selects the right width on every extension of the accepted
round transcript. The four blocks have 1, 4, 16 and 64 candidate
offsets respectively. `WhirDynamicPlan` places the scalar requests for
these candidates in one plan per block. `WhirDynamicAccess` proves
that the selected reader agrees with the fixed-offset reader on the
prefixes used by the sumcheck and shift proofs. The extra slots are
part of the mathematical view and add no verifier calls.

The dynamic theorem charges the same bound as `WhirAnswerMachine.machine`,
including one `WhirAnswerCache.cost q` term. It covers all nonce widths.
This improves the proof bound without establishing a concrete security
level or changing the Rust implementation.

`WhirCarrySchedule.machine` further removes three of the four
initialization premises in `WhirDynamicSchedule.Steps`. The schedule
constructor supplies the second, third and terminal initializers.
Each inherits the preceding scalar plan and adds gamma slots for
the possible offsets. `WhirCarry.init` locates the query receipt by
subtracting the gamma receipt length, restricts the scalar view to
that prefix and replays the preceding shift reader. The destination
supplies the next word. Applying the recorded gamma to the shift
gives the next state. The proof uses the same error bound.

`WhirCarrySchedule.Steps` still requires the first initializer to
recover the mixed source word and starting state, the three destination
readers to agree with the next source roots, and the four attempt
selectors to cover first exposure. Destination agreement is substantive.
The reader uses the point prefix and its scalar view, while the
reference word uses the final cache. The carry proof uses this
agreement to propagate the word without assuming it again.

`WhirFirstMachine.machine` constructs the first initializer.
`WhirInitialReplay` recovers the gate challenges, linear and fold
challenges, beta and eta from the scalar plan. At the prefix before
eta, `WhirFirstReader` uses the child seed to recover the parent,
replays the stage data, reads the mask frame and computes the weights
and claim. It mixes the four base rows and the mask at eta. This
reconstruction requires access to selected hash preimages.

`WhirRootReader.machine` also constructs the three destination readers.
Each takes the last 64 bytes of the framed round root at the point
request, resolves the extension word for that round and builds the
next source root with the scheduled geometry. The theorem has two
remaining kinds of reader obligations.

- At the prefix before eta and at each of the three point prefixes,
  a function of the prefix and its scalar view must return a cache
  agreeing with the final cache on the required digests.
  `WhirDigestReads.Same` requires the same set of preimages for each
  such digest, including the empty set. Other entries may differ.
  The first set covers the child seed, four commitments and their
  trees, and the mask tree. `WhirFirstReader.limit` bounds it by
  `5 * 2^16` digests. The three extension trees use depths 13, 12
  and 13, with at most `2^(depth+1)-1` digests apiece. These are
  cardinality bounds. They do not prove availability at the prefix.
- The four selectors must still cover first exposure of the
  corresponding attempts.

The initial word in the extraction theorem uses the cache frozen at
eta. `WhirDigestReads.stable` proves agreement on the base and mask
digests between that cache and the final one outside the charged
events. `WhirFirstCache` preserves the mask tree stability conclusion
and charges the final cache collision separately at `q^2 / 2^512`.
For `q ≤ 2^128`, its `numeric` theorem bounds the extra cache term
by `2 * q / 2^254`. This term is only one part of the machine bound.

`WhirHistorySchedule.machine` constructs all four attempt selectors.
It keeps the same error bound. `WhirDecodedReader` reduces the cache
conditions to the selected parent, the mixed source word at the actual
eta and the three decoded extension words. In particular, two caches
can disagree on a preimage if the decoded results agree. The lemmas
`base_of_on` and `extension_of_on` recover these equalities under the
earlier digest conditions. The first cache bound already gives the
correct parent and mixed word in the final cache outside its charged
events. The initial reader only needs to preserve that result.
The selector reads the next request from the machine state just before
the first observation of a PoW or query coordinate. `WhirFirstTouch`
proves that a successful draw exposes a PoW coordinate within the
budget, ruling out the fallback at the end of the log.

`WhirAttemptKey` proves that both request forms uniquely determine
the 32 seed bytes and the nonce. The query form also determines the
transcript through the seed response. In particular, two proposed
nonce frames ending at the same position cannot have different
starting positions. Their lengths differ by at most eight bytes and
the frame kind cannot occur inside the following label length.

The proof reconstructs the attempt at the first probe. If a query
comes first, its input determines the transcript directly. For a
PoW-first attempt the input supplies the seed and nonce. The selector
can use the immediately preceding seed response, a unique earlier
response, or observations that determine a unique matching seed prefix.

`WhirCompletion` augments the history for the probability argument.
It completes the first 32 bytes of previously touched inputs when
their length differs from 51 and they cannot be query inputs for
the current round. This includes actual seed requests, even when
only an offset far into the stream was read. These extra observations
are prepended so the last actual observation stays available.

A separate finite log supplies scalar reads. At size `m`, it covers
the first `m` bytes of eligible inputs among the first `m` entries
of an enumeration. Here eligibility excludes query inputs for every
round count. A delimiter keeps these observations out of the search
for an earlier seed response. `WhirScalarPool.separate` proves that
scalar streams qualify. Their inputs are longer than 51 bytes and end
in a little-endian count of 4. Query counts are multiples of 8.
`WhirScalarPool.sampled_again` proves that each finished sample
replays for all sufficiently large log sizes. The size may depend on
the oracle world, including the number of rejected samples.

`WhirCompletion.replay` and `free` preserve replayability and the
freshness of the upcoming PoW and query coordinates. For every
finite size, `WhirFoldTransfer.finite_trial` gives the same trial
bound. For each starting size the event of success at every larger
size is contained in the success event at that starting size.
These intersections increase with the starting size, so continuity
from below proves the same bound for eventual success in
`WhirFoldTransfer.trial`. This step adds no union cost.

`WhirHistoryView.pooled` applies the scalar argument to a finite
plan outside the existing null event `WhirTotalView.bad`.
`WhirTicketReplay` reconstructs the source word, alphas, evaluation
and point. At the terminal round it recovers all 64 polynomial
coefficients. The extra observations and classical choices belong
only to the proof. The verifier makes no additional requests.

`WhirActiveSchedule.machine` specializes the four cache lookups to
functions of transcript bytes alone. `WhirOrderedSchedule.machine`
permits ordinary verifier order or an earlier identifiable seed
for each round. `WhirSeedCut.locate` proves that the last response
suffices in ordinary order even if earlier outputs agree with it.
`WhirScalarEvidence.visible` remains a separate sufficient criterion
for replay from the actual log alone.

`WhirRepresentative.machine` constructs all four cache readers. Its
`independent` and `fixed` lemmas show that changing these readers while
keeping the evaluation generator fixed preserves both the continuation
and the whole verifier program. This allows the proof to use a verifier
with empty readers to define the set of successful executions. For each
prefix and round it chooses one such execution and reads its final
cache. This is a classical construction internal to the proof.

The comparison set of oracle worlds `G` is fixed before the exceptional
set is chosen. The result applies to runs in `G` outside that exceptional
set. For a statement covering all worlds one can take `G = Set.univ`.
Restricting `G` requires separate accounting for excluded worlds.
Two obligations remain for this construction.

- `Stable` and `Consistent` require agreement between successful runs
  in `G` with the same relevant prefix. Before eta the caches must
  select the same parent and yield the same mixed word when evaluated
  on the current instance and eta. At each point prefix only the
  corresponding extension word must agree.
- `Timing` requires ordinary ordering or an earlier identifiable seed
  for each draw. The timing bound below accounts for failures.

The representative theorem assumes both conditions. In particular,
collision control within a single run does not prove agreement across
different oracle worlds. The earlier theorems remain available for
readers that can establish the decoded values directly.

### Accounting for reader and timing failures

`WhirReaderRisk.machine` removes the comparison set, reader agreement
and query timing premises from the extraction statement. It adds
`WhirReaderRisk.risk` to the previous bound. The other inputs, including
the registered stages, link, geometry, sources and query limit, remain.
This is a quantitative reduction. The new term has no small numerical
bound yet and could make the combined bound vacuous.

For fixed parameters, let `late` be the accepted runs that fail
`Timing` and let `miss r` be the accepted runs where the four readers
`r` disagree with the final cache on the selected parent, the mixed word
at eta or a decoded extension word. The additional term is

```text
min over r of law (late ∪ miss r)
```

The union counts any overlap once. The term is at least `law late`.
`WhirFiniteExecution` proves finite range for the execution history
and the digest observations completing its cache. A read can return
only byte lists of its declared length. A hash returns 64 bytes.
Equal completed histories give the same accepted trace and cache, so
the possible mismatch events form a finite family even though the
reader functions range over an infinite class. The minimum is attained.
The minimizing readers are chosen once before the run. They are proof
objects and add no verifier work.

`WhirPrefixRisk.bound` gives a second way to estimate the extra cost.
Index a slot by a reader location and the exact transcript prefix.
For each slot, sample a comparison cache from an independent successful
run conditioned on reaching that slot. Measure how often the first run
reaches the slot and disagrees with this cache on the values it needs.
The first run keeps its original probability mass. The sum of these
terms plus `law late` bounds the joint cost. Only finitely many slots
are reachable. In each of the four locations, the events for distinct
prefixes are disjoint and their masses sum to at most one.

Consequently, if every slot's disagreement term is at most its reach
probability times `ε`, `WhirPrefixRisk.rate` gives an additional cost
of at most `law late + 4 * ε`. The remaining numerical question is
cache disagreement. Controlling collisions in one world alone does
not establish agreement between two independent runs.

### Finite bounds for cache disagreement

The earlier checked, certified, local and transfer theorems use
`WhirJointReader.joint`. It replaces the sum of conditional
disagreement probabilities in the earlier comparison bound.

1. `WhirPacketMass.logs` enumerates budgeted request logs and
   completes the first 64 bytes of every observed stream needed by
   the cache. Replay removes inconsistent answers. `restore` proves
   that the reconstructed world has the same execution packet.
   `mass` assigns each packet weight `256^(-d)` for its `d` distinct
   byte coordinates, including any completion bytes. Repeated reads
   and overlaps between hashes and streams count once.
2. `WhirFiniteReader.slots` collects the reader locations and
   transcript prefixes from successful replays. For each slot,
   `least` minimizes the weight of mismatches over all realized
   caches, including those from other prefixes. `comparison` proves
   that this minimum is at most the old conditional average, even
   for a slot of zero probability. `total` sums the minima.
3. `WhirJointReader.Plan` fixes one realized cache per reachable
   slot before the run. `exact_charge` proves that the sum of packet
   weights failing any reader check is the mismatch probability for
   this plan. A packet failing multiple checks contributes once.
   `joint` minimizes this charge over the finite set of plans.

The two `improves` theorems give

```text
joint ≤ total ≤ sum over slots x of WhirPrefixRisk.pair(x)
```

At `q ≤ 2^46`, `WhirJointReader.timing` bounds the reader risk by
`2^-163 + joint`. By `certificate`, proving `joint ≤ e` is equivalent
to exhibiting one plan with charge at most `e`. The minimizing plan
need never be computed to use a witness. The proof restricts the
candidate caches to realized ones, so this upper bound may exceed
the optimum over arbitrary readers.

These are finite mathematical expressions. Enumeration grows with
the possible oracle responses and reader assignments. The Lean
definitions use classical decisions. No small numerical value for
the concrete verifier or efficient enumeration algorithm follows
from finiteness alone.

### Same-execution cache bounds for scalar checks

`WhirCausalMachine.machine` proves two parts of extraction directly
on the budgeted verifier in `WhirRepresentative.Reached`. At
`q ≤ 2^46` they hold simultaneously outside an event of probability
at most `2^-131`. Both use the actual final cache of the same execution.
Neither conclusion requires agreement across oracle worlds.

* For all three out-of-domain points, every close polynomial matching
  the claimed evaluation is the polynomial selected by that evaluation.
* For all four folding stages, every target whose agreeing cosets
  cover at least the certificate threshold (counting all positions
  per coset) comes from a close source row by the recorded folds.

The proof uses the following steps.

1. `WhirKeyCache.simultaneous` stops the machine before its first
   contact with each key, including partial reads. It protects the
   parent seed, the four commitments selected by that seed, the mask
   and three extension roots. Fixed selectors read the root digests
   from the key. The combined charge over all touched keys is at most
   `9 * WhirCacheAgreement.risk q ≤ 2^-370`. This controls decoded
   values, including the mixed word for every eta. It allows unrelated
   cache entries to change.
2. `WhirCausalTrace.frozen` uses the actual transcript offsets and
   nonce widths. Once a frame is present, every touched key extending
   that frame yields the corresponding final word. The proof handles
   the parent commitment selected by the child seed. Including final
   cache collisions costs at most `2^-369` in total for this step.
3. `WhirCausalOod` charges the sampled point using the extension word
   available before the point stream was touched. The candidate list
   bound uses the individual domain widths 16, 15 and 14. For domain
   width `m` and degree bound `2^d`, the collision count is at most
   `2^(2*(m+16)) * (2^d-1)`. Together the three checks cost at most
   `2^-132`, including their own cache protection.
4. `WhirCausalFold` reconstructs each remaining Boolean cube from the
   word and earlier scalar responses. The current challenge stays
   hidden until the next reduction. Charging the four stages costs
   at most `2^-140` including the common cache event. The probability
   that the prior scalar view is undefined is zero.

`WhirCausalMachine.recover` combines the two conclusions when the
selected target meets the agreement threshold and the destination
row is close and matches the OOD claim. The threshold concerns the
full domain. Successful verification checks only sampled positions.

### From sampled comparisons to the initial mixed row

`WhirCausalTrial` stops the machine before its first nonempty read
of either stream for a given attempt. This includes reads at nonzero
offsets. `WhirTrialReplay` and `WhirTrialBuilder` reconstruct the
attempt from this prefix and earlier oracle values. The argument
covers both orders of the PoW and query reads. `WhirTrialCoverage`
matches all four reconstructed attempts to one accepted trace and
derives the terminal comparisons from its authenticated opening.

For grinding parameter `g`, the price per possible first read is
`2^(-g) * (floor((A-1)/2^k) / 2^b)^t`. Here `A` counts domain
elements and each coset accounts for `2^k` elements.

| Round | Index bits b | Fold bits k | Draws t | Threshold A |
| --- | ---: | ---: | ---: | ---: |
| First | 15 | 2 | 106 | 62259 |
| Second | 13 | 3 | 78 | 21626 |
| Third | 12 | 3 | 47 | 5570 |
| Terminal | 13 | 1 | 34 | 1489 |

`WhirCausalQueries.machine` charges `2^-130 + q * sumPrice g`,
where the sum includes all four rows and the fixed term includes
the scalar and cache exceptions. Multiplication by `q` accounts for
repeated attempts. For `q ≤ 2^46`, `WhirCausalQueries.numeric`
proves bounds of `2^-84` at `g = 17` and `2^-85` at `g = 18`.
These are upper bounds for this part of the argument. They give
neither an attack probability estimate nor a 128-bit guarantee.

`WhirCausalPull.machine` obtains a nearby source row in the terminal
round. In each of the other three rounds, a nearby destination row
satisfying the shift equations gives a nearby source row that folds
to it. The proof relates the ordered draws, including repeats, to the
deduplicated Merkle openings. It uses the grouped opening and mask
in the first round and the extension openings in rounds two and three.

`WhirCausalBack.correct` derives the terminal dot product from the
accepted verifier checks and proves that the rebuilt weights match
the sequential folds. `WhirCausalBack.machine` then transports
correctness through the four blocks and three shifts to obtain a
nearby initial mixed row satisfying the initial dot product.

### Extraction using one execution

`WhirCausalAlpha` replays the sumcheck messages up to the current
alpha request. `WhirCausalGamma` reconstructs the shift from the
authenticated responses, prior scalars, query order and OOD claim
and carries the state into the next block. Both use the cache from
the same execution. The current scalar stays hidden while its
difference polynomial is determined.

`WhirCausalSafety.safe` discharges `WhirCausalBack.Safe` outside
an event of probability at most

```text
2^-369 + 2^36 * q * (4 * 2 + 3 * 107) / |K| ≤ 2^-163
```

for `q ≤ 2^46`. Each block uses one adaptive bound over the
possible first reads of its alpha keys. The factor `2^36` covers
the candidate slots. The three shifts have at most 107 points each.
`WhirCausalSafety.machine` includes this cost in the bounds of
`2^-84` and `2^-85` for recovery of the initial mixed row.

`WhirCausalExtraction.machine` shows that every completed accepting
run supplies that row at the cache frozen before eta and the
authenticated group openings. Its proof uses the first source in
the four-round chain proved by `WhirRoundChain.accepted`.
`WhirCausalExtraction.detailed` retains the trace and the entire
chain alongside the extraction evidence. `WhirForkPath.Evidence` lets the
existing batching, multiplicity, lookup, GKR and lift proofs consume
this evidence. Its other alternative retains the original
`WhirFinalPath.Run` proof. The older theorems using
`WhirJointReader.joint` remain available.

`WhirCausalVerifier.Report` includes the BR and KS checks, commitment
metadata, extracted base rows, cross claims, gate equations,
separated multiplicities and the two `WhirLiftFreeze.Result`
implications. No agreement between independent oracle worlds
appears in the bound. The choice of prelude still matters.

| Theorem in `WhirCausalVerifier` | Prelude and extra requirement |
| --- | --- |
| `linked` | A supplied link for the specified prelude |
| `certified` | The original prelude with its finite certificate |
| `machine` | A checked prelude with two proof-side replays charged to the query count |
| `localMachine` | A local transcript check with the original prelude calls. The check can reject a run. |
| `unchanged` | The original pipeline with the probability of accepting and failing that check added to the bound |

`WhirCausalVerifier.localBound` bounds the probability of acceptance
without the report by **`2^-81`** for both grinding profiles under
these limits.

* The modeled verifier executes at most `2^46` commands.
* The command budget q and ledger equation count n satisfy
  `q × n ≤ 2^140`. Each lift has at most `2^64` groups.
* Both sources have 18 row variables, tail bound 228, 19 index bits
  and one fold bit.

`WhirCausalVerifier.jointLocalBound` gives the extraction report
and the authenticated four-round chain together at the same
`2^-81` bound under these limits. The chain and report use one
machine history, one final cache and one exceptional set. For the
original pipeline, `jointUnchanged` retains the extra probability
of accepting while failing the local prelude check. The joint
theorem does not assert uniqueness of the extracted application
witness.

The weaker check in `WhirPreludeJoint.guardedBound` gives the same
joint bound under the same limits. Each successful lookup branch
must record the expected challenges, GKR layers, terminal data and
delta request in its own log. The layer function can behave freely
on unused inputs. For example, the verifier always appends a nonempty
top frame before calling the layer function. `WhirPreludeBranch.strict`
proves that changing the empty-prefix case of an aligned branch can
break the old condition while preserving the verifier program and
the successful trace.

The guard is a Lean predicate on the existing prelude log. It keeps
the previous release condition, makes no additional oracle calls
and can reject runs. No runtime cost estimate follows from this.
For the original pipeline, `WhirPreludeJoint.unchangedBound` adds
the probability of accepting without the required branch evidence.
`WhirPreludeObserved.subset` proves this event is contained in the
previous loss event. `exact_mass` sums the probabilities of its
distinct reachable logs, counting each shared byte once per log.
`zero_iff` characterizes zero loss by emptiness of that finite set.
`WhirPreludeJoint.certified` also removes the term given evidence
for every successful released prelude log. The generic prelude
permits arbitrary layer functions and job assignments, so this
certificate still needs to be established for a specific instance.

`WhirBranchReview.rebuild` derives the registered groups and sums
from a successful branch. The review compares the delta field and
the expected chain inputs, including the top data and table and
layer draws. Each replayed phase must have its observations in
order within the branch log. `WhirPreludeReview.review_iff` proves
that this Boolean check on the completed path is equivalent to the
trace requirement. `WhirReviewBudget.guarded` gives the joint bound
for the resulting guard.

The unchanged verifier can tolerate some missing evidence.
`WhirReviewBudget.unchanged` retains the joint **`2^-81`** bound
when the probability of accepting without that evidence is at most
`q × 2^-133`. This proof spends the reserve from `withStages` on
the prelude alone. The joint stage proof below accounts for both
costs separately.

The test in `WhirReviewBudget.allowance_iff` uses integer arithmetic.
Among distinct reachable failing acceptance logs, let `d` count
the distinct shared bytes in a log and let `D` be the largest such
count (zero for no failures). The test checks
`2^133 × Σ 256^(D-d) ≤ q × 256^D`. This is an exact finite
specification in Lean. It uses the noncomputable oracle model and
can require exhaustive enumeration. No production instance has
been shown here to satisfy the inequality.

### Joint accounting for stages and the four-round chain

`WhirStageReserve.capacity` keeps the full `q × 2^-133` charge for
stage checks. It proves that the following additional allowances
for missing evidence still fit within the **`2^-81`** bound.

| Ledger range | Additional allowance |
| --- | --- |
| `q × n ≤ 2^137` | `5 × 2^-85` |
| `2^137 < q × n ≤ 2^140` | `2^-85` |

Every unsigned 64-bit ledger count falls in the first range at
`q ≤ 2^46`. The other profile limits above still apply.
`WhirStageJoint.unchanged` covers extraction, both stage recoveries,
their recorded draws and the authenticated four-round chain.
`WhirStageLoss.allowance_iff` charges the union of accepted runs with
missing branch evidence or missing stage draws. A log missing both
contributes once. The stage check uses the full accepting history.

`WhirAnchorLoss.allowance_iff` adds missing challenge anchors to
that union. For either union, use the same byte counts as above and
check `2^85 × Σ 256^(D-d) ≤ units × 256^D`, where `units` is 5 or 1
from the table. `WhirProbeJoint.unchanged` uses this single test for
the adaptive opening proof. An arbitrary prelude still needs evidence
for the test. For the existing guarded Lean wire verifier,
`WhirAnchorLoss.automatic` proves it directly from the release checks.

`WhirProbeJoint.wire` and `WhirInputJoint.verified` carry the chain
through wire release and parsed table inputs. One exception set of
probability at most **`2^-80`** covers the wire extraction report,
both stage records and the chain. `WhirInputJoint.by_sizes` derives
the ledger and degree conditions for unsigned 64-bit ledger counts
when each side's total row cells plus empty stage count is at most
`2^48 + 1`. These statements concern the Lean verifier. They add no
runtime checks or Rust correspondence claims.

### Ledger accounting

Only the early ledger charge depends on n. Regrouping that charge
as `2^33 × (q × n) / goldExt4Size` lets the proof bound it separately
from the terms that grow with q alone. At q = 2^46 the joint limit
allows 2^94 equations. `WhirCausalVerifier.ledger_u64` proves the
product limit automatically for every unsigned 64-bit equation count
throughout the allowed command range. `WhirLogWitness.risk_u64`
specializes the completed-log extraction result to this case.

`WhirExtractionReplay.transfer_joint` and `accepted_transfer_joint`
carry the same product limit through the extraction bound with
ideal term 2^-80. The existing preflight still checks n ≤ 2^48.
`WhirCausalVerifier.ledger_limit` derives the product bound from
that check and q ≤ 2^46, preserving the original transfer theorems.

The combined bound includes the earlier auxiliary chain allowance
`(q+1) / 2^128` inside `WhirGateTransfer.budget` as well as the new
sampling bound. This conservative accounting leaves room for a
tighter proof. The estimate concerns a modeled extraction failure.
It does not establish 128-bit security or quantify an attack.

`WhirCausalStages.localBound` and `WhirCausalStages.certified`
include cache agreement at eta and the two `WhirStageTrial.Safe`
events in the same `2^-81` bound. Fix one public stage plan and its
prefix reader per branch before sampling. `Plan.DegreeBound` requires
`h + t ≤ 2^48` when the selected stage routes a present row. This
supplies the sampling premise for
`WhirStageWire.finish`. It still takes a matching registration,
schema, physical layout, actual draw receipts, batch data, OTP
equation and masked inner claim to apply that theorem. No Rust
acceptance equivalence or concrete instance of those plans is
assumed by the numerical calculation.

### From extracted equations to both stage identities

`WhirStageAcceptance.Joint` uses one extraction for the circuit
report and the BR and KS stage conclusions. Both branches use
base row 0 for pads. Their auxiliary rows are 1 and 2 respectively.
For each matching stage, the conclusion gives measured rows and a
GKR identity for the resulting physical tables.

* `WhirStageExecution.receipts` derives the gamma, beta, row fold
  and two DEEP challenge records from one successful sampling run
  whose observations occur in order in the verifier history. The
  row fold starts from the beta output with the intervening bytes
  appended.
* `WhirStageLedger.installed` proves that a template equation
  survives the lift, terminal, GKR and multiplicity updates if its
  index lies between BR and KS or after KS and avoids the lift
  positions. For a registered mask equation in such a slot,
  `discharged` derives its zero residual from the circuit equations.
* `WhirStageAcceptance.Pads` compares just the initial pad and one
  weighted pad per physical row. By `support`, matching the four
  initial cells and the addresses with nonzero term coefficients
  suffices. The reader can differ elsewhere. Schema and layout
  need only match at the located parent.

`WhirStageAcceptance.localBound` and `certified` preserve the
`2^-81` bound and the limits above. For the original prelude
without a certificate, `unchanged` adds the probability of an
accepted execution failing the local check.

The stage conclusions remain conditional. Applying them requires
the configured main domain, matching registration and lift, an
identity transpose, the local schema and layout, the child prefix,
and evidence of the sampling run. The fixed reader must match the
prefix length, packet, beta, pads and cached words. The mask
equation must occupy a surviving slot and the masked inner WHIR
claim must hold. The proof does not yet derive these facts from
Rust acceptance or construct the concrete plans.

### Constructed stage layouts and transcript readers

`WhirStageReader.localBound`, `certified` and `unchanged` specialize
the preceding bounds to a pair of constructed stages. They use one
fixed reader specification per branch. The public shapes, books,
reader functions and byte counts must be chosen before sampling.
Messages and registrations can depend on the parent. The code
domain on both sides must be `WhirJointBatch.main`.

* `WhirStageAllocation.build` numbers representatives in registry
  order and lanes within a representative. It puts each mask check
  immediately after the corresponding lift rows. The BR block must
  fit after BR multiplicity and before the KS equations. The KS
  block must fit after KS multiplicity and within the equation
  count. The caller chooses the two block starts and reserves
  that space. `installed` proves that each mask occupies a distinct
  surviving slot. `retained` covers unrelated rows in the gaps.
* `WhirStageReader.parsed` uses two transcript cuts to recover the
  row and cross frames. The proof derives the row-fold prefix
  length and reconstructs the packet given the gamma scalar. The
  batch reader's original packet and offset are ignored.
* `WhirStageOffsets` computes the auxiliary addresses in the order
  of the blinded LiftWHIR verifier in
  `pcs/src/matrix_weighted/whir.rs`. It reserves the row cells by
  stage, table and query, then four cells per cross evaluation and
  four for the final mask. The order lemmas separate these ranges.
  `success` reduces successful modeled cursor advancement to one
  capacity check and the computed final cursor. The modeled usable
  limit is 32,264 cells. `branch` and `address` give the registration
  and its lane addresses from the same offsets used by the reader.
  `pads` needs agreement only within the allocated interval.

These constructions choose a layout. Using them for a specific
Rust instance requires checking that its shape, ordering, offsets
and available slots agree with those choices. The fixed book still
needs physical routing and an identity transpose for the selected
part. Each branch implication requires the located schema and
layout, child prefix, successful sampling trace, matching gamma
and beta, pad and cached word agreement, and the masked inner WHIR
claim. The probability estimate covers failure to obtain the
conditional report. It does not bound the probability of missing
any of these inputs.

### Checking stage challenges against the prelude log

`WhirStageAudit` replays the modeled prelude and stage sampling
programs on a tape filled from the recorded observations. The stage
program must reproduce the expected trace using the selected fuel,
and its observations must form a sublist of the prelude log.
`replay` proves that a replay satisfying this check also passes in
the original world. A value supplied by the tape for an unobserved
query cannot justify a new observation. The test also compares the
reader's gamma and beta with the recovered scalars.

`localBound` combines this test with the existing prelude check.
It obtains the report and both sets of sampling records under the
same `2^-81` estimate and parameter limits. `calls` and
`WhirLocalMachine.same_calls` show that these checks preserve the
prelude's oracle observations. Either check can reject. Local
replay work still costs computation.

For the unchanged verifier, `original` uses two finite certificates.
The new certificate covers only successful logs from the original
prelude, including its existing release condition. `certified` and
`complete` prove equivalence with coverage of all those prelude
runs. `preserves` proves equality of the prelude result and log
when the certificate holds. The certificates have not been
instantiated for Rust. Without them, `unchanged` adds the two
probabilities of accepted runs failing the corresponding checks.
They may overlap.

`recover` removes the sampling, gamma and beta premises from the
branch conclusion. The local schema, layout, child prefix, pad and
word agreement, and inner WHIR claim still need verification.

### Main WHIR rounds and the VEIL tail

`WhirMainFold`, `WhirMainInner` and `WhirMainStages` replace the inner
claim above with a sufficient condition on four rounds of the same
oracle execution. For the BR and KS branches the schedule is

| Domain bits | Fold bits | Queries | Variables left |
| ---: | ---: | ---: | ---: |
| 20 | 1 | 106 | 17 |
| 19 | 4 | 106 | 13 |
| 17 | 4 | 59 | 9 |
| 15 | 3 | 39 | 6 |

The initial word subtracts `x^(2^18) T(x)` at every domain point.
The two DEEP values use the same correction. Here `T` has 228
coefficients from the combined tail frame. The low polynomial
certificate applies after subtraction. Its agreement threshold
matches the one used for the extended first word. The proof covers
both 17 and 18 PoW bits. The charge per branch is at most
`q / 2^166 + (q + 1) * 7 / 2^131`.

`WhirVeilBatch` proves the reverse pass of batch inversion and
clears the denominators of the quotient check. At distinct points,
one incorrect evaluation makes the cleared polynomial nonzero.
For `m` evaluations its degree is at most `226 + m`. Zero
denominators must be rejected. An empty batch has no false entry.

`WhirVeilWire` derives the points from the 106 draws. Sorting and
deduplicating blocks, then using both cells per block, gives at most
212 distinct points. `WhirVeilFirst.connects` uses every original
draw in the shift, including repetitions. The shift challenge comes
before the batch proof. Its reader uses the earlier word, so the
later evaluations cannot influence that reader.

`WhirVeilOffsets` derives the end of the combined tail from the stage
length, row challenges and encoded OTP and tail frames. It locates
the query bytes backwards from the batch challenge input. This
avoids fixing the encoded PoW nonce length. A union bound over
the 213 possible evaluation counts costs at most
`213 * q * 438 / goldExt4Size` per branch. The count enumeration
is only in the proof. `first` converts the shift, query and batch
checks into the first transition given the earlier transcript,
reader and authentication conditions.

`WhirMainColumns` derives the raw cells used by the first fold
from the group and mask multiproofs. It reconstructs the quartic
mask from four lanes and adds the weighted physical rows. This
uses a collision-free final cache and the reader's agreement with
the cached row and mask words.

`WhirMainOpenings` verifies the extension-field openings on the
later rounds. The last check absorbs a 64-coefficient polynomial,
checks PoW, authenticates the blocks, compares the folded values
at the sampled points and checks the weighted sum. The cache
argument covers six adaptive snapshots, three per branch, and
collisions in the final cache. At
`q ≤ 2^46` the additional charge is at most `q / 2^381`.

`WhirMainEvidence.chain` assembles these checks and the VEIL
transition. The `Checks` predicate lists the remaining execution
evidence for each round. It includes the links between successive
roots and states. The final check takes its weights and sum from
the last sumcheck state.

The audit also accepts a path built from successful verifier
operations. `WhirMainReplay` reads the sumcheck frames and derives
the state, the folded word and the challenge records.
`WhirMainExchange` recovers the OOD point, evaluation and ordered
indices. `WhirMainSegment` combines these operations.
`WhirMainChecks` checks the group commitments, multiproofs, mask
and batch equation against the observation log.

`WhirMainPath` starts at the second DEEP challenge output. Each
later round uses the preceding transcript and root. The first
transition includes the batch challenge. `WhirMainLocator` reads
the nonce width and deduplicated query count to locate the next
sumcheck. `WhirMainRouting` installs readers for the possible
positions before the execution. The number of candidate offsets
is 1, 852, 3,408 and 13,632 respectively. These are proof
indices, with no corresponding enumeration in Rust.

`WhirMainTickets` recovers the query attempts from the history
at the first probe, including the final polynomial. It checks
the seed and query domains for counts 106, 59 and 39. A single
exceptional event covers premature seed guesses and collisions
in the first 32 bytes of touched inputs across both branches.
Its probability is at most `2^-163` for `q ≤ 2^46`. The event
that some scalar stream never completes has measure zero.

`WhirMainConfigured.path` combines the installed readers with
the observed operations. The inputs still specify how to recover
the word and state at each round start and which cache to read
at each OOD root. The template in `configured` supplies public
geometry. `independent` proves that replacing it with any other
template gives exactly the same readers.

`WhirMainInitial.install` supplies the first round reader from the
public stage description. `rows` locates each row challenge by
induction on the logged draws. `replay` also recovers the two DEEP
challenges, decodes the blinded OTP frame and reads the combined
tail before those challenges. Completed draws suffice for these
reads, with no extra probability charge. Given the stage draws,
the suffix encoding and `msg.rhs = extValue otp`, `init` proves
the first reader equality in `WhirMainConfigured.Begin`. The OTP
equality still needs to follow from the concrete stage parser.

`WhirMainCache.rounds` uses the first reader above and reconstructs
all three subsequent words. `locate` recovers the prefix ending at
the previous root frame from the transcript. The first such prefix
survives the variable-length VEIL batch. `readWord` uses that prefix
to select a cache and decode the root. The proof derives all three
root links, the state sizes and the zero rows. At this step the
`Claims` equalities are the weight function and sigma in each state.

The cache reader is fixed before the execution. For each selected
snapshot, `Window` requires agreement on the tree's target digests
with a cache between the snapshot and the final log. `ofHistory`
handles a complete cache at any such step. For a sparse cache,
`ofSparse` uses final collision freedom, sound entries and coverage
of the target digests present in the final cache. `stable` uses the
snapshot safety already charged by `WhirVeilAudit` to transport
agreement back to the snapshot. This adds no probability term.
Constructing the cache readers and matching snapshots for the
concrete execution remain obligations.

`WhirMainCarry` reconstructs the weight and sigma at all three
transitions. It recovers the gamma request from the end of the
preceding round and restricts the earlier challenge view to the
query prefix. The shift reader computes both values from the
previous state, the OOD response and the ordered query list.
The proof uses the VEIL batch check at the first transition and
authenticated extension openings at the other two. Only weight
and sigma are taken from this calculation. Both are independent
of the candidate row chosen by the shift reader.

`WhirMainReconstruct.chain` constructs the readers successively.
The second and third rounds keep their original readers when the
later blocks are filled in. Each branch now takes three fixed
cache functions on transcript prefixes. Its execution predicate
has no separate round-start state or word equalities. The audit
exposes the existing scalar sampling and seed timing exclusions
to this proof on the same event.

`WhirVeilAudit.localBound` retains both sampling records and the
shared extraction. It combines the earlier `2^-81` estimate with
both main chains, both batch checks, seed timing and cache safety for the
six snapshots and final cache, giving **at most 2^-80**
under the same size and plan restrictions. This is a bound for
the stated conditional report in the oracle model. The previous
estimate covers fewer events. No independence is required.
`original` still requires the two prelude certificates.
`unchanged` retains both additional loss probabilities.

`WhirReconstructedAudit.localBound` specializes the report to the
constructed readers for both BR and KS. Both branches use the same
event and extraction. Each branch implication takes
`WhirMainReconstruct.Execution` and produces the chain needed by
`WhirMainStages.Conclusion`. The context digests and the three
cache functions per branch are fixed before sampling. The same
certificate and loss conditions apply to `original` and `unchanged`.

To apply the report to a concrete verifier, one must still link the
schema, layout, child prefix, pads and cached words, establish the
OTP and tail encoding, and match the mask word. Each branch also
needs the snapshot matches, cache coverage and passing verifier
operations on the actual log. The reconstruction derives ticket
coverage, all reader equalities and all root links from this evidence.
These lemmas do not establish Rust equivalence or a 128-bit
end-to-end guarantee.

### Main WHIR cache coverage

`WhirMainHits` restricts coverage to the blocks actually queried.
`spine` visits the root and the path down to a single leaf. For a
list of indices `js` at depth `b`, `neededSize` bounds the union by
`js.length * (b + 1)` digests. The following counts use the number
of draws before deduplication.

| Round | Depth | Draws | Maximum path digests |
| ---: | ---: | ---: | ---: |
| 1 | 15 | 106 | 1,696 |
| 2 | 13 | 59 | 826 |
| 3 | 12 | 39 | 507 |

`Hits` compares the reader and final cache only at the queried
blocks. `sparse` proves it for a sound subcache containing a preimage
for every observed digest in the path union, given final collision
freedom. No coverage is required outside these paths. Authentication
in the actual log still runs for every opening.

`WhirMainObserved.chain` derives the four-round chain with these
local checks. `WhirObservedAudit.localBound` removes all six snapshot
matches and charges final collision freedom once for both branches.
It retains the conditional `2^-80` bound with the same parameter and
plan restrictions. Each cache function is fixed before sampling.
The queried blocks must agree with its predictions.

### Choosing readers before execution

`WhirMainRaw.Execution` describes the operations using the actual
final cache. `complete` shows how this supplies the local block checks
for that execution. The final cache depends on the oracle world,
so substituting it directly into the security theorem would leave
the choice of readers dependent on future responses.

`WhirReaderChoice` selects a joint plan for BR and KS before sampling.
It charges a completed observation log if some world producing that
log has an accepted raw branch without the corresponding execution
under the plan. The charged mass is the sum of the log weights.
There are finitely many subsets of completed logs, so a minimum
exists even though the space of reader functions can be infinite.
The selection is noncomputable. It is a proof device and does not
run in the Rust verifier.

`WhirChosenAudit.localBound` removes the fixed reader coverage premise
at the cost of an explicit `penalty`. Its bound is **`2^-80 + penalty`**.
`WhirReaderChoice.zero_iff` proves that the penalty vanishes exactly
when some fixed plan misses no execution in the specified event.
No small numerical bound on this penalty has been established for
the concrete verifier. `original` still needs both certificates and
`unchanged` still charges both additional prelude losses. The stage
links and actual verifier operations described above remain required.

### Exact reader loss and the 80-bit budget

`WhirLogReplay` proves that a completed machine log determines both
the raw and the fixed-reader execution predicates. The transition
uses the ordered query list returned by the exchange. It does not
need a new oracle draw. Replaying the final draw recovers its seed
and ordered queries too.

`WhirExactReader.exactCost` identifies the charged mass of a fixed
plan with its actual failure probability. `minimum` proves the
selected penalty is the minimum of those probabilities. `tested`
sums the weights of completed logs whose canonical replay fails.
This lets a proof use any candidate plan as an upper bound on the
selected penalty. A finite sum alone does not make the test
practical at the target query count.

`WhirReaderBudget` keeps the stage estimate and the subsequent
charges separate until the last step. For `q ≤ 2^46`, Lean proves

```text
2^-81 + WhirObservedAudit.extra(q) + 63 / 2^90 ≤ 2^-80
```

Thus a single joint candidate plan with tested loss at most
`63 / 2^90` suffices for `localBound` under the existing size and
plan restrictions. The exact budget condition can allow more at
smaller query counts. This is a sufficient threshold. The concrete
verifier's tested loss is still unknown.

### Bounding reader loss by conflicting logs

`WhirMainDemand.requests` extracts three requests from a raw branch.
Each records the input, root and ordered query indices. Lean proves
that the input determines the root. Replaying with replacement
answers preserves the arithmetic states when the requested blocks
match. The original verifier still authenticates the openings against
the actual oracle history.

For fixed extracted requests, `WhirBlockReader.criterion` proves an
exact condition for one fixed reader to cover them all. Within each
branch and round, two requests with the same input must agree on
every index queried by both. Disjoint index sets impose no constraint
on one another. Equality compares decoded field blocks.

The proof selects a representative answer separately for each
input and index. It encodes those answers in a mathematical table
with no internal Merkle nodes. Lean checks the separation of node
and leaf encodings and the injectivity of the encoded index. The
table represents a function in the reader proof. It provides no
authentication evidence and never replaces the verifier's cache.

There are three ways to account for exceptions.

* `WhirDemandConflict` selects a lighter log from each conflicting
  pair. The selection is symmetric even for equal weights. Taking
  the union across both branches charges a log at most once.
  `obstruction` proves that no fixed reader can cover both extracted
  demands of a pair responsible for a charge.
* `WhirJointCover.best` minimizes the weight of a common exception
  set across all six readers for those fixed requests. Lean proves
  this costs at most the pairwise rule. Either estimate suffices
  when it is at most `63 / 2^90` and `q ≤ 2^46`.
* `WhirFlexibleCover` allows a different valid demand for each
  active replay. A valid demand has roots determined by its inputs
  and guarantees replay under every reader covering it.
  `WhirMainDemand.characterize` extracts such a demand from any
  successful fixed-reader execution. `minimum` proves that the
  least feasible exception weight is exactly the reader penalty.
  `budget_iff` keeps the full query-dependent budget, including
  any slack beyond the uniform allowance.

These constructions use classical choice. They leave the concrete
numerical estimate open. The original program also needs the prelude
and stage certificates for `original`, or pays the two additional
loss terms in `unchanged`.

### Charging only false polynomial conclusions

`WhirFalseOpening.bad` requires a returned packet, both stage
traces and a raw execution on at least one branch whose opening
has no `WhirMainInner.Inner` witness. A log with valid openings
contributes nothing even when a fixed reader cannot replay it.
Missing stage traces remain covered by the stage theorem.

For each plan, `observed` is the event that a fixed reader
replays a false opening. `forget` proves that every such execution
is also raw. `partition` proves the exact equality

```text
law bad = law observed + law residual
```

Each probability equals a sum over completed logs. The residual
is contained in the old joint reader failure event. If both
branches have false openings, replaying either one suffices to
exclude the log from the residual.

`WhirRawAudit` pairs the original stage extraction with the two
implications from raw execution to polynomial witnesses. It does
not require reconstructing a fixed-reader chain for a valid
opening. The earlier chain theorem remains available when the
chain itself is needed. `previous` proves the earlier reader
budget suffices here too.

For `q ≤ 2^46`, `WhirFalseOpening.price` and `numeric` give

```text
9 × law observed ≤ 9 × WhirObservedAudit.extra(q) ≤ 8 × 2^-81
```

Thus `8 × law bad ≤ 9 × law observed` for one fixed joint plan
suffices for `law bad ≤ 2^-81`. Together with the stage charge
of `2^-81` this gives `2^-80`. This is a probability-weighted
coverage test. It also works when the bad event is empty. The
coverage fraction for the concrete verifier remains unproved.

### Registration by auxiliary root

`WhirRootRegistration.Registry` chooses a job and both public
registrations from the auxiliary digest. Each payload can still
depend on the entire outer parent. The source uses the main code
and reads the schema and public layout using the located delta
parent's auxiliary digest. `resolve` uses the proven equality
with commitment root zero to align these two lookups.

`WhirRegisteredAudit` carries both resulting identity implications
on the same extraction as the circuit checks. This specialization
discharges the code, schema and layout equalities by construction.
It applies when the auxiliary root fixes the template. For arbitrary
packet families the general theorem remains available. No Rust
correspondence is assumed to follow from this specialization.

The identity implications still require raw executions, child
transcript prefixes, pad agreement and word agreement with the
registered groups. The query, size, plan and false-opening bounds
remain explicit. For the original program, `original` requires
the two certificates and `unchanged` instead includes the two
additional loss terms.

### Recovering the child prefix from the first GKR challenge

`WhirUniqueScalar.bound` proves that, outside an event of probability
at most `q² / goldExt4Size`, two completed challenges with the same
profile, tag and value must have the same input prefix. The argument
stops at the first exposure of the later stream. It can replay an
earlier coefficient collector without reading the target stream.
The union bound ranges over the earlier request index and the
first exposure of the target. The theorem needs no independence
assumption on the prover’s choice of transcript prefixes.

`WhirMuAnchor` uses this result with the first GKR mu tag. A stage
head must contain a prefix with a logged receipt for the registered
mu value. The located GKR path has a receipt for the same value,
so its prefix coincides with the one inside the stage head. The
lookup trace proves that the delta child starts that prefix.
`appended` supplies the receipt whenever the stage head extends
the transcript of a successful matching GKR execution.

`WhirMuGate.search_iff` reduces each receipt test to at most one
candidate offset per log entry, obtained from exposed key lengths.
A candidate succeeds only if replay yields the required value and
its observations are a sublist of the log. `finite` characterizes
the prelude certificate by these tests on successful replay logs.
The total number of possible logs can still be large.

`WhirLinkedAudit` removes the child-prefix premise from both
registered identity implications. A single collision charge covers
both branches. The three versions have different scopes.

* `localBound` adds the receipt test to the local Lean verifier.
  Its prelude makes the same oracle calls and can reject more inputs.
* `original` keeps the original program and uses a receipt certificate
  alongside the prelude and stage certificates. `WhirMuGate.preserves`
  proves equality of prelude outputs and logs under this certificate.
* `unchanged` keeps the program and accounts explicitly for the
  probability of accepting without the required receipts in addition
  to the earlier two losses.

For `q ≤ 2^46`, the checked inequality is

```text
9 × WhirObservedAudit.extra(q) + 8 × q² / goldExt4Size ≤ 8 × 2^-81
```

Thus the earlier eight-ninths coverage condition still suffices.
That version still requires pad and source-word agreement.

### Recovering the pads from the same extraction

`WhirAdaptiveAudit.localBound` removes the `Pads` premise from both
branches. Each branch uses the same extracted auxiliary memory
`e.base 0` that satisfies the circuit equations. The measurement
statement now refers to `unmasked { d with mem := e.base 0 }`.
The reader's memory can be arbitrary. The proof does not assert
that this memory equals the extracted one.

The ledger fixes a single linear combination of the pad values.
To justify using the extracted pads throughout the batch, the
proof accounts for the fact that extraction can finish after the
challenge has been sampled.

* `WhirAdaptiveMemory.protect` stops the cache before exposure of the
  target stream and enumerates at most `2^36` candidate memories.
  The auxiliary root and cache agreement place the actual extracted
  memory on this list. A test with at most `E` bad values per memory
  costs at most `WhirForkCache.budget q + q × 2^36 × E / goldExt4Size`.
* `WhirAdaptiveRows` replays the earlier coefficients with an
  accumulator that is a function of memory. `WhirAdaptiveGamma`
  handles both DEEP challenges. `WhirAdaptiveJoint` combines the
  three bounds into a common agreement set for the rows.
* `WhirAdaptiveStage` substitutes the extracted memory on eligible
  prefixes. The child prefix and the logged draws prove eligibility
  for the accepted stage. The ledger equation now suffices for
  unblinding. `WhirAdaptiveLink` uses the registered layout and mu
  receipt to obtain the circuit identity.

For `q ≤ 2^46`, `WhirAdaptiveAudit.numeric` and `relative` prove

```text
9 × WhirObservedAudit.extra(q) + 8 × WhirAdaptiveAudit.penalty(q) ≤ 8 × 2^-81
```

The penalty includes the mu collision, cache protection and both
stage bounds. The same eight-ninths coverage condition therefore
suffices for the conditional 80-bit result. The `original` and
`unchanged` variants retain the certificate and loss accounting
described above. This proof adds no verifier checks or oracle calls
to the corresponding versions in `WhirLinkedAudit`.

Concrete coverage, raw execution evidence, agreement of the reader's
words with the committed words and correspondence with Rust remain open.

### Identifying the word source by row address

The first-round witness in `WhirMainCache.FirstRound` already states
that the reader gets its words from a particular set of groups in
the final cache. The old execution predicate hides which groups.
`WhirRowAddress.Execution` retains their physical row addresses.
An address consists of the context digest, commitment digest, row
count and row index. `exact_range` proves that existentially hiding
the address map recovers precisely `WhirMainRaw.Execution`.

The same addresses yield identical words for every cache, even if
the groups have different numbering or include extra unused groups.
`WhirAddressAudit` specializes the group layout to a function of the
auxiliary root. Its two circuit identities follow directly from
executions with the registered addresses. No separate comparison of
the `2^20` field values per row is required. This specialization adds
no probability cost and has the same three verifier variants.

The address restriction matters. An arbitrary raw execution only
provides *some* address map. Applying this result to Rust still
requires showing that the first-round witness uses the registered
addresses and constructing the execution evidence. The next result
discharges the coverage obligation from this earlier argument.

### Bounding every false opening with the execution cache

`WhirProbeAudit.localBound` gives the same conditional circuit
identities at error at most `2^-80` without a coverage hypothesis.
In particular, it requires no fixed reader plan, estimate of the
fraction of false openings observed by a plan, or separate proof
of `WhirAdaptiveAudit.Budget`.

The issue is that the cache at the end of execution can depend on
the very challenge being bounded. The proof handles two kinds of
challenge separately.

* For query positions, `WhirShortCache` retains the inputs needed
  to read extension words. It excludes the 51-byte proof-of-work
  inputs and all inputs longer than 728 bytes. `WhirProbeLength`
  proves the query inputs exceed that cutoff from the stage
  transcripts and the final polynomial commitment. At the first
  relevant probe, `WhirProbeCache` uses the earlier cache and
  charges for a later change to any selected word.
* For field challenges, `WhirScalarRoots` bounds the probability
  that a reader changes when it replays earlier scalar requests
  with the final cache. `WhirScheduleRoots` proves the respective
  root counts are 0, 2, 4 and 6 for the four fold and sumcheck
  readers, and 1, 3 and 5 for the shifts. Each out-of-domain
  evaluation needs one destination root.

`WhirProbeObserved.chain` keeps the length proof with each ticket.
`WhirProbeBack.sound` then transports correctness from the final
polynomial through all four rounds. `WhirProbePrice.price` bounds the
entire false-opening event on both branches. For `q ≤ 2^46`,
`WhirProbeAudit.numeric` proves

```text
WhirProbePrice.extra(q) + WhirAdaptiveAudit.penalty(q) ≤ 2^-81
```

The other half of the error budget covers the existing stage audit.
The parameter bounds are `q × n ≤ 2^140`, at most `2^64` groups per
side and `degree + t ≤ 2^48` for each selected stage with a present route.

The local theorem uses the Lean verifier with enforced prelude,
draw and mu checks. For the original verifier, `WhirProbeAudit.original`
requires certificates for those three checks. `unchanged` instead
adds the three explicit failure probabilities. All three results
still condition each circuit identity on execution with the registered
row addresses. They do not establish that Rust produces these traces.

### Deriving both executions in a checked Lean verifier

`WhirFinishedAudit.verified` gives a verifier whose successful result
implies **both** circuit identities for the same extraction, outside
an event of probability at most `2^-80`. The extended Lean verifier
derives the group limits from the primary observation budget. The
ledger and degree bounds still apply. The verifier runs these checks.

1. `WhirWirePrelude.extend` runs the two main openings after the
   prelude constructs the parent. The auxiliary root selects each
   branch's registered group layout. Any existing prelude gate sees
   the extended log. The program also enforces the prelude, stage
   draw and mu checks.
2. `WhirMainWire.verify` checks the OTP and tail encoding, executes
   the sumchecks and exchanges, authenticates the columns and later
   openings, and checks the final polynomial. Each round passes its
   updated sumcheck state, transcript and commitment to the next.
   `WhirMainWire.execution` constructs the intermediate witnesses
   from a successful run and the final cache comparisons.
3. `WhirWireAudit.binding` compares the two stage readers' words and
   masks with the registered columns and mask trees in the cache.
   The release rule rejects a mismatch. `WhirWireAudit.receipts`
   supplies both executions with their registered addresses, so
   neither execution is a premise of the final circuit conclusions.

`WhirWireAudit.command_floor` proves that every successful release
satisfies

```text
21 × (left groups + right groups) + 40 ≤ q.
```

In the first round each group requires a binding hash, at least one
leaf hash and 19 Merkle levels. Each branch also authenticates a mask
with at least one leaf and 19 levels. `WhirGroupBudget.branch` counts
observations even when they repeat a key. Since `q ≤ 2^46`, both
group counts meet the cache bound. If the minimum cost exceeds `q`,
release is impossible. The count applies to the Lean oracle program
before digest completion.

There are two ways to obtain the cache for the comparisons. The
distinction matters because a short transcript read can expose a key
without returning its full 64-byte digest.

* `WhirLoggedAudit.verified` uses just the bounded machine log.
  It rejects if an exposed key matching a Merkle node, column or
  descriptor encoding lacks a complete response. The encoding
  tests are conservative prefix and length tests. The monitor adds
  no oracle requests.
* `WhirFinishedAudit.verified` requests the missing digests after
  the bounded run. `WhirDigestFinish` deduplicates the relevant keys
  and proves the extra list is empty exactly when the log is complete.
  `WhirFinishedAudit.run_eq` proves equality with release on the
  full digest cache and identifies the exact appended observations.
  The primary run, including both main openings, uses at most
  `q ≤ 2^46` observations. Completion brings the total to at most
  `2q`. It cannot change any earlier challenge or the primary log.

Both versions model supplied Lean proof data and use noncomputable
definitions, including whole-word equality. Soundness alone does
not prove honest proofs pass these checks. The work still needed for
the deployed verifier includes mapping Rust bytes and grouping to
these inputs, establishing the reader and mask bindings for honest
executions, and proving that Rust acceptance entails the same checks.
The request bounds count observations in the oracle model.

### Physical tables, shared trees and slot allocation

`WhirTableAudit.verified` specializes the completed-digest verifier to
registered table layouts. Each table has at least one physical row.
The stage premise `Plan.DegreeBound` requires the gamma and beta
degrees to sum to at most `2^48` only if the selected stage routes
a physical row to a present record. A stage with exclusively missing
routes satisfies it automatically, even with a positive physical row
count. The original product check suffices by `Plan.Fits.degreeBound`.

For a present route, `WhirStageDimensions.routed` proves

```text
gamma degree + beta degree + 1 ≤ total row cells + stages with zero row cells.
```

The referenced table stores at least one full row per query. Its
cells therefore cover the gamma degree plus one. Each other stage
contributes at least one cell or counts as empty. The proof allows
repeated routes and different query counts across stages.

For a packed reader, `WhirStageDimensions.sparse` derives the stage
premise if the empty stage count fits in the number of base-field
cells allocated to cross values. The row and cross blocks together
occupy at most 32,260 cells before the four mask cells, so the degree
sum for a present route is at most 32,259. If every stage has a
positive-width table, `reader` already suffices. Other layouts can
use `by_size` or the direct degree check.

The remaining numerical premises are the two plan bounds, `q × n ≤ 2^140`
for the ledger and `q ≤ 2^46` for the primary run. The
theorem takes well-formed layouts. `WhirTableWire.parsed` characterizes
success of the Lean layout check by the physical row total, nonempty
tables, row and slot bounds, matching counts, distinct slots and
complete membership.

The ordering rules follow `resolve_lift_groups` and the LiftWHIR
multi-root verifier in `pcs/src/whir.rs`.

* A singleton has its own table key even if its digest repeats. Joint
  trees use the tree digest as key. Multiproofs follow first occurrence.
* Challenges use table order and physical row order within each table.
  A Merkle leaf uses slot order, then row order, then block lane.
  `WhirTableRows.combined` proves the two indexing schemes produce the
  intended weighted sum including the mask. `WhirTableBytes.encoded`
  derives the fixed-width column preimage with the flattened element
  count and little-endian field words.
* The Lean layout keeps one descriptor binding per table. At the cache
  predicate level, `WhirTableProof.exact_check` proves equivalence to
  checking one concatenated opening per shared tree together with all
  descriptor bindings and the mask opening. This equivalence covers
  acceptance of the column checks. It does not identify the two
  programs' oracle request sequences or running times.
* `WhirFlatOpening.checked_iff` starts with lists of raw field words
  per queried block, as supplied by the grouped opening. It checks
  the distinct query count, two lanes per physical row and eight
  words per mask block. The proof recovers each submitted list at
  its query position, so the defaults used for unqueried positions
  cannot affect the checked leaves. `authenticated` connects the
  weighted sum over these lists to the first-round opening under
  the cache bindings and collision exclusion used above.

Rust now charges each newly allocated slot vector against the number
of input tables before allocating it. `WhirSlotScan` models this
accounting step. Successful prefixes reserve at most the table count,
and a complete valid layout exhausts the budget exactly. Invalid
layouts can consequently fail earlier with a different error.

From FormalProof4FHE, run `scripts/check-hasteboots-lift-slots` with
the Aeneas toolchain installed. It extracts `reserve_lift_slots` from
`pcs/src/whir.rs`. The Lean theorem `lift_slots.reserve_exact` checks
both outcomes for arbitrary machine words. The helper returns `None`
exactly when the request exceeds the budget. On success it returns
the exact natural-number difference. For a valid layout and one
representative per previously seen group, `lift_slots.reserve_valid`
proves that charging a new group succeeds and preserves the remaining
budget formula. This step assumes the inputs represent that budget
and the new group's size. The script checks the call site textually.
The caller's error handling, group lookup and allocation remain outside
the extracted proof.

The Rust partition test compares all 168,421 layouts of zero through
four tables over two roots with declared counts one through four and
in-range slots against an independent sort-by-slot implementation.
Separate cases exercise invalid slots and lengths. The SHAKE256-512
test constructs descriptor and column bytes independently, including
nonuniform row counts, permuted slots and both serialization buffer
paths. These are regression checks. A proof that the Rust parser and
loops implement the Lean definitions is still needed.

The targeted Rust checks can be repeated from HasteBoots with
`cargo test --locked -p pcs --lib whir::` and
`cargo test --locked -p vfhe --test packed_whir_pbs`.

### Checking the public dimensions and selected layouts

`WhirCheckedAudit.verified` gives the same exceptional-set bound
of `2^-80` for a Lean verifier that checks the four numerical limits
and the selected table metadata. The theorem no longer asks the caller
to supply proofs of those limits or a valid layout for every digest.
It still uses the ideal shared oracle, typed stage specifications,
registry, machines, payloads and a nonzero batch parameter.

* `WhirPlanBudget.preflight_iff` proves that the public check is
  equivalent to the primary command and equation bounds and both
  plan bounds. For positive row count `r`, set `limit = 2^48 / r`
  using integer division. Check `t ≤ limit` and compare `4 + extra`
  to `(limit - t + 1) / queries`. The stage width equation supplies
  the positive query count and relates this comparison to the degree.
  A zero row count always satisfies the product bound. An accepted
  layout still needs at least one table with positive row count.
* `WhirCheckedAudit.run_eq` rejects a failed preflight with an empty
  log. `WhirCheckedAudit.calls` bounds the full log including digest
  completion by `2^47` entries.
* `WhirTableInput.test_iff` relates the finite metadata test to
  `Valid` and the row total. Empty table families reject immediately
  after preflight. For nonempty families the machine is defined even
  on malformed metadata using placeholder columns. The final screen
  checks both sides at the returned parent's auxiliary digest.
  `WhirInputAudit.accepted` proves an exact acceptance equivalence.
  A malformed selected layout can never be released. No validity
  condition is imposed on an unselected digest.
* `WhirCheckedAudit.unchanged` compares the checked verifier with
  `WhirFinishedAudit.verifier` on the corresponding parsed layouts.
  When preflight and all layouts pass, their return values and full
  observation lists agree in every oracle world, even on rejection.

### Rust checks for stage and linear batching

Both deferred LiftWHIR provers and both verifiers now use
`deferred_lift_layouts` in `pcs/src/matrix_weighted/whir.rs`.
The row count is the sum of physical row counts across tables, including
tables missing from an individual stage. Dense layouts use the checked
product of the table and row counts. Custom layouts go through
`LiftRowLayout::new` to check row dimensions, indices and coverage.
No bytes are added to the transcript.

Before scanning the stages, `check_lift_layouts` rejects physical totals
above 2³⁹ for each deferred LiftWHIR batch. The check reuses the total
already computed for the stage budget. It adds one comparison per
batch and no oracle calls. See the
[80-bit bound](#full-80-bit-bound-with-checked-physical-row-counts).

For each stage the adapter calls `lift_stage_fits` with that physical
total, the canonical query count, the matrix width and the number of
stages. All four dimensions must be positive. The check is equivalent to

```text
rows × ((queries × width − 1) + (stages − 1)) ≤ 2^48.
```

This adapter still enforces the original product bound. The tighter
Lean estimate above leaves the runtime check unchanged.
The adapter also covers generic matrix widths below four. The Lean stage
specialization uses `width = 4 + extra`. Checking every stage can reject
a configuration even if one selected stage fits. In `snarks/src/zk_aux.rs`
the auxiliary prover and verifier also check that the number of recorded
linear identities is at most `2^48`. The extra anchor contributes degree
zero. These changes can reject oversized configurations and malformed
custom layouts previously passed to the deferred adapter.

The matrix adapter canonicalizes each shared query list once per stage
or multi-root batch. It still checks each table's response count and
width. The blinded prover also checks that the real and masked stages
agree on their ordered queries and virtual NTT size. If the query
representations differ, it compares the canonical forms. Mismatched
stages now fail before allocating masks. Validation order can change
which error is reported for invalid inputs.

From FormalProof4FHE, run `scripts/check-hasteboots-lift-budget`.
It extracts the Rust arithmetic helpers, the query mapping and budget
loops, physical row loop, row layout structure, Goldilocks
conversion helpers, allocation block builders, shape scans, offset loops and
auxiliary cursor with Charon and Aeneas.
The proofs are in
`interop/aeneas/calibrated-statement/LiftBudgetProof.lean.in`,
`LiftCanonicalProof.lean.in`, `LiftPositionsProof.lean.in`,
`LiftCursorProof.lean.in`, `LiftOtpSequenceProof.lean.in`,
`LiftBlockProof.lean.in`, `LiftShapeScan.lean.in`,
`LiftRegistrationProof.lean.in` and `LiftCheckedOffsets.lean.in` in the
same directory.

* `map_exact` covers the extracted mapping loop, including early exit
  on a callback error. `map_success` relates every output to its input
  at the same position. `ordered_counts` applies this to both levels
  of the adapter, preserving the list of query counts even for repeated
  queries and stages of different lengths.
* `scalar_exact` and `norm_value` cover every 64-bit input. The result
  is below the Goldilocks modulus and represents the same field value.
  `entries_exact` lifts this conversion to a whole slice in order.
  `pair_exact` checks both selector matrices against the native shape
  predicate, including zero width and overflow of the squared width.
* `query_exact` characterizes both errors and success for one query.
  `stages_ok` relates each successful stage, query and matrix pair
  to its original position. `responses_ok` checks the response count,
  row widths and each converted row on success.
* `read_normalized` and `read_both` prove that the native matrix
  and pair readers return the same result before and after conversion,
  including failure. `query_meaning` ties this equality to successful
  execution of the modeled query callback.
* `cost_exact` covers all machine inputs. `stages_exact` proves that
  the Rust loop on a slice of query vectors returns the same result
  as the Lean list check. This includes the first failed check and
  the empty slice. The enclosing Rust adapter rejects an empty slice
  before calling the loop. For matching inputs, `all_stages_exact`
  characterizes success by a positive row count and the product
  bound for every part of the registered stage book.
* `dense_exact` and `total_exact` prove that each row total returns
  the exact natural number when it fits in a machine word, and
  `None` on overflow. `layout_total` derives equality with the
  registered row count from the individual table sizes. On a 64-bit
  target, `layout_complete` proves that a matching layout satisfying
  the selected plan bound cannot overflow this computation.
* `registered_of_layout` and `preflight_of_loops` connect the
  extracted computations to Lean preflight. They use the physical
  sizes per table, matrix width and lengths of the canonical query
  vectors. The cast to `u64` preserves these sizes on both 32-bit
  and 64-bit targets.
* `input_registered` derives the canonical query dimensions from
  the original stage shapes on successful conversion. On a 64-bit
  target, `input_budget_iff` combines this with row counting and
  proves that the row and stage budget checks pass exactly for a
  positive registered row count with every stage in budget.
* `Accepted.query_at` identifies the low-variable prefix of each
  canonical query by stage and query index. `Accepted.query_read`
  proves that each selector in the constructed stage query has the
  same field matrix as the canonical reader. The construction uses
  a nonempty stage list, successful conversion, width at least four,
  a valid lift split and a low-variable cube of at most `2^18` lanes.
  It derives the query counts, polynomial degrees and stage count.
* Both deferred verifiers call `stage_positions` for each stage before
  processing its responses. The lookup now uses `queried_pos[s][u]`
  for stage `s` and table `u`. The prover retains its table-first
  lookup. Invalid indices can now be reported before a malformed
  response in an earlier stage.
* `slots_total` covers both rejection and success. `slots_iff` proves
  that the lookup succeeds exactly for nonempty lists of distinct,
  in-range indices. `position_map_iff` lifts this criterion to every
  stage in the input slice. The caller checks that the slice itself
  is nonempty. `slots_success` proves that the result has one slot per
  table. A slot contains position `j` exactly when the stage requests
  that table at `j`. `Routes.indexed` uses the extracted mapping
  loop over the original stages. `Routes.missing_order`
  proves that traversing the absent slots in table-first order yields
  the missing claims in the order used by the wire reader.
* `Instance` uses the same dense or custom physical sizes for the row
  scan and the table metadata reader. The ordered table indices
  determine the row lengths and the missing claims, with tables
  outermost and stages innermost. `Instance.cells_exact` and
  `Instance.cross_exact` prove that these lengths fit the 64-bit
  wire representation on successful checks.
* `Routes.route_at` maps a global physical row to its table and
  local row. `lookup_pos` identifies the requested table position.
  `pair_distinct` and `pair_rank` identify each missing table-stage
  pair by its unique vector index. `Routes.pair_length` derives the
  64-bit bound from the length of the actual cross-block vector.
  The reader uses successful row and stage scans. It no longer
  needs a separate positivity hypothesis for every table.
  The verifier still checks table validity on acceptance.
* Both auxiliary allocators call `reserve_aux`. `reserve_exact` covers
  all machine inputs, including arithmetic overflow and capacity
  rejection. Either error leaves the cursor unchanged. For the
  audited profile with 32,768 cells, 106 initial queries and extension
  degree four, `calibrated_limit` derives the usable limit of 32,264
  from the Rust tail and blinding-slot functions.
* `trace_shape` characterizes a successful sequence of translated
  allocations on the modeled requests by its capacity check and
  final cursor. `issued_row`, `issued_cross` and `issued_mask`
  locate the individual calls returning the offsets used by
  `WhirStageOffsets.reader`.
* The blinded LiftWHIR verifier passes the actual masked vectors to
  `checked_lift_offsets`. This extracted Rust function checks the stage
  count, constructs the row blocks, checks the row lengths, constructs
  the cross blocks and checks the cross lengths. Only then does it
  call `lift_otp_offsets` once, with
  one block per queried table in stage order, one block per missing
  pair in table-first order and a final mask request. Each block
  specifies the request count and length. The verifier stores the
  returned offsets for later use.
* `CheckedLift.classify` covers any allocator in the extracted interface.
  A block construction or shape error returns the incoming allocator
  state unchanged. `success` and `allocation_error` characterize both
  results after validation. The outgoing state is the one returned by
  the allocation loop even if a reservation fails. Earlier reservations
  remain in effect. The Rust test
  `checked_lift_offsets_validate_before_reserving` checks invalid plans
  and forces a failure at each reservation in a small valid plan.
* `ShapeScan.visit` proves that an indexed scan of equal-length slices
  returns the first mismatch or the success value after the last entry.
  It accounts for both bounds checks and the checked increment.
  `cells`, `tables`, `rows` and `crosses` apply it to the four extracted
  loops. The row scan distinguishes mismatches in stage count, table
  count, query count and cell count. The cross scan checks the number
  of missing claims and the physical row count of each claim.
  `rows_iff` and `cross_iff` prove equivalence with the corresponding
  nested list checks for arbitrary payloads, including empty lists.
* `Blocks.rows` and `Blocks.crosses` characterize successful runs
  of the four extracted block builders. `Routes.rows_eq` derives
  each request count from canonical queries and its length from
  checked multiplication in claim order. `Routes.cross_eq` uses
  the position vectors to recover missing pairs in table-first
  order. These proofs cover custom layouts and the dense layout
  modeled in Lean. They do not establish that every input succeeds.
  Invalid row or cross plans now return a block construction error
  before allocation.
* `Otp.sequence` checks all three extracted allocation loops against
  the translated cursor callback. It proves that the nested output
  lengths match the block counts and that the flattened offsets
  follow the successful calls in order. `Otp.plan` identifies the
  block expansion with `WhirStageOffsets.requests` for the 64-bit
  quartic profile. `Routes.Replay.allocated` derives execution on
  this plan from successful construction and allocation on the
  returned blocks. `Routes.Replay.reserved` derives the trace.
  `Otp.indexed` proves equality of the nested return values with
  `rowStart` at each stage, table position and query, and with
  `crossStart` at each missing vector and row. `Instance.offsets`
  includes both array equalities, the flattened offset sequence
  and the final mask position in the report.
* `Instance.exact_shape` holds before the transcript and table tests.
  `Instance.preflight` derives the two plan bounds from the extracted
  guards without independent dimension equalities.
* `WhirVirtualNTT.Plan` specifies polynomial sizes and the GKR stage
  position. The script reads these fields from the masked stage
  literals in the two canonical builders and checks that the real
  stages use the same tags. It generates `role0Plan` with six stages
  and `role2Plan` with seven. Their zero-based GKR positions are 3
  and 5 respectively. Lean checks both positions and derives the
  identity transform from each direct tag. The reader takes its
  selected position and weight functions from this plan.
* `WhirVirtualNTT` proves both inverse identities at field level,
  including the native bit-reversed order. Scaling the first entry
  by N and the reversed tail by -N in each of the four coordinates
  yields the transpose. `Instance.virtual_dot` proves the dot product
  identity for every block of a virtual stage using the scalar
  Goldilocks forward kernel and a table in a reachable cache.
  The theorem requires the matching power-of-two tag and input length.
  The total Lean function uses zero outside its supported parameters.
  This convention makes no claim about Rust error handling.
* `NativeGoldNttInverse` models the scalar inverse on functional buffers.
  It reads the stored inverse twiddles and normalization constant from
  the constructed plan. `word_reverse` connects the plan's 64-bit
  reversal and shift to the recursive forward-kernel permutation.
  `reciprocal` uses the complementary write index to show that each
  inverse lookup cancels the forward multiplier. `cancel_stage`
  accounts for the factor of two in each butterfly. The breadth-first
  and depth-first proofs cover the 1024-element cutoff and both
  recursive halves. The proof of `inverse_exact` constructs a forward
  preimage for arbitrary weights and cancels all factors with
  `plan.nInverse`. `canonical_input` also covers input u64 reduction.
* `NativeGoldSimdInverse` checks both AVX2 and AVX-512 inverse
  kernels against this scalar model. The inverse butterfly multiplies
  the difference by its twiddle. The stages visit increasing strides
  and halve the twiddle offset before each read. Above 1024 words
  the recursive halves run before the final butterfly stage.
  `stage_layout` bounds the initial cursor, the two data slots and
  the inverse twiddle slot. `stored_words` and `scale_word` identify
  the raw inverse array and normalization factor in the constructed
  table. The Goldilocks wrapper uses scalar normalization after both
  vector paths. `run_exact` gives equality of the output words.
  `inverse_words_match_odd_root_interpolation` tests every coefficient
  at sizes 16, 32, 512, 1024, 2048 and 4096. It starts from arbitrary
  evaluation words and uses direct interpolation with u128 arithmetic.
* `Instance.virtual_inverse` connects both scalar weight paths to the
  installed reader for each tagged block and reachable cached table.
  The functional models describe a direct formula and symmetric swaps
  with a separate midpoint update. Both give `WhirVirtualNTT.lane`.
* Both Rust paths call `transpose_lane` after the native inverse.
  The extension path reuses one scratch lane for all four coordinates.
  `LiftTranspose.lean.in` checks the extracted loop for every nonempty
  slice and total multiplication callback. `Transpose.finish` tracks
  the untouched interval and bounds both cursor updates. At the
  midpoint both reads precede either write, so the stored result
  contains one scale factor. `Transpose.gold_lane` specializes this
  to the Solinas multiplication model and proves equality with
  `WhirVirtualNTT.lane` given the scalar inverse model's output.
* The Rust transpose uses lazy Goldilocks products. The lift checker
  runs `GoldArithmeticProof.lean.in` on the working tree's scalar
  operations and extracts the scale conversion from `From<usize>`.
  On a 64-bit target, `Transpose.finish64_exact` checks scaling,
  negation and reversal on every raw word of a nonempty lane of
  the specified length. `Transpose.lazy_lane` identifies the result
  with `WhirVirtualNTT.lane` when the input agrees with the scalar
  inverse in the field. The theorem permits different stored words
  for the same field element. The Rust regression compares these
  results with independent 128-bit modular reduction at the modulus,
  the largest u64 and other boundary values.
* The arithmetic extraction uses the portable carry correction.
  `gold_arithmetic.carry_exact` proves that a bit-vector model of
  the x86-64 ADD and 32-bit SBB sequence gives the same correction.
  Source checks guard the assembly and field trait bindings. The
  proof assumes the modeled instruction semantics and register
  behavior. Compiled code remains outside this extraction.
* The 64-bit concrete table now requires `TransparentWrapper<u64>`.
  Goldilocks derives it on its transparent u64 representation.
  The forward, inverse and monomial operations use the checked
  bytemuck slice interface. Forward and inverse share the extracted
  `canonicalize_chunk` with packed tables. `Transpose.kernel_input`
  proves exact equality of the resulting raw words with the canonical
  encoding of the input field elements.
* In `LiftInversePipeline.lean.in`, `Transpose.Kernel` specifies the
  effect of `inv` followed by `normalize` on canonical inputs.
  `scalar_output` discharges this interface for the functional scalar
  model. `scalar_pipeline` composes the extracted canonicalization and
  lazy transpose with that model, given a constructed table, matching
  length and 64-bit target. `extension_pipeline` proves the transpose
  after recombining four coordinate lanes. It assumes the input lanes
  represent the extension coordinates and uses the same kernel
  interface.
* `LiftCoordinates.lean.in` discharges that coordinate premise for
  packed rows of four raw words. The forward and transpose paths both
  call `ntt_coordinates`, which gathers one coordinate, transforms it
  and writes it back. The checker extracts the shared `copy_coordinate`
  loop. `Coordinates.sweep_prefix` proves that arbitrary initial
  scratch contents are overwritten and that each writeback leaves
  unprocessed coordinates intact. `Coordinates.packed_pipeline`
  derives the transpose of the decoded rows under the kernel interface.
  `Coordinates.scalar_coordinates` supplies the scalar model for that
  interface.
* `LiftCoordinateDriver.lean.in` connects the extracted driver to that
  model. `Coordinates.extracted_eq` checks the outer loop and both
  copy callbacks against the four-step sweep for any lane transform.
  `Coordinates.allocated` derives the scratch length and initial words
  from the driver's allocation. `Coordinates.driver` gives the
  transpose under the kernel interface and `Coordinates.scalar_driver`
  instantiates it with the scalar model. `Transpose.simd_output`
  discharges the kernel interface for both vector models, and
  `Coordinates.simd_driver` supplies them to the extracted driver.
* `LiftSimdAdjoint.lean.in` ties the forward and inverse models to
  the registered verifier. For one full block with a matching tag,
  a reachable cached table and a 64-bit target, `Instance.virtual_simd`
  identifies the decoded driver output with the installed transpose.
  For every coefficient row of that length, its inner product with
  this output equals the inner product of the forward transform with
  the input weights. The forward and inverse backends can be chosen
  independently. Both use stored words from the same plan.
* The checker extracts the binomial field's fixed-size array and the
  three members of the extension trait used by the driver. It drops
  unused trait bounds. `Coordinates.degree` verifies the degree for
  the four-word specialization. `read_component` checks the slice
  access for every valid index. `write_component` proves that updating
  the array replaces exactly the selected raw word. The driver proof
  uses these extracted methods on `BinomialExtensionField U64 4`.
  Source checks guard the GoldilocksExtension4 type alias and the
  forwarding adapter from Rust closures to `LaneTransform`. The CPU
  dispatch, intrinsics, physical in-place memory operations and
  bytemuck implementation remain outside the proof.
* `WhirNttBlocks.execute_block` proves that each completed chunk
  update preserves every other block in the current buffer.
  `Instance.virtual_dispatch` proves rejection of incomplete chunks
  and equality to the registered weights for both paths given a
  matching power-of-two tag and reachable table. Below 4096 elements
  the schedule is sequential. At and above 4096 the theorem permits
  any permutation of the complete block indices.
* `LiftWeightBlocks.lean.in` derives that permutation for a model
  of Rayon's indexed split tree. Each internal node halves the
  chunk count. Its choices interleave the two child completion
  lists while preserving each child's order. `jobs_perm` proves
  that no block is duplicated or dropped, including uneven splits.
  The serial path visits the range in order. `run_exact` reads
  each slice from the current raw buffer, calls the transform
  and writes back only that slice. `reject` stops an incomplete
  buffer before any transform.
* `WeightBlocks.registered` starts with the registered stage
  geometry, a matching virtual tag and a reachable cache. It
  supplies a table through the modeled initialization path,
  even on a cache miss. For a 64-bit target and whole blocks,
  the packed coordinate driver and four independently scheduled
  base-field pipelines agree at every output index. The decoded
  output equals the installed transpose. The forward inner-product
  identity holds on each block for arbitrary coefficient words.
  `WeightBlocks.independent` proves equality of the raw result for
  any two split trees and any two per-block AVX2 or AVX-512 choices.
  This holds separately for packed rows and for each base lane,
  including empty inputs and rejection of incomplete chunks.
  The model uses the extracted coordinate and transpose code with
  the functional SIMD kernels. Rust and Rayon must implement the
  modeled disjoint slice accesses and successfully finish their work.
  The checker guards Rayon's slice producer and fallible reduction
  sources for review.
* Both weight paths call `weight_block_plan` before table initialization.
  The extension path reuses its logarithm across all chunks.
  `LiftWeightPlan.lean.in` proves the extracted Rust helper's result for
  every pair of machine sizes, including zero and the largest power of
  two. `reject_checked` returns before the model runs any transform on
  a zero size, non-power of two or partial block. `dispatch_power`
  connects the returned logarithm and parallel flag to the schedule
  above. `stage_complete` derives divisibility from the registered
  geometry for a row of length `2^low * width`. `registered_checked`
  then gives the packed and base-field identities for that row.
  The caller still has to supply the matching stage tag and row length.
  The checker pins the Rust wrappers for review. The wrapper control
  flow and Rayon execution remain modeled.
* For the base-field path, `LiftQueryLane.lean.in` extracts the
  per-lane builder through Aeneas. `QueryLane.build_exact` proves
  the allocation length, unit-vector initialization, reverse order
  of query pairs, doubling of the active prefix and buffer swaps.
  The output is a right fold over the pairs with zero padding up
  to the full logical row length. The proof covers shorter queries
  and an empty query. It uses the registered bound of at most
  `2^18` words per row.
  `QueryLane.registered_lane` feeds that buffer into the checked
  base-field dispatch and proves each output block equals the
  table's field transpose. It needs the registered depth and tag,
  a lane below the width and a query no longer than the depth.
  `QueryLane.Implements` requires the arithmetic callback to
  overwrite the doubled prefix with the specified expansion,
  independently of the previous scratch contents.
* `LiftQueryRows.lean.in` discharges that callback condition for
  a sequence of selected kernels. `dense_exact` proves that
  `query_dot_pair` evaluates both row-by-column products using
  the extracted Goldilocks multiply and add reductions. It needs
  two square matrices with the row's width. `scalar_exact` gives
  the two scaled words. `inner` and `outer` verify the extracted
  `expand_query_rows` loops, including row boundaries, the two
  output positions and independence from old scratch contents.
  `registered_rows` composes these results with the extracted lane
  builder and the checked base transpose.
  The proof represents a zero fill by a replicated list.
* `LiftQuerySelect.lean.in` verifies the extracted row scan and
  matrix-pair selector for positive width and two square matrices.
  `diagonal_exact` checks the entire scalar-identity condition in
  the Goldilocks field, including noncanonical input words.
  `select_exact` chooses dense multiplication as soon as either
  matrix fails the test. It chooses zero fill only if both scalars
  are zero. The base builder stores one selected kernel per pair
  before launching the lanes, sharing the decisions across lanes.
  `fold_same` proves that the full sequence of optimized expansions
  agrees with dense multiplication after decoding the words.
  `registered_pairs` connects the ordered map of extracted selectors,
  the padded lane and the checked transpose for each lane index.
  The Rust iterator collection, closure bindings, slice fill
  implementation and outer Rayon collection remain source review
  boundaries.
* The extension builder now uses the same `query_kernel` selector.
  `LiftExtensionRows.lean.in` verifies the extracted `extension_work`
  branch decisions and `extension_side_into` loops. Both zero checks
  happen before chunk processing. The dense branch requests parallel
  execution at 1024 cells and the scalar branch at 2048 cells.
  `dispatch_exact` proves both side results for a complete input
  row and two output slices of the registered width, independently
  of their previous contents. Each of the four Goldilocks coordinates
  equals the corresponding row-by-column product. `bulk_zero` covers
  the separate whole-buffer fill for two zero matrices.
  `arithmetic` checks coordinate addition and scaling against the
  extracted Goldilocks reductions. The checker pins the Rust binomial
  operations and wrapper for review.
* `LiftExtensionBuffer.lean.in` verifies the extracted mutable split
  and reassembly in `extension_pair_into` with `pair_exact`.
  For positive widths and correctly sized buffers, the model of
  zipped chunks covers every row once. Distinct rows write disjoint
  ranges. `column_exact` relates each of the four output coordinates
  to the base-field expansion, including the whole-buffer zero case.
  `independent` proves field equality across modeled serial and
  parallel schedules and initial scratch contents. The wrapper
  still supplies the buffer shapes. The correspondence between the
  model and the pinned iterator and Rayon sources and the binding
  of coordinate operations remain review boundaries.
* `LiftQueryBatch.lean.in` models the two full scratch buffers of
  `build_batched_weights_for` before lane padding. Given one seed
  row per query, `build_exact` proves that the decoded output equals
  the sum of independent full expansions. This covers empty and
  singleton batches, distinct suffixes and fully shared queries.
  `shared_exact` computes the shared length by taking the minimum
  of zipped matching runs. Each comparison uses the checked
  Goldilocks equality on the stored words in the zero and one
  matrices. `matrices_exact` proves equivalence to comparing
  decoded entries, including lazy words, at the registered width.
  The checker pins the derived equality and field order of both
  matrix types. Lean models the vector and iterator comparisons.
  `loop_exact` verifies the extracted `expand_weight_query` loop.
  It derives the active slice bounds from the starting cell count,
  width and remaining query length. Each iteration reads the last
  remaining pair, writes twice the active length, restores the
  mutable slice and swaps the two vectors. `execute_exact` proves
  that both capacities in elements suffice throughout the expansion
  and that the first returned vector contains the result. The model
  carries both vectors across queries and into the shared prefix.
  `add_exact` covers coordinate-wise addition of the active rows.
  Linearity lets the common prefix run once on their sum. The proof
  requires square matrices, a positive width and a final length
  that fits in `usize`.
* `LiftQuerySeed.lean.in` verifies the extracted `batch_seed_into`
  loop used by both branches. The helper writes the current power
  before advancing it and scales each claim term by its base-field
  value. `run_exact` proves that the helper writes the first row
  in place and preserves the rest of the buffer. `prepare_exact`
  expands the query suffix in that buffer. `stream_exact` carries
  both buffers, the accumulated rows, the power and the claim
  across queries. `QuerySeed.build_exact` connects this loop to the
  batching theorem and identifies the decoded claim with
  `sum_i gamma^i * values[i]` over the flattened query-major values,
  starting at exponent zero. It assumes one width-sized value row
  per query and allows arbitrary initial scratch contents.
  `QuerySeed.multiply_exact` advances the power using the four
  extracted coefficient computations. `root_four` establishes the
  defining equation for the Goldilocks extension generator and
  `decode_quartic` relates the stored coordinate order to evaluation
  at that generator. The loop carries the returned words into the
  next iteration, including noncanonical representations.
  `pair_exact` proves that zipping equal-length lists preserves
  query order and consumes every value row in order.
* `LiftWeightLayout.lean.in` connects the seed and claim theorem to
  the final table. `copy_exact` verifies the extracted
  `copy_weight_lane` helper. The model returns the dense buffer
  directly when both sizes match. Otherwise it copies each row
  into a zero-filled table. `finish_exact` and `unique` cover
  every modeled chunk schedule, including the parallel branch
  at 4096 cells. The active words are preserved exactly. All
  unused lanes and all words beyond the active rows remain zero.
  `WeightLayout.build_exact` includes the empty batch and preserves
  the weighted claim. `paired_exact` states the table result in
  terms of the original queries and the claim in terms of the
  original value rows. `dimensions` checks machine shifts and products
  when the variable counts fit the platform, each row fits its
  lane allocation and the total variable count covers the logical
  and lane variables. `QueryBatch.allocate_exact` and
  `allocateSlice_exact` use Aeneas's `alloc.vec.from_elem` to
  verify the repeated zero rows for the scratch vectors, suffix
  accumulator, empty result and padded table. This establishes
  element counts and initial contents assuming successful allocation.
  Memory availability and the correspondence of Rust chunk iterators
  to the schedule remain outside the proof.
* `LiftCanonicalBatch.lean.in` connects the plain single-commitment
  path to these results. After the modeled `canonical_claims`
  succeeds, `checked`, `query_rows` and `rows_exact` derive the
  matching row counts, query lengths, square matrix sizes and
  response widths from the validated traversals. `build_exact`
  specifies the padded table and weighted sum on the original
  inputs, including noncanonical words. The next proof supplies
  the width and layout bounds for the plain parameter path.
  `agree` shows that for the same gamma the plain verifier's
  nested loop gives the same decoded claim as the prover's seed
  loop. It checks the embedding into coefficient zero and uses
  the extracted quartic multiplication for both products. This
  result concerns the claim supplied to WHIR. It assumes a common
  challenge and does not prove transcript security or acceptance.
  The checker tracks the canonicalization wrappers, the plain
  branches of `open_many` and `verify_many` through claim construction,
  and the base-field embedding in Rust. Their correspondence to
  the Lean control flow, iterators and field dispatch remains a
  source review obligation.
* `LiftPlainLayout.lean.in` models the size checks in the plain
  parameter constructors for fewer than 12 logical variables.
  `lane_fit` uses the checked square of the width to show that
  rounding the lane count up to a power of two fits on both
  32-bit and 64-bit targets. `setup_exact` covers the minimum
  one-variable table and the optional ZK padding. With ZK enabled
  it proves that at least `4 * initial_queries + 64` words remain
  beyond the base table, using the count passed to `new_zk`.
  The next proof uses this size guarantee for first-round openings.
  `dimensions_exact` verifies the machine shifts and row products.
  `PlainLayout.agree` derives the batch layout premises from the
  modeled size checks. Constructor correspondence and the semantics
  of Rust's checked arithmetic and power-of-two rounding remain
  source review obligations. The model omits unrelated setup
  checks such as availability of an NTT root.
* `LiftPlainHiding.lean.in` proves an exact counting result for the
  base-field values in the first oracle's opened blocks. For any
  fixed list of block draws, `gold_hiding` gives the same number
  of random suffixes producing any specified event for any two
  tables of the same layout. Thus independent uniform suffix
  words hide the table from this observation. The proof uses no
  random oracle.

  The first fold opens at most four words per draw. If the draws
  cover q distinct coordinates, `budget` reserves the final q
  suffix words and leaves at least 64 other random words.
  Holding those earlier words fixed, `fixed_head` and `split_eval`
  identify the fixed coefficients and shifted Vandermonde terms.
  `perm` composes the Möbius suffix permutation with
  `shamir_vandermonde_rs_hiding_bijective` from `LiftWhirAndGkr`.
  The extracted root check and bit reversal give distinct nonzero
  evaluation points. `observe_exact` connects the extracted
  Möbius and DIF drivers through zero padding. `blocks_exact`
  restores the original draw order, including repetitions.
  `all_count` sums over the earlier random words.

  The generic result assumes successful modeled setup and root
  checks, a domain covering the table, and the encoder's load and
  transform contracts. `ofPass` supplies the FFT contract from the
  extracted DIF driver. The staged implementation is covered below.
  The source checks track dispatch, block slicing and the seeded
  `StdRng` path.
* `LiftAdaptiveBlocks.lean.in` extends this result to an observer
  who chooses each first-oracle block after seeing the previous
  replies. The observer can use independent coins and repeat
  addresses. `play_iff` reconstructs the addresses from a candidate
  sequence of answers. `flat_count` uses the same length of random
  tape for every sequence, even when the number of distinct
  addresses changes. `fiber_count` then reduces the count for
  each answer sequence to the fixed-draw result.

  With independent uniform field words, `gold_simulator` proves
  that using an all-zero table gives exactly the same acceptance
  count for every test on the observer's coins, addresses and
  returned values. The strategy has the query budget passed to
  `new_zk`. An observer that stops early can ignore later replies.
  The proof uses no random oracle.

  For uniform 32-byte seeds, `seeded_bound` bounds the difference
  in acceptance rates between two tables by the sum of two
  distinguishing advantages against the field sampler. Each test
  runs the same observer with one table fixed. The bound gives
  no numerical guarantee for `StdRng`. We assume the concrete
  sampler's pseudorandomness for these efficient tests. If each
  advantage is at most ε, the resulting gap is at most 2ε.
  The seed must be fresh and independent of the observer's coins.
  The implementation still has to use the modeled seed and draw order.

  For Goldilocks, `LiftWordTape.lean.in` reduces this assumption to
  tests on raw RNG words. `WordTape.read` fills the whole suffix
  from one tape, consuming rejected words without advancing the
  output position. `gold_step` identifies the candidate with the
  extracted Rust computation. For each fixed tape length, `fiber`
  proves that every completed suffix has the same number of raw
  preimages. `gold_hiding` then derives equal acceptance counts
  directly from uniform 64-bit words. Both games count an exhausted
  tape as a failure to accept.

  `WordTape.seeded` bounds the gap for a sampler that completes on
  some finite prefix of each seeded stream. For any analysis length
  f, the bound adds the distinguishing advantages of three tests on
  the first f raw words and the ideal probability of exhaustion.
  Two tests run the observer with one of the two tables fixed.
  The third checks whether the suffix was incomplete. If each raw
  advantage is at most ε, the gap is at most 3ε plus the ideal
  exhaustion probability. No retry limit is imposed on the prover.

  For a suffix of length s, let W(f,s) count tapes producing a
  particular suffix. With M = 2^64 and p = 18446744069414584321,
  W(f,0) = M^f and W(0,s) = 0 for positive s. For positive f and s,
  W(f,s) = (M − p) W(f−1,s) + W(f−1,s−1).
  `exhaustion` gives the complementary count, so the ideal
  exhaustion probability is 1 − p^s W(f,s) / M^f.

  `SeedHybrid.blocks` removes the requirement that every seed
  eventually completes. It compares the two tables in each
  direction. To bound the first acceptance rate minus the second,
  one test checks that the prefix completes and the first table
  is rejected. Another checks that it completes and the second
  table is accepted. The absolute gap uses the larger of the two
  sums obtained by switching roles. If each test has advantage at
  most ε, the absolute gap is at most 2ε plus the ideal exhaustion
  probability. The observer may count a nonreturn as acceptance
  or rejection, using the same convention for both tables.
  These are unconditional probabilities over the original seeds.

  This argument covers block values alone. The separate leaf
  oracle model below adds the Merkle root and authentication paths.
* `LiftStagedFFT.lean.in` supplies a Goldilocks encoder for the
  adaptive proof. `execute` loads the table and suffix, calls
  the extracted Möbius stage loop, zero-pads the coefficients
  and computes one codeword before answering any block queries.
  `simulator` proves equal acceptance counts with an all-zero
  table using this computation. It requires the modeled setup,
  an accepted root and matching message and domain lengths.

  `step_exact` shows that skipping a zero right half preserves
  the butterfly result and establishes the active prefix for
  both children. `twiddle_exact` covers the power progression
  starting at one and the restart at each 2048-word chunk.
  `run_exact` follows the squared root down the tree. It covers
  the break below length 128, the small DIF fallback and the
  cached serial driver for any plan lookup. `execute_exact`
  relates the returned blocks to the adaptive proof's reader.

  The model uses snapshots of disjoint chunks, field arithmetic
  for the upper stages and canonical words at the serial boundary.
  Rust scheduling, word representations at that boundary, and
  the concrete SIMD and cache dispatch still require correspondence
  with the model. The Rust test `staged_fft_prefix_and_chunk_boundaries`
  compares those paths with the reference DIF output.
* `LiftAuthPath.lean.in` checks the single-leaf authentication path
  for a full binary tree. `generated` connects the extracted
  layer builder to the root and all indexed paths. The path starts
  with the leaf and has one sibling per level. `walk_exact` checks
  the offsets into the flat array. `climb_exact` reconstructs the
  tagged root in the correct left and right order for any node
  hash. This includes a tree of depth zero. The Rust query and
  check loops are source-checked models. The builder still needs
  its layer writer and initialization contracts.
* `LiftLeafROM.lean.in` isolates an ideal leaf hash table for one
  fixed commitment context and round zero. The table has an
  independent uniform digest for each address and payload pair.
  `frame_inj` proves that the modeled fixed-width `WHB1` frames
  distinguish such pairs for addresses fitting in 64 bits.
  `frame_node` separates them from internal node frames. The
  node hash can be any fixed function independent of this table.

  `real_eq` swaps the table entry for the actual payload with
  the entry for a fixed zero payload at each address. This
  permutation preserves counts even when the payload depends
  on the entire random suffix. `LeafROM.simulator` then shows
  exact equality with the zero-table simulator under uniform
  suffix draws. The strategy and test receive the root and can
  inspect every path, including before choosing their first block.
  They also see the decoded block values and the chosen addresses.

  The observer has no separate access to the leaf hash table.
  The result allows arbitrary stored bytes in the leaf payload
  but does not give the observer raw field representatives.
  It does not cover other transcript inputs, other rounds or
  full transcript hiding. Concrete hash and RNG security remain
  assumptions.
* `LiftBlockGuess.lean.in` bounds guesses of unopened decoded
  blocks. For any fixed history of adaptive openings, `conditional`
  proves that each possible value at a fresh address occurs equally
  often over uniform suffix tapes. This includes repeated openings.
  The proof adds the fresh address to the history and permutes only
  its coordinates. `gold` checks that the plain ZK layout leaves
  enough suffix space for this extra block.

  With block width `b = 2^fold(k)` and field size `|K|`, the chance
  that any of `q` guesses hits is at most `q / |K|^b`. The guesses
  may use all decoded replies and need no independence from each
  other. Each guess uses the same history, so the padding budget
  needs room for only one extra block regardless of `q`.

  `BlockGuess.seeded` adds one distinguishing advantage for the
  concrete seed expander and field sampler. The test checks for a
  correct guess with the table fixed. Its coins can include an
  independent ideal hash table. As in `seeded_bound`, we assume a
  fresh uniform 32-byte seed and leave the numerical advantage
  for efficient tests as a concrete RNG assumption.
* `LiftPublicLeaf.lean.in` allows the observer to alternate between
  adaptive openings and public leaf hash queries in one round.
  `Game` lets either request depend on every earlier response and
  permits early termination. The observer can start with every leaf
  digest. The Goldilocks theorem gives it the Merkle root and all
  authentication paths computed with a fixed node hash.

  The real experiment hashes the encoded blocks and answers queries
  from the same uniform table. `swap_read` uses a private extra
  column to make those leaf labels independent of the witness.
  The simulator samples a zero witness with a fresh uniform suffix.
  It uses the independent label for a matching query at an opened
  address and a separate random table for all other queries.

  `compare` tracks the opening history at each request. A query
  that guesses a fresh block can distinguish the two experiments,
  even when the observer later opens that block. The proof charges
  this event at the time of the query using `BlockGuess.conditional`.
  Repeated openings and repeated hash queries are allowed.

  For either Boolean outcome, `gold` bounds the real probability
  by the simulator probability plus `q / |K|^b` and one seeded
  sampler advantage. Here `q` counts public leaf queries. The proof
  concerns decoded blocks in a single fixed context.
* `LiftWireLeaf.lean.in` extends the single-round simulation to
  serialized Goldilocks blocks. Plain WHIR now normalizes each
  base codeword in place after the FFT, before computing the
  leaves. Hashing and openings read the same buffer. The prover
  also normalizes plain grouped, batch and mask codewords. This
  adds one linear pass, parallel at 65,536 words. Newly generated
  roots can change where the FFT previously left a lazy word.
  Verification and the general Goldilocks serializer are unchanged.

  `serialized` uses the extracted normalization loop to show that
  every block in the ordered output has exactly the eight-byte
  little-endian encoding of each decoded value, including across
  chunk boundaries. `frame_inj` distinguishes address and block
  pairs in round-zero `WHB1` frames when the address fits in 64 bits.

  `run_eq` and `sim_eq` translate observers that see and query
  payload bytes into observers on decoded blocks. A query outside
  the canonical image gets an answer from a separate fixed table,
  even if a lazy word would decode to an already opened value.
  The result holds for every choice of that independent table.
  `WireLeaf.gold` preserves the same query budget and seeded bound.

  This theorem covers one plain commitment at a fixed context and
  round. The proof still relies on the FFT correspondence, ordered
  chunk writeback and the source bindings for serialization and
  hashing. The Rust test `plain_codewords_have_unique_wire_bytes`
  checks both serial and parallel normalization, equivalent input
  representatives, direct byte access and agreement between scalar
  and eight-way hashing.
* `LiftGroupLeaf.lean.in` covers one joint plain WHIR tree at
  round zero. Each opening reveals the same address in every row.
  `count` factors the number of tapes compatible with an opening
  history into the product of the row counts. `joint` proves that
  uniformity at a fresh address survives this grouping. The proof
  uses a separate uniform suffix for each row. Reusing the same
  suffix across tables would invalidate the counting argument.

  For `G` rows of `b` elements per block, `GroupLeaf.gold` bounds
  the probability of either Boolean outcome by its probability
  with zero witness tables, plus `q / |K|^(G*b)` and one joint
  sampler advantage. Here `q` counts public hash queries. The
  observer has the tree view and may interleave hash queries and
  openings. It can compute the public slot roots from the common
  root and the slot metadata. `seeded` compares independent
  uniform seeds of 32 bytes each against independent uniform
  field tapes. The raw-word reduction below also applies to this
  joint test. The parent RNG still has to supply fresh seeds.

  The serial encoder uses `SparseFFT.evaluation` with a zero-padded
  input buffer and any cache schedule. `serialized` concatenates
  the canonical blocks in table order. For groups of size two or
  more, `frame_inj` distinguishes address and payload pairs for
  a fixed group shape and context, with addresses fitting in 64
  bits. The `WHG1` frame has one total element count. Its tag
  separates it from `WHB1` singleton leaves and internal nodes.
  The Rust test `plain_group_suffixes_and_leaf_bytes_follow_table_order`
  reconstructs every suffix, the next parent RNG word and every
  leaf digest for a three-table commitment.

* `LiftSharedLeaf.lean.in` covers multiple trees of the same shape
  and context, including the case where a mask leaf and a witness
  leaf have identical inputs. They use one public leaf hash table.
  An opening gives all witness blocks at the chosen address. The
  observer sees the tree views and may interleave openings with
  queries on arbitrary payload bytes.

  `reduce` fixes all but one witness tree and queries the common
  table for every leaf of the other trees. `change_tree` sums over
  the fixed tapes. `hybrid` replaces each witness tree in turn with
  a fresh commitment to zero witness tables, still using the same
  public oracle. Each replacement pays for two comparisons to the
  one-tree simulator. The simulator keeps the auxiliary trees intact.

  With `g` witness trees, `d` auxiliary trees, `N` leaf addresses,
  `G` rows per tree, block width `b` and `q` public leaf queries,
  `SharedLeaf.gold` bounds the increase in probability of either
  Boolean outcome by `2*g*(q + (g-1+d)*N) / |K|^(G*b)` plus
  one joint seeded sampler advantage. Use the tighter one-tree
  bound above when auxiliary trees are absent and `g = 1`.

  `LiftRawLeaf.lean.in` reduces the field-sampler term in the
  serialized, grouped and shared-tree bounds to tests on raw
  Goldilocks RNG words. For each seed, the expansion has to finish
  on some finite prefix of that seed's stream, in the order modeled
  by `WordTape.read`. The analysis takes the first f words per seed.
  One test accepts when all suffixes finish and the observer's event
  holds. The other accepts when all finish and the event is false.
  Both reject on exhaustion.

  Let ρ be the probability of completing one suffix on f uniform
  words, given by p^s W(f,s) / M^f above. For L independent seeds,
  the field-sampler term is bounded by the larger of the two joint
  raw-word distinguishing advantages plus 1 − ρ^L.
  `RawLeaf.wire` uses L = 1, `RawLeaf.group` uses L = G and
  `RawLeaf.trees` uses L = gG. This replaces the sampler term once.
  The public leaf query costs and the assumptions on the hash stay
  the same. No numerical advantage for the deployed RNG is assumed
  by the reduction itself.

  `LiftSeedHybrid.lean.in` removes the per-seed completion premise.
  `run` gives the unique suffix whenever some finite prefix produces
  it. Otherwise it gives no result. `prefix_agrees` proves that any
  completed prefix fixes the result for the whole stream. The
  analysis length f can be shorter than the actual run.
  For a single serialized tree with a uniform seed, `SeedHybrid.wire`
  charges one test of the raw stream plus 1 − ρ.

  The grouped and shared-tree proofs handle a parent generator that
  supplies all L seeds from one random input. For the one-sided
  probability bounds in `SeedHybrid.grouped_leaf` and
  `SeedHybrid.shared_leaf`, the entire sampler cost is at most

  `δ + L ε + (1 − ρ^L)`.

  Here δ bounds one test distinguishing the parent's output from
  L independent uniform seeds. The test expands at most f words per
  seed and checks that all suffixes complete and the observer's
  chosen event is false. This one test suffices because the theorem
  bounds the probability of the event from above. A bound for the
  opposite event uses its corresponding test.

  The hybrid replaces one child stream at a time. Each test uses
  one challenge stream, independent seeds for the other real streams
  and independent uniform words for streams already replaced.
  ε bounds each such single-stream advantage, including the work
  needed to simulate the other streams and the observer. The nested
  argument covers g trees of G rows with L = gG. It requires no
  separate joint child-stream advantage or assumption that the
  seeds are distinct. The bound still requires independent observer
  coins and concrete RNG security for the indicated tests. It leaves
  the implementation of the parent and child generators abstract.

  `forest_none` identifies a missing batch result with at least
  one row for which every finite prefix fails to fill the suffix.
  `nontermination` bounds this probability by the same expression
  δ + L ε + (1 − ρ^L), using the completion test alone. The hiding
  bounds already charge for this possibility. No second failure
  term is needed. This gives neither a worst-case running time nor
  a guarantee about the distribution conditional on termination.

  `LiftSuffixBudget.lean.in` bounds the ideal exhaustion term
  without evaluating W on large inputs. For Goldilocks suffixes
  of length s, take f = s + r raw words per row in the analysis.
  `SuffixBudget.bits` proves that 1 − ρ^L is at most 2^(−b) for
  L rows when a positive integer a satisfies both inequalities

  * 2 (s + r) (2^a − 1) ≤ 2^32
  * L 2^b ≤ 2^(ar)

  The proof weights the rejection recurrence by powers of 2^a.
  The first inequality bounds the resulting growth factor by 2,
  giving a per-row exhaustion probability at most 2^(−ar).
  The second inequality budgets for the whole batch.

  The following Lean theorems each give an exhaustion term at most
  2^(−128) for any L ≤ 2^32.

  | Maximum s | Extra words r per row | a | Theorem |
  | --- | --- | --- | --- |
  | 2^20 | 15 | 11 | `SuffixBudget.upto_20` |
  | 2^24 | 23 | 7 | `SuffixBudget.upto_24` |
  | 2^30 | 160 | 1 | `SuffixBudget.upto_30` |

  These are sufficient analysis lengths. The prover still stops
  drawing when it has filled the suffix. The RNG tests must be
  budgeted for f words per row. Their distinguishing advantages
  and the public leaf query cost remain separate terms.

  The result holds for every fixed auxiliary codeword independent
  of the witness tapes and the oracle. In particular, for a mask
  tree with the same number of rows, one may fix the mask draws
  and give their values to the observer. It can compute the mask
  openings and the mask claim for public weights. Independence of
  the mask and witness seeds in the concrete implementation remains
  an RNG assumption. The Rust test
  `shared_mask_and_group_use_the_same_leaf_table` deliberately
  matches every mask input to a group input and checks equality
  of roots and opened blocks, the claim and proof verification.

  This is a round-zero hiding bound. It does not justify revealing
  the mask together with a linear combination of witness and mask.
  Composition with the combined sumcheck, later rounds, mixed group
  shapes and full transcript hiding still need separate arguments.
* `LiftMaskedBatch.lean.in` studies the field values in
  `prove_shared_multi_root_inner`. The observer sees the mask claim,
  batching challenge and entire combined evaluation table, then
  adaptively opens witness and mask blocks at common addresses.
  This covers deterministic computations on those values, including
  the initial sumcheck input.

  For fixed public blinded claims `v`, `MaskedBatch.gold` uses fresh
  uniform witness suffixes, four uniform mask rows and an independent
  uniform mask claim pad. Each witness pad is determined by its true
  claim and `v`. The simulator samples a wire mask claim `c` and a
  normalized table `z` independently. With `r` witnesses and nonzero
  `eta = pick(v, c)`, the combined table is `eta^r * z`. The simulator
  uses zero witness heads and fresh suffixes, then subtracts the
  normalized witness contributions from the encoded blocks of `z`
  to recover the corresponding mask blocks. The offset is the batched
  wire claim minus the weighted sum of the combined table.
  For unblinded true claims, `padded` instead needs weights that
  vanish on the suffix and preserves the mask claim during simulation.

  The blinded bound charges the probability of zero `eta`.
  `zero_count` gives `1 / |E|` for a fresh uniform additive challenge
  shift. This freshness requires a separate transcript argument.
  The field proof also leaves open how public claims depend on prover
  randomness and how to simulate Merkle queries given the combined
  table. Concrete RNG security remains an assumption.
  The Rust test
  `blinded_combination_reconstructs_offset_sumcheck_and_mask_blocks`
  checks the offset, first sumcheck polynomial and opened mask
  coordinates against the prover.

* `LiftMaskedProbe.lean.in` lets the observer see the wire mask
  claim and normalized combined table. It may interleave round-zero
  openings with `q` yes-or-no guesses. Each guess names an address
  and targets one witness row's block, the whole witness group,
  or the entire mask block across all four coordinates. Opening an
  address reveals all witness blocks there. The observer can reconstruct the mask
  block using `actual_mask`.

  For a nonempty batch and the same fixed public blinded claims
  and ideal draws as above, `MaskedProbe.gold` bounds the difference
  in acceptance probability by `q / |K|^b + Pr[eta = 0]`, where
  `b` is the block width and `K` is the Goldilocks base field.
  The simulator uses zero witness heads and answers guesses at
  unopened addresses with “no”. At opened addresses it answers
  consistently with the simulated blocks.

  To see why the denominator uses one base-field block, fix all
  witness rows except one. For nonzero `eta`, that row has a
  nonzero coefficient in some mask coordinate. A correct guess
  of the whole mask block determines the remaining witness block.
  `pivot` counts these successes and `compare` bounds adaptive
  probes without assuming independence after each missed guess.
  This argument covers equality tests on decoded blocks.

* `LiftMaskedWire.lean.in` extends the same bound to arbitrary byte
  queries for one nonempty witness group and the quartic mask in a
  fixed context, with 64-bit leaf indices. The witness group must
  have a size other than four. `injective` uses the distinct singleton
  tag for one witness and the length of the group payload otherwise.
  `label_bytes` identifies both trees' leaf labels with responses
  from the same byte oracle. Canonical leaf inputs have independent
  uniform labels. Other inputs use an arbitrary fixed function.
  The Rust test `masked_leaf_frames_match_scalar_and_batched_hashes`
  checks the frame bytes against both hashing paths at arities one
  through five, with identical blocks repeated at different addresses.

  The observer sees both trees' labels, the wire mask claim, the
  batching challenge and the combined evaluation table. It can
  request joint openings and interleave them with hash queries.
  `exchange` permutes the oracle draws so each committed leaf has
  a fresh label. `compile_eq` translates queries to block guesses.
  The batching challenge can depend on all leaf labels and wire
  claims. `MaskedWire.gold` charges `q / |K|^b` plus the probability
  of a zero challenge, averaged over the labels and wire mask claim.
  `shifted` gives the latter term as `1 / |E|` given an independent
  uniform additive shift.

* `LiftMaskedShared.lean.in` handles one four-row witness group
  and the quartic mask with the same observer and ideal draws.
  Both trees use the same `WHG1` frames and read one public oracle.
  If the two payloads at an address coincide, both trees receive
  the same label. The observer still sees the combined table.

  For `q` byte queries, `A` leaf addresses and block width `b`,
  `MaskedShared.gold` bounds the difference in acceptance probability
  by `2*q / |K|^b + A / |K|^(4*b) + Pr[eta = 0]`. The zero challenge
  term uses the independently sampled labels of the simulation.
  Each byte query can test both a witness payload and a mask payload.
  The simulator gives priority to the mask label on a double match.
  `shuffle_read` proves this rule after permuting the oracle draws.
  Replacing the two trees' labels with independent draws can change
  the result only if some leaf inputs coincide. For each fixed mask,
  `collisions` counts the witness tapes matching all four rows at one
  address and sums over addresses. It needs no independence between
  addresses.

  The Rust test `blinded_mask_and_group_share_exactly_one_leaf`
  deliberately correlates witness and mask values, adding
  `X^b - 1` to one witness polynomial so only the first leaf matches.
  It checks the leaf digests, distinct roots and blinded verification.
  This exercises collision handling outside the independent sampling
  model.

* `LiftMaskedGroups.lean.in` covers multiple witness groups of
  arbitrary positive sizes, including repeated sizes, singleton
  commitments and groups with the same shape as the mask. It fixes
  the context and group layout. A group's ordered list of global
  row indices determines its leaf bytes. Different groups must use
  disjoint rows. The observer sees all leaf labels, the wire mask
  claim, challenge and combined table. It can interleave joint
  openings with arbitrary byte queries to one shared oracle.

  With `g` witness groups, `q` queries, `A` addresses and block width
  `b`, `MaskedGroups.gold` bounds the difference in acceptance
  probability by
  `(W*q + A*P) / |K|^b + Pr[eta = 0]`.
  Count the four-row mask as one tree. W is the largest number of
  trees with the same row count. P counts unordered pairs of
  distinct trees with the same row count. For example, witness
  group sizes 1, 2, 2 and 4 give W = 2 and P = 2. The two pairs
  are the two size-two groups and the size-four group with the mask.
  The challenge term is averaged over independent simulated labels
  and the wire mask claim. `shifted` evaluates it for a fresh uniform
  additive shift. The single-group bounds above are tighter.

  `frame_size` and `address` show that equal frames imply equal row
  counts and equal 64-bit addresses. `orient` puts the smaller group
  index first and the mask last. `pair_bound` proves 2P ≤ g(g+1).
  If all witness sizes are distinct and none is four, `separate`
  proves that the collision charge vanishes.
  For each address and compatible pair, `thin` fixes all
  witness rows except the first row of the selected group. A match
  determines that row's block. `collisions` sums this cost before
  exchanging the public oracle entries with independent labels.
  For each byte query, `target_mem` proves that every matching tree
  has the same row count as any possible source of the frame.
  `unpack_exact` reconstructs all match bits from that class alone.
  The simulation uses false replies for incompatible trees and pads
  unused probe slots with guesses that always fail. Malformed inputs
  cannot match any tree. `compile_eq` preserves the adaptive observer's
  result with W probes per byte query. `width_le` gives W ≤ g+1.
  With pairwise distinct witness sizes excluding four, `unique_width`
  gives W ≤ 1. These bounds concern the simulator's guesses.

* `LiftMaskedLayout.lean.in` derives the layout from fixed table
  descriptors accepted by `WhirTableWire.parse` with one row per
  table. The first occurrence of a tree key determines its position
  in the multiproof list. `lookup` proves that selecting a group and
  slot returns a table with that key and slot. `cover` proves that
  every global table appears. `MaskedLayout.gold` applies the mixed
  group bound directly to the resulting layout.

  The Rust test `blinded_mixed_groups_preserve_global_rows_and_local_slots`
  interleaves nine rows from groups of sizes one, two, two and four.
  It checks the resolver's group and slot order, multiproof count,
  opened blocks, blinded offset and verification.

* `LiftMaskedRoots.lean.in` starts with a valid planned partition
  of the tables. Its initial tree identifiers distinguish the
  intended joint groups. `refresh` replaces those identifiers with
  Merkle roots computed by `AuthPath.view` from the sampled leaf
  labels. The internal node function can be arbitrary.

  `roots_exact` proves that reparsing succeeds exactly when distinct
  joint groups have distinct roots. A singleton keeps its own key
  even if its root repeats. If two joint groups merge, `duplicate`
  exhibits two tables with slot zero under the same key. On success,
  `resolved_slots` proves that every table retains its original
  multiproof position and slot.

  `MaskedRoots.gold` applies the mixed-group bound including observable
  rejection. The observer can report a Boolean function of the labels
  on rejection. The bound is unconditional over both outcomes and
  needs no estimate for root collisions. Conditioning on successful
  proofs would require a separate argument. `rejected` and `shifted`
  charge zero challenge loss on rejection and one bad value per
  accepted claim pair under an independent uniform shift.

  The Rust test `blinded_resolver_checks_repeated_roots_before_mask_sampling`
  commits the same rows twice. It verifies two singleton openings
  and checks that repeated two-row and four-row groups fail before
  mask sampling. The audit pins `resolve_lift_groups` and
  `reserve_lift_slots` for review. The Lean proof covers the parser
  model. Full equivalence to the Rust resolver remains open.
* `LiftMaskedEta.lean.in` bounds the zero batching challenge term
  for the typed classical extension transcript in the SHAKE256
  random oracle model. Fix a replayable history before sampling a
  fresh independent uniform mask claim pad. Let `Q` count distinct
  inputs with a positive-length read anywhere in that history.
  The normalized charge for a completed zero challenge is at most
  `(Q + 1) / |K|`, where `K` is the quartic Goldilocks field.
  This term concerns the batching challenge alone.

  The transcript prefix before the mask frame can depend on the
  leaf labels and public masked witness claims. For each mask claim
  the model permits a fixed choice of valid wire representatives.
  `key_inj` decodes the claim from the frame to show that distinct
  claims yield distinct stream inputs. Each previously read input
  thus costs at most one claim, even for partial reads.
  `exposure_log` relates these reads to the shared oracle log.
  If every previously read input is short enough or does not start
  with the prefix, `clean` and `mean` give a charge of `1 / |K|`.

  `finished` identifies the result of any completed native request.
  The model assigns one when no finite prefix succeeds, so `zero`
  counts only completed zero draws. This proves no termination
  guarantee and introduces no retry limit. `untouched` uses the
  canonical sampler law conditional on the history. Summing over
  claims requires no independence across candidate challenges.
  `MaskedEta.gold` combines the pointwise mixed-group bound with a
  measurable upper bound on its failure count averaged over the
  oracle continuation, leaf tables and mask data. Rejection incurs
  no zero challenge charge.

  `blinded_classical_eta_binds_raw_mask_claim` checks the prover
  and verifier against a replay using the root and four raw limbs.
  The audit pins the typed sampler and request label for review.
  Applying the result to a full session still requires connecting
  the adaptive history, other oracle queries and pad allocation to
  this model, and proving hiding for the remaining transcript.
  Concrete RNG and hash security and the underlying extraction
  guarantees remain assumptions.
* `LiftAuxPad.lean.in` handles the fact that the prover commits the
  auxiliary table before it allocates the mask claim pad. For a fixed
  successful four-word reservation in the calibrated 32,768-word
  table, `AuxPad.gold` bounds the probability that an observer can
  include the pad in a list of at most `L` guesses. The observer sees
  the Merkle view and can interleave up to 106 adaptive block reads
  with `q` public leaf hash probes. The bound is
  `L / |K| + q / |B|`, where a block `B` contains four base elements.
  Here `|B| = |K|`. The list can depend on all the replies.

  `allocated` derives the range and final cursor from the translated
  `reserve_aux` call. `reindex` splits the ideal uniform table into
  the words before the reservation, one quartic pad, the remaining
  words below the tail and 488 random tail words. This bijection
  accounts for the four draws overwritten with zeros at offset 32,264.
  `previous` preserves all earlier words and `slice` recovers the pad
  in the extension basis. The bound holds for every fixed choice of
  the other words below the tail. The simulator uses the tail to
  hide the head and pays for guesses of unopened leaf contents.

  `earlier_exact` specializes the terminal test to a previous read of
  the eta input for the pad plus a shift. The shift, request and log
  can depend on the observed view. Each distinct previously read input
  contributes at most one guess. This result covers the auxiliary
  tree in the indexed ideal leaf model. The guess bound alone does
  not prove conditional uniformity after arbitrary transcript leakage.

  `snarks/tests/aux_mask_pad.rs` reproduces the upfront commitment,
  checks the last usable reservation and verifies the shared opening
  with the resulting pad. The audit checks the auxiliary constructor,
  returned slice, prover callbacks and plain opening path for changes.
* `LiftAuxCursor.lean.in` lets the prover choose the pad position
  adaptively. A plan starts at cursor zero. It can consume consecutive
  slices, inspect their full contents, read blocks and probe leaf
  hashes in any order. It can abort or reserve the next four words
  for the pad. `consumed` and `reserved_pad` interpret successful
  calls of the translated allocator, including the returned slice
  and the updated cursor.

  `AuxCursor.gold` bounds the mean conditional probability of a
  completed zero eta by `(L + q + 1) / |K|` in this experiment.
  Each terminal history can have at most `L` distinct inputs with
  positive-length reads. The plan can make up to `q` leaf hash
  probes and 106 block reads. The average ranges over the ideal
  auxiliary table and indexed leaf oracle. At a successful stop,
  the challenge uses the SHAKE oracle law conditioned on the
  selected replayable history. An abort contributes zero. There
  is no conditioning on eventual success.

  The proof first replaces the auxiliary head with zeros in the
  commitment simulator. For fixed simulator coins, `causal` shows
  that changing the four selected words preserves the choice of
  offset, history, shift and request. Translating those four words
  is therefore a permutation of the whole head even when different
  runs stop at different positions. `exposures` transfers the
  resulting count back to the real commitment in the leaf model,
  paying for hash probes. `point` and `total` add the canonical
  sampler charge on untouched challenge inputs.

  The adaptive integration test in `snarks/tests/aux_mask_pad.rs`
  uses a synthetic policy whose slice lengths depend on the root
  and earlier masked vectors. It checks both cursors and replays
  the base-field draws. It continues the prover and verifier
  transcripts through a blinded shared opening and independently
  replays the prefix and eta with the classical byte transcript.
* `LiftAuxSession.lean.in` extends the bound to a zero eta in the
  same SHAKE world that generated the earlier transcript. For fixed
  auxiliary coins, `Linked` requires a replayable execution whose
  result and log determine the slot, request and shift, or rejection.
  The trial must refer to that execution on the current world.
  `conditional` identifies its charge with the conditional measure
  of the actual zero event. `average` sums over the countably many
  histories. The proof uses an upper bound on the event's outer
  measure, so it needs no separate measurability or termination
  assumption for the rejection sampler. `combine` integrates the
  pointwise bound across worlds and sums over the auxiliary coins.

  `Flow.take`, `Flow.read` and `Flow.probe` preserve the replay
  evidence. `Flow.finish` runs a finite prefix of a causal machine
  and allows its entire recorded history to select the request and
  additive shift. Hash calls and stream reads in the machine share
  SHAKE inputs. `finish_zero` identifies the resulting event with a
  completed typed scalar draw of zero on that same world. Each
  machine step contributes at most one previously read input, so
  a prefix of `L` steps suffices for the `L` term without a separate
  freshness assumption. This prefix bound does not cap eta retries.

  `automatic` gives the same `(L + q + 1) / |K|` bound for flows built
  this way. It averages over the indexed leaf oracle, ideal tape
  and SHAKE world. The general `gold` theorem also allows plans
  depending on the world when they supply the replay evidence.
  This result samples the indexed leaf table separately from the
  transcript oracle.
* `LiftAuxOracle.lean.in` places the auxiliary commitment and the
  transcript in one SHAKE world. For the calibrated auxiliary table
  and a fixed context digest, `AuxOracle.gold` bounds the probability
  of a completed zero eta by `(2L + q + 1) / |K|`. The theorem gives
  the equivalent inequality on unnormalized counts and measures.
  Its average ranges over the ideal private tape and a single oracle.
  A plan sees all auxiliary leaf labels and can consume consecutive
  private slices, read up to 106 blocks, make `q` explicit leaf
  probes and finish with a causal machine prefix of `L` commands.
  The prefix can select the eta request and additive shift from its
  complete history. An aborted plan contributes zero.

  The extra `L` accounts for possible overlap between the machine's
  input strings and leaf frames. `walked` reserves one probe per
  command, even for a start, a repeated input or a non-leaf read.
  `stream_eq` handles arbitrary offsets. A read crossing position
  64 gets its first bytes from the same digest as the commitment and
  the rest from the original stream. The earlier `L` term still
  covers guesses of the eventual eta input.

  `address_width` derives the index bound from the domain size.
  `distinct` uses the fixed-width `WHB1` encoding and the canonical
  four-word payload. The 120-byte leaf frame cannot be an eta
  input because the mask frame alone is longer. `resample` factors
  the finite collection of leaf bytes out of the product law and
  retains all coordinates outside it. The simulator's spare column
  uses coordinates inaccessible to shared SHAKE operations.
  Recording the leaf labels for the conditioning argument adds no
  eta exposure. This is a proof construction and requires no extra
  Rust queries.

  The adaptive Rust test uses `Shake256Hash` for both commitments.
  It reconstructs the auxiliary root and compares the first leaf,
  lanes 7 and 8 and the last leaf against scalar hashing and SHAKE
  output read in fragments. The fixed-offset test retains SHA-512.
  The source audit checks changes to the scalar and eight-lane
  SHAKE dispatch. We assume concrete hash security and that the
  seeded RNG and field sampler produce private draws computationally
  indistinguishable from the ideal tape for this session.

  The bound concerns the auxiliary pad and one batching challenge.
  A full session proof still requires mapping the Rust schedule and
  other commitments to the modeled operations and proving hiding
  for the transcript after eta.
* `LiftMaskedRounds.lean.in` covers the initial sumcheck for a fixed
  public prefix, fixed masked witness claims and fixed weights.
  `MaskedRounds.gold` proves equal counts for every test on the real
  and simulated runs restricted to nonzero eta. The test can see
  the mask claim, eta, the combined pad, all polynomial messages and
  challenges, the accumulated transcript and the final folded state.
  The challenge callback may depend on all preceding messages and
  a fixed oracle. The simulator needs a fresh masked scalar and a
  fresh table. The permutation in `MaskedBatch.rerandomize` preserves
  their joint uniform law. This statement uses independent uniform
  coins at the fixed prefix. The next result accounts for the
  earlier commitment to the auxiliary pad.

  `cancel` recovers the prover's initial target by subtracting
  `sigma_otp` from the verifier's masked target. `exact_poly`
  proves that the projective formula recovers the sum of
  `f₀ Δw + Δf w₀` over adjacent pairs. `correct` preserves the dot product through any number
  of folds for which the starting length is divisible by the
  corresponding power of two.

  The plain deferred prover normalizes newly masked cross evaluations,
  the blinded mask claim and the combined pad. The shared
  `prove_sumcheck_rounds_with_offset` loop normalizes the three
  coefficients before absorption and storage for all callers.
  `canonical` identifies each encoded limb with the canonical
  Goldilocks representative. This can change proof bytes and the
  ensuing challenge sequence when the old arithmetic left a lazy
  representative. The wire format and verifier acceptance rules
  are unchanged.

  The adaptive Rust test regenerates all four mask rows from the
  seeded streams, replays the classical transcript, computes the
  linear coefficient directly and checks every folded dot product
  with nonconstant weights. Source hashes flag changes to the
  prover and verifier for review. Connecting the callbacks to the
  full Rust execution and covering later WHIR rounds remain open.
* `LiftAuxRounds.lean.in` connects the adaptive auxiliary allocator
  to the initial sumcheck. For the calibrated 32,768-word table,
  `AuxRounds.shared_gold` bounds the difference in the probability
  of either Boolean result by `q / |K|`. The Lean statement gives
  the two inequalities on finite counts. The extra factor of
  `|K|` on the real count accounts for the simulator's independent
  scalar. With no leaf probes the two output distributions agree.

  The real experiment commits the cleared tape with a random tail.
  The policy sees the leaf labels, may consume successive slices,
  read up to 106 blocks and make up to `q` explicit leaf probes.
  At a successful stop the prover uses the next four words for the
  mask claim pad. The slot and trial can select the masked claims,
  witness rows, weights, eta request, challenge callbacks and test.
  Aborts, unfinished eta draws and zero eta return false in both
  experiments. The bound is unconditional with these conventions.
  It does not bound the distance after conditioning on success.

  `transfer` charges the leaf simulation once. In the simulated
  experiment the auxiliary code uses a zero head and fresh tail.
  For fixed simulator coins, `rotate` and `average` translate the
  selected slot without changing the earlier allocation history.
  This replaces the next scalar with a fresh uniform one, even at
  an adaptively chosen offset. `equal` then permutes the scalar and
  the independent sumcheck mask together. The resulting simulator
  computes the combined pad, messages and folded state without
  the witness rows.

  `shared_same` lets the real eta sampler read a SHAKE world with
  the very same auxiliary leaf table installed. `replay` follows
  all reads of a completed scalar request and reconstructs its
  receipt. The 120-byte leaf inputs are disjoint from the eta input.
  No retry cap or independence of two copies of eta is needed.

  The Rust test inverts the permutation for one witness, derives the
  combined pad from the public masked claims and simulated table,
  absorbs independently computed coefficients, and compares every
  initial alpha with the verifier's challenges.

  The prefix policy supplies the separate mask root before the
  fresh table is drawn in this model. The real prover constructs
  that root from its mask. A full proof still needs to couple that
  commitment and the witness roots to the simulated transcript,
  account for any further shared oracle reads by the callbacks,
  and cover subsequent openings and rounds.
* `LiftAuxCommit.lean.in` handles one group of four padded witness
  rows and a four-row extension mask. In `AuxCommit.gold` the real
  mask table determines both the mask commitment and the masked
  claim. The policy first runs the adaptive auxiliary allocation
  experiment. At the selected slot it can choose the witness heads.
  Each witness row gets a fresh independent suffix. The two vectors
  of leaf digests can then determine the request, public masked
  claims, weights, challenge callbacks and test.

  Let `A` be the number of group leaf addresses and `B` the number of
  possible four-row payloads at one address. The bound on the
  difference in output probabilities is `q / |K| + A / B`, with
  the same abort and zero-eta convention as `AuxRounds`. No extra
  zero-eta probability is included. A claim about an execution
  that continues at zero needs a separate charge for that event.

  `hide` uses one hash table for both group trees. At each address
  with distinct payloads a permutation exchanges the two active
  entries with independent labels. A matching payload would force
  the same digest in both trees. The witness suffix law bounds
  the probability of any such match by `A / B`, even with the mask
  fixed. `coupled` now applies the sumcheck permutation with the
  labels held fixed. `independent` proves that changing the witness
  rows leaves the simulated event unchanged.

  `domains` exhibits one byte-indexed lookup for the earlier
  `WHB1` auxiliary leaves and both sets of `WHG1` leaves, including
  when the context digests differ. The count uses uniform finite
  tables. It still needs integration with all shared transcript
  reads, Merkle nodes, subsequent openings and the Rust schedule.
  It does not cover arbitrary group layouts, earlier disclosures
  of the witness tails or additional queries to the group table.

  The adaptive four-row Rust test uses independent padding in the
  second half of each row and zero weights there. It regenerates
  the grouped mask commitment, reconstructs both trees' leaf frames
  at the first and last indices and across an eight-lane boundary,
  and replays the initial sumcheck with the fourth power of eta as
  the mask coefficient.
* `LiftAuxMixed.lean.in` extends the adaptive auxiliary experiment
  to a nonempty parsed layout with arbitrary witness group sizes,
  a four-row mask and adaptive openings. `AuxMixed.gold` uses the
  resolved tree order and local slots from `MaskedLayout`. After
  computing fresh roots it checks the updated descriptors with
  `MaskedRoots.acceptedRoots`. The public masked claims, weights,
  eta prefix, sumcheck callbacks and later strategy can depend on
  the leaf labels. The witness heads are chosen at the stopping
  point of the auxiliary policy, before fresh witness suffixes.

  `sender` proves that the combined table and masked claims suffice
  to reproduce the prover's combined pad and initial sumcheck.
  `completed` passes this view to the continuation for a completed
  nonzero eta draw. Rejected roots, zero eta and unfinished draws
  give false. A nonzero internal default makes the permutation
  total on stopped paths. This convention neither resamples eta
  nor modifies the Rust protocol. As in `AuxRounds`, a statement
  about continuing at zero would need a separate zero-eta charge.

  The continuation may read up to the configured initial query
  budget of witness and mask blocks at common addresses. It may
  also make `q` adaptive byte queries to the witness and mask
  leaf oracle. The simulator uses zero witness heads, fresh
  padding and a fresh extension table. It reconstructs disclosed
  mask blocks from this table and the disclosed witness blocks.
  The probability difference for either Boolean result is at most

  ```text
  p / |K| + (W q + A P) / N
  ```

  Here `p` counts probes of the auxiliary leaf table, `g` counts
  witness trees, `A` counts block addresses and `N` is the number
  of possible single-row blocks. As in `MaskedGroups`, P counts
  equal-size tree pairs including the mask. Each byte query costs at
  most W guesses for the largest equal-size class. The last term charges
  coincident payloads at a common address. The four-row result
  above retains a tighter collision bound for its special case.

  `overlap` shows that a witness leaf can equal an auxiliary leaf
  frame only for a singleton with the same context digest and
  block width. `domains` constructs one lookup for both tables
  when those conditions cannot all hold. The count itself samples
  the auxiliary table separately. See `AuxJoint` below for the
  overlapping singleton case. The fallback for bytes outside the
  witness and mask table is fixed by the stage. Full session hiding
  still requires connecting those reads, the Merkle computations
  and all transcript callbacks to one SHAKE execution, including
  later WHIR rounds and the Rust allocation and query schedule.

  The adaptive Rust test interleaves nine global rows from trees
  of sizes 1, 2, 2 and 4. It verifies the two leaf formats in local
  order, checks one multiproof per tree in first-seen order and
  replays the sumcheck in global order. For every opened address,
  it checks all disclosed blocks against the codewords
  and reconstructs the mask using the simulated table and the
  witness blocks at that address.
* `LiftAuxWorld.lean.in` lifts this finite count to a single
  input-indexed SHAKE random oracle. `AuxWorld.gold` requires
  different context digests, different block widths, or a layout
  with no singleton witness tree. Under any of these conditions,
  `joint` resamples the two disjoint sets of leaf bytes with the
  exact product law. Each public leaf uses the first 64 bytes of
  its stream. Private simulator labels use separate coordinates
  inaccessible to public SHAKE queries.

  The strategy, witness heads and sumcheck plan may depend on
  the rest of the oracle. `outsideWorld` clears the two tables
  before supplying that view, so access to their contents goes
  through the modeled labels, probes and openings. `preserved`
  keeps every byte of streams whose input does not start with
  87 (ASCII W). In particular, `scalar` preserves the typed
  transcript sampler for any fixed suffix and tag, including
  retries. This uses the initial protocol frame of kind zero.

  For each private draw the tested event must be measurable.
  `fixed` proves this when the callbacks use only the modeled
  tables and private inputs. For adaptive outside reads,
  `replay_paths` suffices if each run giving the tested result
  can be replayed from finitely many additional coordinates
  with both tables held fixed. These coordinates can vary by
  run. There is no uniform bound on transcript retries.

  `transfer` sums its probability over ideal private draws and
  integrates the simulated counts over the remaining oracle.
  The inequality keeps the counting factors explicit. Normalizing
  gives the same error bound as `AuxMixed.gold`. The concrete RNG
  and field sampler still require the separate assumption below.
  The following results extend this proof to later auxiliary
  probes and overlapping singleton domains. Correspondence between
  the modeled callbacks and the full Rust execution, including
  Merkle hashing, draw order and later WHIR rounds, remains open.
* `LiftAuxContext.lean.in` accounts for how the two context
  digests are sampled. For two distinct fixed WHIR parameter
  encodings, `AuxContext.collision` gives the exact probability
  of equal 64-byte SHAKE digests as `256⁻⁶⁴ = 2⁻⁵¹²`.
  `localized` restricts both the real and simulated experiments
  to the same digest pair. Leaf resampling preserves that choice
  because the bincode parameter input starts with byte 29 and
  both leaf formats start with byte 87.

  `AuxContext.mixed` sums the distinct pairs using the finite
  guarantee from `AuxMixed.gold`. Layouts and callbacks can depend
  on the selected digests. After averaging over the private draws,
  the extra error is at most `2⁻⁵¹²` for this pair. The tested
  events on distinct pairs still need to be measurable. The proof
  models the Goldilocks quartic header through the one-byte variable
  count and leaves the remaining serialized schedule as an input.
  `different` separates unequal counts below 251. For equal counts,
  `schedule` reduces input equality to equality of the remaining bytes.

  `AuxContext.mixed_all` includes equal digest pairs in the simulation.
  It requires the finite guarantee and measurability on all pairs.
  On each equal pair, either the block widths must differ or the
  witness layout must have no singleton tree. Either condition keeps
  the leaf inputs disjoint. In this case the parameter encodings can
  be identical and the context step adds zero error. The leaf query,
  payload coincidence and private randomness terms still apply.

  For layouts that depend on the digests, `selected` allows a
  separate choice of which pairs to simulate. It charges the
  probability of the excluded pairs once after normalization.
  If all unequal pairs are simulated and H equal pairs are excluded,
  `excluded` evaluates this probability exactly in the shared
  random-oracle model. It is H times 2^(−1024) for distinct parameter
  inputs and H times 2^(−512) for identical inputs. Each equal pair
  has the form (h,h) for one 64-byte digest h. This calculation
  uses no independence assumption between a layout and its digests.

  For plain ZK matrix setups with at most 106 initial queries,
  `dimension` proves that padding reaches exactly 15 variables
  if and only if the logical variable count plus the lane exponent
  equals 14. The plain branch has fewer than 12 logical variables.
  Consequently `plain` proves that widths one through four always
  have a different parameter input from the 15-variable auxiliary
  tree, for every choice of schedule bytes.

  Identical parameter encodings select the same context with
  probability one. The Rust regression
  `singleton_leaf_context_depends_on_schedule_and_not_on_role`
  reproduces this with 14 logical witness variables, 15 auxiliary
  variables, blowup 4, 106 queries and no grinding. The witness
  pads to 15 variables. In this case a singleton uses the same
  WHB1 domain as the auxiliary tree, as modeled in `AuxJoint`.
  The regression checks the encoded header and context hash
  against Rust for both this case and a smaller witness. It also
  checks the plain matrix constructor at 11 logical variables and
  widths one through nine. Widths five through eight round to eight
  lanes and reproduce the same schedule at these settings.
* `LiftAuxResume.lean.in` allows auxiliary hash probes after
  the pad reservation. `opened` records the addresses disclosed
  by the allocator's policy. Translating the four reserved words
  preserves this set and the stopping point. For an opened address
  the simulator supplies its committed label when the payload
  matches and uses the ordinary table entry for other payloads.
  Unopened addresses continue to use the ordinary table.
  The continuation can adapt to every reply. All auxiliary block
  disclosures are still in the prefix, with a total budget of 106.

  `LiftAuxQuery.lean.in` routes the mixed WHIR continuation's
  queries back to this oracle. `lookup_eq` and `shared` identify
  the real answers with SHAKE digests on disjoint leaf domains.
  `gold` combines the finite simulations and `probability` lifts
  the result to the shared oracle for measurable events. With
  the notation of `AuxMixed.gold`, the resulting error bound is

  ```text
  (p + q) / |K| + (W q + A P) / N
  ```

  Each of the `q` later queries costs one auxiliary probe even
  when its answer comes from a witness or mask leaf. In the Rust
  regression, sumcheck challenges select earlier auxiliary openings
  for a second SHAKE read. The test compares the first 137 bytes
  across the switch and checks a distinct payload at the same
  address. The proof covers the 64-byte digest interface.
  The shared-oracle bound still requires disjoint domains. It
  does not cover further auxiliary block disclosures or the
  complete schedule of later WHIR rounds.
* `LiftAuxPrior.lean.in` handles the first simulation step even
  when a singleton and the auxiliary tree have identical schedules.
  `covered`, `shared` and `prefix_result` show that the mixed
  table contains every auxiliary frame, including incorrect
  guesses, and reproduces the allocator's result in the shared
  SHAKE world. `prior` records all the inputs used to commit the
  auxiliary codeword and all adaptive probes before the switch.

  For fixed auxiliary randomness and a fixed mask, `padded`
  replaces the witness and mask labels with fresh labels. The
  exchange leaves every recorded input untouched. If any new
  leaf uses an earlier input, or if two new leaves coincide, the
  exchange leaves the table unchanged and charges that case to
  the error. `involutive` proves that repeating the exchange
  restores the original table, including when the earlier
  replies determine the witness heads and reserved slot.

  With `A_aux` auxiliary leaf addresses and S singleton witness
  trees, the cost of this step is at most `((A_aux + p) S + A P) / N`.
  `base_only` proves that only singleton trees can hit an earlier
  WHB1 input. Joint groups and the quartic mask use WHG1.
  The first term accounts for hits on the prior inputs and the
  second for coincidences within the new commitments. This step
  still uses the real pad and witness blocks. The joint proof
  below then simulates those values.

  `adaptive_aux_prefix_shares_singleton_leaf_domain` exercises
  the equal-context case with a singleton and a two-row tree.
  It checks all common addresses for payload coincidences in
  the seeded run and verifies the full blinded WHIR proof.
* `LiftAuxJoint.lean.in` combines these steps when both trees
  have the same context, 15 variables, the same domain size and
  at least one singleton witness group. `exchange` swaps all
  auxiliary entries of the mixed table with an independent table.
  `twice` proves that a second exchange restores both tables.
  The auxiliary allocator and later WHIR queries use the same
  replacement entries. The independent table disappears from
  the real experiment by the counting identity `bridge`.

  `joint` combines the prior-input bound, pad simulation and
  adaptive witness and mask openings. `gold` supplies the
  uniformity proofs from the parsed layout, setup and domain
  checks. `probability` lifts the finite inequality to one
  input-indexed SHAKE world for measurable events. `fixed`
  proves measurability when callbacks only use the modeled
  tables and private inputs. `digest`
  recovers the full 64-byte query interface when the fallback
  reads from the cleared world. Here `A_aux = A`, so the
  normalized error bound is

  ```text
  (p + q) / |K| + (W q + A P + (A + p) S) / N
  ```

  This covers singleton trees with identical schedules through the
  initial sumcheck and the modeled openings when all auxiliary
  blocks are disclosed before pad reservation.

  `contextual` covers identical parameter bytes when the shared
  context is itself read from the same random oracle. The layout,
  policy, stages and rows can depend on that digest. Each layout
  must contain a singleton, and the row and auxiliary codeword
  uniformity conditions still apply. `unchanged` shows that
  resampling leaves preserves the parameter digest. `restricted`
  applies the simulation on each such event, and `weighted`
  gives its contribution with weight 2^(−512). Summing these
  contributions adds no context-collision term. This result
  uses callbacks fixed once the digest is known. The more general
  `restricted` theorem takes measurability and a finite bound
  for callbacks that also read the cleared world.

  For a fixed set of table descriptors, `gold_contextual`
  derives both uniformity conditions from the Goldilocks setup,
  root check and domain dimensions. One successful table parse
  suffices because changing the context leaves the group order
  unchanged. By `singleton_iff`, the shared-table case applies
  exactly when at least one descriptor has count one, given the
  common context, dimension and domain above. The auxiliary
  policy, witness row prefixes and opening plan may depend on the
  sampled digest. The proof uses the setup's padding bound for
  the witness and the 488 reserved coefficients for the auxiliary
  codeword, covering 106 auxiliary queries plus a fresh block.

  `gold_layouts` allows the digest to select the descriptors as
  well. Each selected table must parse, with the same number of
  rows and the same Goldilocks setup throughout. The layout can
  contain singletons for some digests and none for others.
  `same_event` proves that reordering the private coins preserves
  the observation in both simulations. This lets `either_layout`
  use the shared-table bound on singleton branches and the
  disjoint-table bound on all other branches. Each contribution
  includes its digest probability exactly once. There is no extra
  context charge or independence assumption on the descriptors.
  This covers choices determined by the parameter digest before
  leaf sampling. It does not cover descriptors chosen in response
  to the sampled leaf values.

  `gold_checked` also covers descriptor families that fail the
  parser on some or all digests. Only successful branches need a
  policy, row prefixes and an opening plan. An invalid branch
  returns a public observation determined by its digest before
  reading any leaves. `rejected_mass` counts this observation on
  both sides of the simulation. It contributes zero when the
  observer asks for the opposite outcome. After averaging over
  private coins, each matching rejected digest contributes
  2^(−512). By `rejection`, if exactly R digests fail the parse,
  the rejection probability is R times 2^(−512). These bounds are
  unconditional. They do not describe a prover that retries until
  a descriptor passes.

  `gold_pair` allows different serialized schedule tails for the
  witness and auxiliary contexts on the same 15-variable Goldilocks
  domain. Descriptors, public rejection responses and successful
  continuations may depend on both digests. For distinct parameter
  inputs, `pair_mass` gives each ordered digest pair weight 2^(−1024),
  including equal digests. For identical inputs, only equal pairs
  occur, with weight 2^(−512) each. `pair_bound` uses the shared
  table exactly when the digests match and a singleton is present.
  It uses the disjoint simulation otherwise. This eliminates the
  extra context-collision term from `AuxContext.mixed` in this case.
  The query and payload coincidence terms still apply. The two
  schedule tails are fixed inputs, and callbacks are fixed once
  the pair is known.

  `gold_schedules` lets either the auxiliary or witness schedule
  be chosen after reading the other context digest. The first
  schedule is fixed. The second is a function of that first reply.
  On each pair of replies, `sample_event` reduces the adaptive
  selection to two fixed inputs. The same hiding bound and public
  rejection accounting then apply, including deliberate input reuse.

  For example, if F of the 2^512 possible first replies select a
  fresh input, `fresh_match` gives the unconditional probability
  of a fresh input and equal digests as F times 2^(−1024).
  Each of the remaining replies selects the original input and
  contributes 2^(−512) to the probability of equal digests.
  `coincidence` sums both cases. This calculation uses a single
  random oracle throughout. It does not assume that a repeated
  input yields an independent reply.

  `gold_public` allows an earlier public SHAKE computation to
  select both schedules and the subsequent callbacks. A `Public`
  program reads individual bytes at arbitrary offsets or 64-byte
  digests. Each request may depend on earlier replies, including
  replies to repeated requests. `Readable` reserves offsets 0
  through 63 of possible witness, mask and auxiliary leaf inputs.
  `Public.read` permits offsets 64 and above on any input, even
  on the very same SHAKE stream as a leaf. `Public.hash` permits
  the full 64-byte digest of any input outside those leaf formats.
  These exclusions cover all modeled layouts and contexts, even
  when the public reads determine which layout will be selected.

  `other_header` rules out inputs without a WHB1 or WHG1 prefix.
  `other_length` rules out impossible lengths even with one of
  those prefixes. In the 15-variable setup a singleton uses 120
  bytes and a group of d ≥ 2 rows uses 84 + 32d bytes. The
  existing `Public.byte` and `Public.digest` constructors still
  accept a proof that the first byte differs from 87.
  `Public.contexts` retains the public result and both context
  digests. `Public.run_contexts` proves that the schedule choice
  and both queries use the original oracle.

  The program terminates with a result in a finite type. This
  result can determine descriptors, policies, row prefixes,
  opening plans and public rejection responses. `Public.paths`
  proves that a finite set of byte values fixes each execution,
  giving measurability. `Public.replay`, `patch_public` and
  `install_public` show why leaf resampling preserves the result
  in both simulations. Each branch uses its
  actual probability, so reading a parameter digest in the public
  prefix requires no independence assumption. The 15-variable
  setup and common domain remain fixed. The public computation
  cannot select callbacks from private leaf replies.

  `gold_reads` permits an unrestricted adaptive SHAKE computation
  before leaf sampling. `Reads.run` records the byte coordinates
  actually inspected, including all 64 bytes of each digest query.
  For each successful parse, the proof tests the recorded set
  against the witness, mask and auxiliary tables for that result's
  contexts and layout. These tables include every possible payload
  for their addresses. A query need not match the honest payload
  to count as an overlap.

  `reserved_context` proves that an overlap requires offset less
  than 64 and one of the two selected contexts in bytes 4 through
  67. A valid leaf from an unrelated context therefore costs
  nothing. On disjoint paths `Reads.replay` preserves both the
  result and the recorded set under leaf resampling. This works
  even when the path itself determines the contexts and layout.

  The bound weights each disjoint branch by its own probability.
  After averaging over private coins, the additional error is at
  most the probability of a successful parse and any overlap.
  `Reads.hit_mass` counts each such execution once regardless of
  repeated reads. A rejected parse still uses its public response.
  The overlap probability can be one, so this bound alone gives no
  hiding guarantee for computations that always read a selected
  leaf digest. The common domain and setup requirements of
  `gold_public` still apply.

  `gold_reads` sums over a finite output type. Its generalization
  `gold_on` sums over any finite set containing every possible
  output. `Reads.outputs` supplies such a set for every modeled
  query tree, including one that returns variable-length byte
  lists. `Reads.output_iff` proves that the set contains exactly
  the reachable results. The tree can make a different number of
  requests on different branches, but every tree has finite depth.
  This argument does not cover an unbounded retry loop.

  `gold_on` also permits additional public rejection checks before
  reading leaves. Each accepted result must pass the descriptor
  parser. Only accepted results require a policy, row prefixes and
  an opening plan. Rejected results retain their public response.

  `Reads.overlap_bound` gives a concrete bound for an adaptive
  prefix followed by the two parameter queries in `Reads.contexts`.
  Both schedule tails may depend on the prefix result. They must
  be selected before either of these two queries. The descriptors
  and layout can still depend on both replies. After averaging
  over private coins, the overlap term in `gold_reads` is at most

  ```text
  Pr[prefix is ineligible] + 2 Q · 2^(−512).
  ```

  A prefix is ineligible if it read any of the first 64 bytes
  of either chosen parameter stream or made more than Q distinct
  context guesses. To count guesses, consider inputs beginning
  with byte 87 that the prefix read at offsets below 64. Take the
  distinct 64-byte strings in positions 4 through 67 of these
  inputs. `Reads.guess_card` bounds this count by the number of
  distinct candidate inputs. `Reads.touch` proves that a table
  overlap requires a matching guess.

  `Reads.fresh` factors the joint probability of a prefix trace
  and an untouched digest value. `Reads.predict` then bounds a
  match against the trace's guesses by Q · 2^(−512) on eligible
  paths. The two-context bound adds the two estimates. No
  independence between the two digests is needed, so even
  identical schedules are covered. For example, if every prefix
  is eligible with Q = 2^32, the overlap term is at most 2^(−479).
  Other terms in the hiding bound still apply.

  `Reads.weighted_overlap` handles partial disclosure without a
  separate eligibility assumption. On each prefix trace let G be
  the number of distinct context guesses. Let k and l count the
  unread bytes among offsets 0 through 63 of the two chosen
  parameter streams. Repeated reads of a byte remove it only once.
  `Reads.partial_match` bounds the probability of completing one
  guess using only the bytes that remain unread. The overlap bound
  averages the following quantities over the actual trace distribution.

  | Parameter inputs | Charge per trace |
  | --- | --- |
  | Identical | min(1, G · 256^(−k)) |
  | Distinct | min(1, G · (256^(−k) + 256^(−l))) |

  `Reads.charge_le` and `Reads.uniform_overlap` also allow a
  common bound across traces. For example, with at most 2^32
  guesses and at least 48 unread bytes in each stream, the extra
  overlap error is at most 2^(−351), or 2^(−352) for identical
  inputs. A fully disclosed digest can still give a charge of one.
  Both inputs are selected from the prefix before the two final
  digest queries in `Reads.contexts`.

  `Reads.recorded_overlap` tightens this bound using the actual
  replies. `Reads.record_run` shows that recording them preserves
  the result and the set of queried coordinates. For each reachable
  log, `Reads.log_mass` gives its probability as 256^(−b), where
  b counts distinct byte coordinates across all prefix requests.

  For parameter input x, discard guesses that disagree with any
  observed digest byte. If C distinct guesses remain and k bytes
  are unread, the probability of a match given the log is
  p(x) = C · 256^(−k). For example, if one byte is unread and
  three guesses agree with the other 63 bytes, the probability
  is 3/256. With all bytes known, it is one if the digest was
  guessed and zero otherwise.

  `Reads.exact_match` multiplies the log probability by p(x) for
  identical inputs. For distinct inputs x and y, the factor is
  p(x) + (1 − p(x)) · p(y). `Reads.miss_mass` proves that a miss
  on x leaves the unread bytes of y uniform in the random oracle
  model. `Reads.match_le_charge` bounds each contribution by the
  previous charge times the log probability. Summing gives an upper
  bound on leaf overlap. Even a matching context can occur on a
  rejected parse or at an address outside the selected layout.

  `Reads.adaptive` allows either schedule to depend on the other
  digest. After the prefix, `Schedules.witnessFirst` chooses the
  auxiliary input from the witness reply. `Schedules.auxiliaryFirst`
  reverses the order. The prefix result selects the order and the
  functions that choose the inputs.

  `Reads.adaptive_overlap` gives the exact probability of overlap
  with the selected cells in the random oracle model. For each
  accepted result and reachable prefix log, apply these steps.

  1. Check that the log produced the required prefix result.
     The proposed first reply fixes the second input. Check that
     the prefix or either digest query touched a selected cell.
     If either check fails, the contribution is zero.
  2. Discard any proposed digest that conflicts with a recorded
     byte. If both inputs coincide, the two replies must agree.
  3. Multiply the log probability by 256^(−k), where k counts
     unread digest bytes across the distinct inputs. Sum the
     contributions over the logs and accepted results.

  For example, if the second query repeats the first and only
  one byte remains unread, each consistent equal pair contributes
  1/256 of the log probability when the overlap check passes.
  `Reads.adaptive_clean` uses the disjointness check instead.
  `Reads.adaptive_result` drops the cell check, giving the result
  probability used for rejection in `gold_reads`. These finite
  sums can be too large to enumerate. The earlier bounds remain
  useful when a count of guesses suffices.

  `Reads.adaptive_bytes` bounds the same overlap without summing
  over digest pairs. Choose a budget of Q distinct guesses and
  require at least k unread bytes in the first parameter stream.
  On a first miss, require at least l unread bytes in the second
  stream only if the actual reply selects a different input.
  A repeated query after a miss must miss again.

  Let δ be the probability that any applicable budget check fails.
  With a = Q · 256^(−k) and b = Q · 256^(−l), the bound is

  ```text
  Pr[accepted and overlapping] ≤ δ + (1 − b) · a + b.
  ```

  Subtraction here truncates at zero. The bound is useful when
  both a and b are small. For example, Q = 2^32, k = 48 and l = 56
  give δ + 2^(−352) + 2^(−416) − 2^(−768). The value of δ depends
  on the prefix and schedule choices.

  `Reads.adaptive_limit` also accepts bounds a and b on the match
  probabilities computed from consistent guesses. This can reduce
  δ when many guesses conflict with observed bytes. For each log,
  `Reads.second_bound` partitions first misses by the actual first
  reply. Each reply fixes the next input while leaving its unread
  bytes uniform when the inputs differ. The proof charges b only
  against the probability of a first miss.

  **Bounding disclosure from the prefix program.** For a class of
  adaptive schedules, `Reads.request_overlap` eliminates the separate
  δ term. Let R be the maximum number of prefix requests along any
  branch. `Reads.requests` counts a digest as one request and ignores
  single-byte reads at offsets 64 and above. Assume the first input
  has at least k unread bytes. Fix l ≤ 64. On each trace, consider
  the first replies that would select a different second input with
  fewer than l unread bytes. If those replies select distinct inputs,
  the bound is

  ```text
  Pr[accepted and overlapping] ≤ R · 256^(−k) + R · 256^(−l).
  ```

  Each such reply accounts for a parameter stream already touched by
  the prefix. Parameter streams begin with byte 29. Candidate leaf
  inputs begin with byte 87. `Reads.combined_count` uses this
  separation to bound the number of exceptional first replies plus
  the number of leaf guesses by the number of distinct streams read
  in the first block. `Reads.trial_bound` charges their union against
  the first digest. The second term covers a match on a different
  stream with at least l unread bytes. `Reads.pooled_overlap` also
  accepts a direct bound on the combined count when requests repeat
  or several replies select the same stream.

  `Reads.appended_overlap` instantiates the bound for either query
  order with a fixed first schedule and a second schedule formed by
  appending the first digest to a fixed tag. This choice makes the
  second input injective. `Reads.skips` checks a set of protected
  byte offsets on the first input across every branch. With 48 such
  offsets, l = 64 and at most 2^32 requests, the overlap probability
  is at most 2^(−352) + 2^(−480), even if the prefix made full digest
  queries on possible second inputs. This example describes a Lean
  schedule. Applying it to a particular prover requires checking
  its schedule encoding and prefix.

  **When several replies select the same input.** The same request
  bound holds under a weaker condition in `Reads.projected_overlap`.
  On each prefix log, at least k bytes of the first digest must
  remain unread. For each different second input with fewer than l
  unread bytes that an exceptional reply can select, knowing that
  input and the log must determine at least k unread first-digest
  bytes. The offsets can depend on the input and the log.

  `Reads.selection_bound` fixes one execution selecting each such
  input, when one exists. All executions on the same log selecting
  that input agree on the specified bytes. Their combined probability
  is at most 256^(−k) times the log probability, regardless of how
  many first replies select the input. `Reads.distinct_count` thus
  counts each second input once alongside the leaf guesses.

  For example, `Reads.sampled_overlap` allows a fixed tag followed
  by any fixed sequence of bytes from the first digest, in either
  query order. Only distinct copied offsets protected by `Reads.skips`
  count toward k. Copying 32 protected bytes gives an overlap bound
  of 2^(−224) + 2^(−480) for at most 2^32 requests and l = 64.
  Repeating those bytes does not improve the bound. This calculation
  concerns the overlap term alone. It does not justify shortening
  digests elsewhere in the protocol.

  `gold_projected` applies this overlap analysis directly to the
  Goldilocks hiding bound. It uses `Reads.outputs` for the adaptive
  program and requires continuations only for reachable successful
  parses. Both digests select the reserved tables. `Reads.sum_cost`
  separates the probability of touching those tables from the
  clean branch costs and public rejection responses. After averaging
  over private coins, the additional error across all successful
  results is at most R · (256^(−k) + 256^(−l)). The proof derives
  the selected cells from the parser and layout. The caller supplies
  the unread-byte and disclosure conditions of `Reads.projected_overlap`.
  For the schedule that copies selected digest bytes, `Reads.sampled_budget`
  proves both conditions from the protected offsets with l = 64.
* `LiftAuxRetry.lean.in` extends the Goldilocks hiding bound to a
  public prefix with no fixed retry limit. Each round runs a finite
  adaptive SHAKE computation in the same oracle world. It either
  returns a new state for another round or finishes with a result.
  The state and result types can both be infinite.

  `Retry.Process.cut` runs up to a specified number of rounds.
  `persistent` proves that once a run finishes, increasing the limit
  preserves both its result and every recorded query coordinate.
  The reachable results form a countable set. `total` proves that
  their probabilities plus the probability of never finishing sum
  to one. `cutoff` bounds the observation probability missed at a
  finite cutoff by the probability of still waiting at that cutoff.

  `Retry.Process.gold` sums the hiding costs over completed results.
  Public rejections keep their original probabilities. For each
  accepted result, the proof separates runs that read a selected
  leaf from those that stayed disjoint through every retry. The
  latter event is stable under leaf resampling. The bound uses
  unconditional probabilities and excludes nontermination from
  the observed outcomes. If a timeout itself is observable, its
  probability must also be accounted for.

  For a sampler that reads one digest at a distinct input on each
  attempt, `retry_mass` gives the exact recurrence

  ```text
  Pr[pending after i+1] = Pr[pending after i] · |bad i| · 2^(−512).
  ```

  Here `bad i` is the set of replies that trigger another attempt.
  `sampler_total` bounds the tail after i attempts by ρ^i for any
  uniform upper bound ρ < 1 on these retry fractions. `proper_total`
  proves almost-sure termination whenever each attempt has at least
  one accepting reply. That condition alone can give a very slow
  tail. `parameter_clean` rules out leaf overlap for parameter
  streams even when inputs repeat. Repeating an input can repeat
  a rejection forever, so the recurrence requires distinct inputs.

  **Adaptive retries.** `continuation_total` gives another way to
  prove almost-sure termination for any `Retry.Process`. For every
  reachable pending log, exhibit one way to finish that agrees with
  the recorded replies and reads at most k additional distinct byte
  coordinates. The same k must work for all logs. The finishing
  round can depend on the log, with no common deadline. By replay,
  fixing those new bytes forces completion. This accounts for at
  least 256^(−k) of each log's probability. `pending_limit` proves
  that the probability of still waiting converges to the probability
  of never finishing. `local_total` then forces that limit to zero.
  When the witness guarantees completion in the very next round,
  `escape_tail` also gives a tail bound of (1 − 256^(−k))^i after
  i rounds.

  `necessary` proves that almost-sure termination requires some
  finishing continuation from every reachable pending log. It
  gives no uniform byte bound. If no continuation can finish,
  `trapped` lower-bounds nontermination by 256^(−b), where b is
  the number of distinct bytes already read on that log.
  `pending_exact` sums these log probabilities at any finite cutoff
  for arbitrary adaptive byte and digest queries.

  `adaptive` lets the current state choose the next digest input and
  lets the reply select the new state or a final result. For a pending
  log, let C count the replies consistent with the log that would cause
  a retry. If k digest bytes are unread, `retry_on` proves that the
  retry probability on that log is C · 256^(−k). `adaptive_mass`
  averages over the pending logs. `adaptive_tail` uses any common
  upper bound on their retry probabilities. A repeated digest has
  k = 0 and a deterministic reply. `compatible_total` proves
  almost-sure termination if each pending log has at least one
  consistent accepting reply. `adaptive_clean` separately excludes
  leaf overlap for parameter inputs chosen from the state.
* `LiftAuxRetryContexts.lean.in` lets an unbounded public retry
  process select both WHIR context schedules when it finishes.
  `cut_contexts` shows that the two digest queries run once on
  completion, in the same SHAKE world as the prefix. The first
  reply may select the second input. Adding these queries changes
  neither the probability of still waiting at any round nor the
  set of executions that never finish.

  `work` measures the expected number of distinct streams touched
  below offset 64 by a given round, including runs still waiting.
  `work_sum` expresses this expectation as a sum over the recorded
  logs. If B bounds it at every cutoff, `gold_contexts` adds at most
  the following overlap error after averaging over private coins.

  ```text
  B · (256^(−k) + 256^(−l))
  ```

  The disclosure conditions of `Reads.projected_overlap` apply only
  to logs that have finished. `sampled_protected` proves them with
  l = 64 when each round skips k selected bytes of the fixed first
  input and the second schedule copies those bytes. Its tag may
  depend on the prefix result. The proof takes the increasing union
  of collision events over cutoffs, so an early success contributes
  once even if it appears at every later cutoff.

  `work_bound` charges a round only while the process is pending.
  With at most R counted requests per round and probability at most
  ρ^i of still waiting after i rounds, `work_geometric` gives
  B = R / (1 − ρ) for ρ < 1. For example, R = 8 and ρ = 1/2 give
  B = 16 with no limit on the total number of requests. This bound
  concerns the additional overlap error for completed observations.
  The original clean branch costs and public rejection probabilities
  remain in the hiding bound.
* `LiftAuxRetryCutoff.lean.in` gives a finite sum for each cutoff
  even when the expected work is infinite. `gold_cutoff` keeps the
  setup, domain and accepted-table checks of `Retry.Process.gold`.
  It needs no termination, freshness or disclosure hypothesis.

  At cutoff i, `outcomes` lists exactly the reachable completed
  results. `exact_mass` counts each matching log once with weight
  256^(−b) for b distinct byte coordinates. The log records the
  replies, so repeated reads cost no extra probability factor.
  For each accepted result, `capped_split` caps the clean branch's
  simulation bound at the probability of that branch and charges
  the full overlap probability once. Rejections contribute only
  when they match the observation.

  Write E(i) for this sum averaged over private coins. The theorem
  sums over coins on both sides. After normalization, the probability
  of a completed observation is at most supᵢ E(i) and, for every i,

  ```text
  E(i) + Pr[pending after i] − Pr[never finishes].
  ```

  `before_limit` proves convergence of the completed observation
  probabilities. By `late_mass` and `late_limit`, the correction
  counts only runs that finish later and tends to zero even with
  positive probability of divergence. This gives no convergence
  rate or guarantee that E(i) is small.

  To bound the correction using only finite logs, replay each
  pending log and discard histories that repeat a state. With the
  oracle fixed, the same state repeats the same steps forever.
  `late_le_unresolved` and `unresolved_le` place the remaining sum
  between the correction and the full pending probability. With N
  possible states, any run still pending after N rounds has visited
  N + 1 pending states counting the initial state. Thus `finite_cutoff`
  gives zero correction at N and `finite_divergence` gives the exact
  divergence probability as the pending log sum at N. These sums
  can be impractically large. Observable timeouts still need their
  own accounting.
* `LiftAuxLate.lean.in` lets the two stages share one auxiliary
  opening budget. For a fixed split `before + u ≤ 106`, each stage
  can select addresses adaptively. The second stage can use the
  reserved pad and earlier replies. `transfer` replaces the auxiliary
  codeword throughout both stages before applying the independent
  pad argument. The two directions of the replacement bound cost
  two auxiliary guessing terms.

  `LiftLateWire.lean.in` allows auxiliary reads, joint witness and
  mask reads, and hash probes to interleave after the initial
  sumcheck. `agree` proves that resolving the auxiliary reads first
  or resolving the witness and mask reads first gives the same
  output. `LateWire.gold` handles the identical schedules with a
  singleton above. `LiftLateSeparate.lean.in` gives the corresponding
  `LateSeparate.gold` for disjoint leaf domains. Both derive the
  block uniformity laws from the checked setup and layout. Their
  `probability` theorems use one input-indexed SHAKE world for
  measurable events. In both layouts, `measurable_fixed` proves
  measurability when the policy, stage and rows are fixed functions
  of the modeled inputs. In the disjoint case, `LateSeparate.paths`
  records at most 64 extra SHAKE coordinates per probe along the
  actual path. The normalized error for disjoint domains is

  ```text
  2 (p + q) / |K| + (W q + A P) / N
  ```

  Identical schedules add `(A + p) S / N`. When there are no
  late reads, the earlier theorems give a tighter bound.

  All four adaptive regressions finish and verify
  a four-root auxiliary proof using a test transcript seeded with
  the earlier root, eta and sigma. They reconstruct all four
  trees from the auxiliary tape and replayed randomness, including
  the two masked multiplicities and the four dummy gates. They
  check the ordered blocks and Merkle multiproofs at common
  addresses. A second verifier repeats the same allocations and
  rejects a change to the first opened field element. Early reads
  in these tests are diagnostic. The tests do not enforce the
  combined budget on a production transcript.
* `LiftRanked.lean.in` connects sampled coset positions to the
  opening game. `direct_eq` handles the current transcript with
  zero grinding. `after_nonce` and `transcript` handle the state
  after a nonce. These deterministic identities need no
  distribution assumption on the challenge bytes.

  `native` proves that the 32-bit fast path decodes the original
  24-bit block and 8-bit draw index. `correct` covers both packed
  keys and the fallback pairs for any sorted permutation. It
  proves that the record loop produces the same ascending list
  as sorting and deduplicating the raw positions and that every
  draw has the correct rank. `lanes` recovers each element of the
  corresponding contiguous block. `shift_eq` replays the shift
  accumulator in draw order, preserving separate gamma powers
  for repeated positions.

  `schedule_eq` realizes the common witness and mask openings
  followed by auxiliary reads in `LateWire.Game`. The auxiliary
  draws may depend on the earlier replies. Each phase uses at
  most one read per raw draw, including in the single-round
  case where Rust sorts and deduplicates directly. The Rust
  functions are guarded by source checks. The sort contract
  and the correspondence of the Rust callers to the model
  remain outside the Lean proof.

  Run `cargo test --locked -p snarks --test aux_mask_pad --features transcript-audit`
  to replay the SHAKE queries and compare the prover and verifier
  draws for every auxiliary round. The test checks later opening
  counts and block lengths.
* `LiftAuxFour.lean.in` treats the four separate auxiliary rows
  together at the field level. In order, these are the auxiliary
  mask, masked BR multiplicities, masked KS multiplicities and
  masked gate outputs. Fix their first 32,264 values arbitrarily,
  including any correlations between rows. Each row then has
  four quartic slots and a fresh 488-word tail.

  `AuxFour.rust` checks the extracted slot offset for **each**
  stage against `WhirStageWeights.blind`. `stored` accounts for
  clearing the diagonal slot. The stage weights consist of a
  fixed active prefix, the four basis elements in that stage's
  slot and zeros everywhere else. `extract` proves that the dot
  product on that slot reads precisely one extension element.
  `packet` and `wire` show that the twelve transmitted values
  translate twelve distinct pads, in row order skipping the
  diagonal. This derives the unit coefficients in the earlier
  abstract cross-evaluation bijection. `fold_eq` proves the
  four combined claims for any beta and `support` shows that the
  combined weights vanish on every tail.

  On the nonzero-eta branch, `AuxFour.gold` proves exact equality
  of event counts for the field transcript with up to 106 adaptive
  common openings. The simulator uses the four diagonal claims
  and public weights, samples the twelve cross-evaluations and
  replaces the private row prefixes by zeros for block reads.
  The factor `|K|^4` counts the four erased slots in the original
  sampling space. Beta may depend on the cross-evaluations and
  eta may also depend on the mask claim. The observer receives
  the combined table and joint row and mask openings.
  `exceptional` counts exactly one zero-eta shift per mask under
  an independent uniform shift. Applying that rate to SHAKE
  requires transcript freshness.

  The Rust regression replays the classical child through the
  gate challenges, computes all twelve cross-evaluations from the
  four reconstructed tables, and checks the beta and eta folds
  against the first WHIR sumcheck polynomial. Three fixtures use
  only the four dummy gates. The shared-context fixture adds a
  nonzero product and a linear equation checking that its unmasked
  output equals twice the first auxiliary extension word plus two.
  Five gates occupy eight rows after zero padding. In each fixture
  the test sums over the remaining Boolean variables at four
  distinct points per round to check every cubic. It also checks
  the terminal evaluations and recovers all four diagonal claims
  from the public messages and challenges.

  With `transcript-audit`, the same test compares the complete
  prover and verifier SHAKE inputs and consumed bytes for the
  linear challenge, each gate challenge, both folds and eta.
  It recomputes each stream from its input, checks contiguous
  eight-byte reads and decodes four canonical Goldilocks words
  per challenge for comparison with the replay. A separate test
  feeds the decoder candidates at and above the modulus because
  the fixed transcripts need not exercise rejection.

  Starting with the SHAKE input for gamma_lin, `check_gate_chain`
  reconstructs every subsequent request through eta without
  calling the transcript API. It checks the consumed-byte receipt,
  typed scalar request, extension basis for X⁴ − 7, raw field
  words, polynomial order, terminal values and cross-evaluations.
  For eta it reconstructs the WHIR instance from the four
  commitments, group metadata and folded claims, then appends
  the mask tree root and claim.

* `LiftUnblinded.lean.in` adds a shared finite leaf table for
  four singleton commitments and their joint extension mask.
  The auxiliary batch sends the mask claim without an extra
  one-time pad. `point` translates the mask while preserving
  that claim. This lets the challenge depend on the claim.
  The proof charges the zero-eta event explicitly.

  The weights in `Unblinded.gold` can depend on all leaf labels.
  Beta can then depend on the twelve cross-evaluations. The
  controls in `Session` allow an observer to select 106 common
  openings and make up to `q` adaptive byte-string hash probes.
  `consistent` derives the folded claims for every choice of
  labels. `localize` and `average` reindex the pads separately
  at each fixed table. The simulator only needs the function
  giving the four diagonal claims for those labels, together
  with the public session and an independent wire vector.

  Dividing the finite count inequality by the sampling space
  gives the following additive error for either Boolean outcome.
  Here `A` is the number of coset addresses, `N` is the number of
  possible four-word blocks and the eta probability is taken
  in the simulator with independent leaf labels.

  ```text
  (4 q + 6 A) / N + Pr[eta = 0]
  ```

  The four singleton trees give W = 4 and contribute six pairs. Their frames
  cannot match the four-row mask. This is a standalone experiment.
  It fixes the four active
  prefixes before sampling the slots, tails, mask and leaf table.
  A preceding proof may already have used the same auxiliary
  commitment or queried that table.

* `LiftDiagonal.lean.in` derives the four diagonal claims from a
  public gate round and two masked multiplicity claims. For each
  choice of leaf labels that reaches the gate sumcheck, the
  linear equations must hold, the last dummy gate must have zero
  left input, and the gate row must store the masked products
  followed by zero padding.

  `computed` and `zero_gap` prove the product identity across the
  padded Boolean cube. Only the mask contributes to the initial
  sum. `trace` proves that cubic messages satisfying the sumcheck
  recurrence exist for any challenge sequence. `columns` relates
  the terminal and linear claims to the auxiliary and gate rows.
  `mult` accounts for the active multiplicity entries and the
  extra four-word extension slot. `public_diag` and `Diagonal.gold`
  use these identities in the standalone experiment above with
  the same error bound.

  Both Rust paths reject a zero gate challenge rho before the
  first cubic. `checked_gold` includes those runs in the count.
  The observer can recognize an abort and use the existing leaf
  labels. `actual_abort` and `ideal_abort` show that the two
  branches stop before any further openings or probes. The
  simulator incurs no zero-eta charge on that branch. This
  requires no distributional assumption on rho.

  On success, `replay_diagonal` obtains nonzero rho from
  `WhirForkExecution.gate_ok`. It takes the linear and terminal
  values and the four evaluations at 0, 1, 2 and 3 per round
  as inputs to check against the honest table. `interpolate`
  extends these equalities to every field point. `replay_round`
  then recovers the initial and final claims from the decoded
  cubic messages. The Rust tests check these inputs on the
  fixtures above.

* `LiftGateFold.lean.in` discharges the linear, terminal and
  four-sample hypotheses for a field model of the prover.
  `linear_dot` evaluates the dense gate weights, including the
  anchor. `built` identifies the recursive even and odd
  weights with the Boolean equality polynomial. `folded` shows that adjacent pairs fix successive
  low bits. `compressed` accounts for the repeated prefixes in
  the Boolean sum, leaving one entry per remaining suffix.

  `mask_line` derives the mask coefficients from the prefix and
  suffix sums, including the empty suffix in the last round.
  `forward` verifies Newton interpolation at the four samples.
  `evaluation` then proves the emitted masked cubic agrees with
  the line sum at those points. `replay` recovers the public
  round for either permitted raw representation of each word.

* `LiftGateEquality.lean.in` verifies the extracted Rust
  `build_eq_table`. The table starts with a single one. Step
  `j` reads each old entry `v` once, appends `v * p[j]` and
  replaces the old entry by `v - v * p[j]`. The new bit has
  weight `2^j`. A table of `N` entries needs `N - 1` field
  multiplications, down from `2 * (N - 1)`.

  `inner` tracks the untouched entries between the updated
  prefix and the appended weights. `exact_table` proves the
  resulting vector equals the recursive specification for
  every input point whose table fits in a machine word.
  `GateEquality.online` identifies the initial equality row
  of the gate fold history and the weights at the final
  challenge point. These are equalities in the quartic field.
  They allow different raw representatives of a field element.

* `LiftGateColumns.lean.in` verifies the extracted sparse operand
  evaluator and the loop that fills the four gate columns. For a
  recorded circuit whose inputs use only auxiliary terms, each
  index contributes once per occurrence, even when indices repeat.
  The prover reserves a pad at registration and decodes it when
  evaluating the gate. The columns contain the left and right
  operands, their product plus the pad, and the pad itself.
  All four columns are zero beyond the last gate up to the
  padded width.

* `LiftGateWords.lean.in` verifies serialization of the masked
  product column. `padded` checks that the prover canonicalizes
  only the live rows and fills the remaining coordinates with
  zeros in bulk. `serialize` proves that the first `4 * 2^k`
  words are canonical and decode to `Diagonal.gateRow` for any
  remaining suffix. `GateWords.online` installs that row at
  stage three without changing the auxiliary memory at stage
  zero. For a successful execution it identifies the four
  columns and the equality weights with the five initial fold
  buffers in the same transcript. This discharges the gate row
  condition in `Diagonal.Honesty` for the constructed front.
  The linear equations and last dummy operand still need to
  satisfy their witness conditions. These deterministic steps
  hold for every represented auxiliary table, independently of
  how its words were sampled.

* `LiftAuxComplete.lean.in` verifies the extracted
  `complete_aux_table` used for the auxiliary, BR, KS and gate
  commitments. For a prefix of length `L ≤ 32264` and a
  successful draw sequence, the helper consumes exactly
  `32768 - L` field draws. It overwrites its own four-word slot
  after drawing those words. The other three slots and all 488
  Shamir tail words retain their original positions in the stream.

  `AuxComplete.table` identifies the full vector with the row
  used by the hiding proof. `AuxComplete.gate` starts with the
  stage-zero draws, reads the recorded gates and their pads from
  the resulting table, and derives the entire stage-three vector.
  `AuxComplete.packet` recovers the four diagonal claims and
  twelve masked cross-evaluations from the completed rows for
  arbitrary weights. These identities hold for fixed draws.
  They supply no independence or uniformity guarantee.

* `LiftMultWords.lean.in` verifies the extracted
  `masked_mult_words` loop for BR and KS. Given an auxiliary
  table representing the mask memory and room for `n + 4`
  words at the current cursor, `MultWords.build` derives the
  same reservation on both sides. The first `n` words are the
  canonical sums of the multiplicities and their masks. The
  next four words encode the pad beginning at `cursor + n`.
  The proof uses the extracted Goldilocks addition reducer and
  canonicalization and then applies `AuxComplete.table`.

  For arbitrary weights, `MultWords.claim` proves that the
  inner product with the four appended basis elements equals
  the weighted multiplicities plus the weighted masks plus the
  quartic pad.

* `LiftDot160.lean.in` verifies the extracted Goldilocks dot
  product loops for any lane count and a common input prefix of
  length `n < 2^30`. Each group of four splits products between
  two carry chains. Remaining products enter the first chain.
  The proof tracks the exact integer sum in each lane and bounds
  the combined high words by the number of products consumed.
  The final carry leaves the high word below `2^32`, as required
  by the verified `reduce160` routine.

  `Dot160.quartic` identifies the four reduced coordinates with
  the quartic inner product. `Dot160.multiplicity` applies this
  to the completed BR or KS row from `MultWords.build`, given
  the four-lane representation of the extended weights.
  The source checks pin the dispatch,
  length guard, constructor and assembly of the final lanes.
  The separately tiled multi-vector kernel is outside this proof.

* `LiftMultWeights.lean.in` verifies the extracted
  `extend_mult_weights` loop shared by the prover and verifier.
  It preserves the supplied weights and appends the four basis
  elements in coordinate order. Each element is constructed by
  setting one coordinate of a zero row to one. The binomial
  implementation writes directly into its fixed-size array.
  `MultWeights.multiplicity` derives the expected length, the
  usable-limit check and the reduced BR or KS claim from the
  original weights and the auxiliary table.

  The Rust dot products and row combiner use bytemuck's derived
  `TransparentWrapper` slice views. Lean models peeling a slice
  by projecting each row's coefficient array in order. It proves
  this projection gives the layout required by `Dot160`.
  The correspondence relies on bytemuck's slice contract and
  Rust's transparent representation. The audit pins the wrapper
  declaration and single-vector dispatch for review.

* `LiftGateOnline.lean.in` starts immediately after gamma_lin.
  `GateFold.causal` proves that later challenges cannot change
  the current polynomial. The prover appends each polynomial
  before requesting its challenge from the shared transcript.
  `receipt` derives the ordered draw record and all gate
  recurrence checks from a successful execution. `online` uses
  the generated public round in the standalone bound. It maps
  exhausted scalar sampling fuel and zero rho to the same abort
  observation. It makes no claim about the probability of
  exhausting fuel.

* `LiftGateUpdate.lean.in` uses the Aeneas translation of
  `fold_gate_pair` and `fold_gate_tables` in `snarks/src/zk_aux.rs`.
  With the arithmetic operations interpreted in the quartic
  field, `step` proves both indices are in bounds, the update
  writes the correct field element, and the remaining entries
  are unchanged. `loop_run` carries this invariant across the
  equality, left, right, masked output and pad tables. In
  particular the even and odd entries needed at the next cursor
  still have their original values.

  The prover keeps the backing vectors and passes mutable
  slices to each round. `live_half` proves that the extracted
  `gate_prefix` returns the first half of a slice and specifies
  how subsequent writes affect the backing table. `advance_ok`
  verifies the extracted `gate_step` combining the fold and all
  five slice operations. `prefix_ok` iterates that step.
  `evals_eq` checks the four samples obtained by successive
  additions, including subtraction of the output pad before
  interpolation. `GateUpdate.online` connects these messages and
  the final four entries to the ordered transcript receipts.

* `LiftGateSamples.lean.in` checks the Aeneas translations of
  `gate_samples` and `gate_cubic`. For each adjacent pair,
  `inner` proves that the four accumulator entries receive
  the contributions at 0, 1, 2 and 3. `outer` and `exact_sum`
  prove that the loop includes every pair exactly once.
  `live` derives the table lengths from the fold history.

  The prover inverts six once per gate sumcheck. Each round
  derives one third and one half by addition. `cubic` proves
  that, given the inverse of six and the round mask, the Rust
  helper returns all four masked Newton coefficients.
  `GateSamples.online` connects the extracted loops and
  coefficients to the messages in a successful transcript run.
  These arithmetic identities hold for fixed field inputs and
  require no randomness assumption.

  The Rust test
  `gate_samples_and_folds_match_out_of_place_evaluation`
  checks the samples, masked cubic and table updates in all
  twelve rounds starting at 4096 rows, including challenges
  zero and one.

* `LiftGateMaskRun.lean.in` starts from the constant and triples
  decoded at the gate mask offset. `start` proves the extracted
  `gate_suffix` loop sums all triples. At each round, `remove`
  subtracts the current triple before the message and `advance`
  evaluates it at the new challenge after the message.

  `powers` checks the doubling loop in the shared GKR helper
  `mask_round`. With `r` variables left, it computes both weights
  in `r` doublings, saving `max(r - 1, 0)` doublings. When `r = 0`
  the weights are one and zero. `round` checks all four resulting
  mask coefficients. `message` verifies term indexing and the
  two subtractions that compute `r`, then composes the extracted
  mask and interpolation helpers. `GateMaskRun.online` proves
  these coefficients agree with every gate message in a
  successful transcript run.

* `LiftMaskRead.lean.in` starts with a raw Goldilocks table
  whose usable prefix represents the auxiliary memory. The
  table may contain lazy representatives. `copy` checks that
  binomial extension decoding retains the four raw words in
  order. `wrong_width` proves that any other length takes
  the panic branch. Rust copies directly into a fixed array
  without allocating a temporary vector per word.

  `exact_decode` checks the extracted `decode_mask` loop at any
  valid starting offset, including a mask with zero triples.
  Gate and GKR masks use the same decoder. `window` uses the
  gate allocation bound to prove that `reserve_aux` succeeds
  at the circuit offset. The decoder reads the constant and
  every triple from the selected slice and consumes exactly
  `4 * (1 + 3 * k)` base words. `MaskRead.online` identifies
  those outputs with the inputs of `GateMaskRun.trace` in a
  successful gate transcript.

  `MaskRead.borrow` verifies the extracted `borrow_aux` function.
  Its slice starts at the old cursor and ends at the new one.
  Internal mask consumers borrow this slice from the committed
  table. The public `alloc_base` wrapper still returns an owned
  vector for callers that retain it.

* `LiftBorrowMask.lean.in` checks GKR layer allocation. Prover
  and verifier call the same checked length function. At degree
  four, `n` layers consume `2 * n * (3 * n + 5)` base words.
  `length` proves the result for every machine-sized count,
  including zero and counts where the arithmetic overflows.
  `allocated` proves both cursors end at the same position.
  The extracted loop decodes layer `j + 1` starting immediately
  after the first `j` layers, preserving the constant and each
  triple in order. `too_large` covers both arithmetic failure
  before reservation and rejection with an unchanged cursor.

* `LiftOwnedAux.lean.in` checks the extracted `own_aux` used
  by the public allocation callback. `copied` uses the generated
  Goldilocks clone operation to prove equality of all stored
  words with the borrowed slice. `failure` proves that an
  oversized request returns the same cursor and allocation error
  as the verifier. For a successful reservation trace and a table
  representing the auxiliary memory, `schedule` identifies the
  returned words at every row, cross-evaluation and mask offset.

  The model takes the circuit, earlier transcript, linear
  challenge, multiplicity data, representation choices and
  oracle world as inputs. The composition of the helpers is
  written in Lean. The Rust caller still has to establish the
  cursor position and request trace, connect the registered
  gates to the circuit, and supply the BR and KS multiplicities
  and weights used by the protocol.
  Linking the callback states across stages and proving that
  WHIR commits to the exact completed vectors remain caller
  obligations. The source checks pin gate registration and
  the commitment callers for review.
  Native arithmetic dispatch (including inversion) still needs
  a full correspondence proof.
  The proof also needs to compose earlier
  commitment observations in one SHAKE world and cover the
  later WHIR rounds. The finite counts use ideal draws.
  Applying them to the concrete RNG requires the separate
  indistinguishability assumption below. Concrete hash security
  and extraction also remain assumptions.
* Both `scripts/check-hasteboots-lift-budget` and
  `scripts/check-hasteboots-whir-check` in FormalProof4FHE use
  `GoldQuarticProof.lean.in`. They extract the same four wide
  accumulation sequences from
  `goldilocks_ext4_mul` and check their input and output order.
  `ext4_mul_exact` proves that evaluating the four reduced
  coefficients at a root of `X^4 - 7` gives the product of the two
  input evaluations. The proof uses the extracted `add160` and
  `mul7_160` helpers, including the conversion of the carry bit
  and the bitwise OR of the two disjoint limbs. The binding of
  modular subtraction and dispatch to the specialized kernel
  remain source checks.

Run `cargo test --locked -p pcs --lib whir::tests` in HasteBoots to
compare the Rust paths on all four coordinates and check the adjoint
identity per block. The cases cross both the recursion cutoff and
the 4096-element parallel dispatch threshold. They also check that
invalid sizes and incomplete chunks leave both inputs untouched.
The extension-row regression compares scalar, dense, mixed and
all-zero pairs against direct multiplication on both sides of the
1024- and 2048-cell cutoffs, including odd counts immediately above
each cutoff. It also covers empty buffers.
The batched regression checks every shared length for six matrices,
including a final query that shortens the prefix and encodes the
shared entries with lazy Goldilocks representatives. It compares the
weights and claim with independent dense expansions using a single
sequence of gamma powers across queries. It tests zero, one and a
non-base challenge and computes reference claim terms by embedding
the value before multiplying in the extension.
The weight layout regression compares widths three and four with
dense expansion at 2048, 4096 and 8192 cells. Each case runs with
and without an extra variable and checks the unused lanes and tail.
The scratch regression checks the degree-three and degree-four
extensions with lazy words and a distinct rotation per coordinate.
Run `cargo test --locked -p algebra --lib goldilocks_ntt` to check
raw forward and inverse outputs on lazy inputs, allocation reuse and
the three monomial operations against full transforms.

### Final weights on the remaining Boolean cube

`Instance.combined_cube` proves that combining the clipped stage
outputs with successive powers of beta gives exactly the first
`2^m` entries of the folded, compressed weights of the registered
packet. It works for arbitrary challenges and decoded row and cross
payloads. The proof uses no random-oracle assumption.

* `WhirFinalCube.compressed` identifies the expanded rows with the
  registered query weights at every flat address. The exponent for
  lane j of query a is `a * width + j`. Rows outside the logical
  table are zero.
* For a virtual stage with enough challenges, `adjoint_fold`
  exchanges the transpose on the weights for a single forward NTT
  on the equality vector. `forward_eq` proves this forward pass
  using four scalar transforms. `contract` folds adjacent cells
  through the low matrix pairs. `finish_eq` handles the rest of the
  challenge prefix and expansion over the remaining Boolean suffix.
  Direct stages start from the lane equality vector. `scale_eq`
  derives the blinding factor for challenges beyond the logical row.
* For shorter challenge lists, `shared_eq` derives a common prefix
  from the minimum pairwise match length against the first query.
  `flat_eq` proves that expanding this prefix once after summing the
  suffixes preserves the weights. `fallback` proves the repeated
  adjacent-pair folds and buffer truncation.

The theorem requires the power-of-two width, matching stage tags,
successful table construction for virtual stages and a block size
between the width and the logical row length. Without blinding the
challenge count must fit the active row. The functional model packs
the fallback input at size `2^(m + alphas.length)`. The main verifier
proof fixes this exponent at 18. Matching the Rust caller's total
variable count to this profile remains open.

Run `cargo test --locked -p pcs --lib matrix_weighted::whir::tests`.
The final-cube test compares every fold depth with a fully materialized
weight vector at widths 4 and 8, with and without blinding, for
direct stages and three virtual block sizes.

The proof script checks the locked `concrete-ntt` revision and
SHA-256 digests of the u64 inverse wrapper, virtual transpose paths,
final-cube evaluator and its arithmetic helpers. These checks detect
source changes, including formatting changes. Review changed bodies
against the Lean models before updating `check_inverse_sources`.
These functions are modeled by hand.

### Byte readers for the blinded stage frames

`WhirStageWire.read_concat` computes a child's byte offset by summing
the encoded widths of the preceding children. The public shape
determines these widths, including the length headers. Base values
use eight little-endian bytes. Quartic values use a sequence of four
base values. The veil reader splits a pair at its first child's width.

`parsePayload_iff` and `parseFrame_iff` characterize successful reads
by exact equality with the canonical encoding. This includes every
nested length, the frame kind, label, both outer lengths and the lack
of trailing data. Canonical encoding here concerns bytes. A raw field
word can still exceed the Goldilocks modulus. The internal replay
function `decode` reads a payload suffix and returns the codec's zero
value on malformed payloads. Use `parseFrame` to validate a whole frame.

`WhirStageReader.parseStages_sampled` recovers both complete frames
from a sampled transcript. `checkedPacket` proves that successful
frame reads determine the packet even without sampling hypotheses.
Only the two slices are checked. This operation does not validate the
surrounding transcript or the random challenges.

`LayoutCheck.exact_check` characterizes success of the extracted
`check_lift_layouts` on canonical stages. Both dimensions must be
positive. Custom tables must match the declared count and every
logical row count. The physical total must fit in a machine word and
every stage must pass the budget check. The equivalence covers dense
and custom inputs, including overflow. `LiftCall.ready` and
`LiftCall.count` recover the budget and table count from that return.

After the budget check Rust validates each custom map and borrows the
same slice. This avoids cloning row maps. The extracted bitmap loop
maintains a bit for each physical index used in the logical prefix.
`RowMap.mark` proves the exact bitmap contents or an out-of-range
index. `RowMap.exact_check` characterizes success on the whole slice.
Physical counts must be positive and fit the logical length, every
index must be in range and every stored row must occur. Repeated
indices and zero rows are allowed.

`LayoutCheck.admission` combines both checks in the extracted
`admit_lift_layouts`. `LiftCall.maps` gives validity and the logical
length of every table, including the modeled dense case.
`LiftCall.expanded` proves that two tables expand to the same logical
rows exactly when they agree at all stored indices.

`LiftCopyProof.lean.in` verifies the extracted `lift_read`, `lift_write`,
`lift_extract` and `lift_expand` functions on flat slices. A write
replaces one whole block and preserves every other block. The write
bitmap prevents overwriting earlier rows during extraction.
`RowCopy.extract_iff` characterizes successful extraction of a specified
physical table by its length and agreement with every logical block.
`LiftCall.unpack` proves that expanding a successful extraction gives
back the input. `LiftCall.pack` proves that expanding and then extracting
returns the physical table when its length is correct and the logical
length times the width fits in a machine word. Both include width zero.

`LiftGoldRows.lean.in` connects the generic proof to raw Goldilocks
words. The extraction includes the Rust canonical representative,
equality, zero and zero-test methods and both row comparison loops.
The script exposes the two methods from `Zero` on the reduced `Field`
interface and checks the wrapper arguments and modulus alias.
`GoldRows.extraction` proves that interpreting the raw result in the
field gives exactly the generic result, including the error variant.
It covers every u64 input, including noncanonical representatives.

The direction of the round trip matters. `LiftCall.gold_unpack`
recovers the logical table as field values. For example, a row omitted
as zero may contain the modulus, and expansion writes zero. Repeated
rows may also use different words for the same values.
`LiftCall.gold_pack` recovers every original physical word exactly
after expansion and extraction, under the same size bounds as
`LiftCall.pack`. The Rust regression checks that the first occurrence
survives even when a later row uses different representatives. These
proofs concern the translated operations. Compiler trait resolution,
allocation and serialization remain outside this extraction.

`LiftRepresentatives.lean.in` verifies the lookup shared by blinded
and ordinary deferred provers. For an admitted layout,
`Representatives.build` returns one index per physical row. Each
index is the earliest logical occurrence and cannot be the unset
sentinel. `Representatives.copied` proves that successful extraction
copies that occurrence exactly, even when later duplicates compare
equal with different raw words. `LiftCall.representative` verifies
the source slice and its bounds. For a successful direct packing
of the same table, `LiftCall.gold_source` identifies the slice with
the raw stored block.

For padded widths, `LiftPadding.lean.in` verifies the per-cell copy
in `lift_pad_cells`. `LiftCall.gold_padded_source` links the logical
slice to the stored block when the input cell count is the number
of logical rows times the cells per row. Given successful padding
and extraction, each active lane contains its source word and every
additional lane is zero. The proof derives the padded row width
from the returned lengths.

Owned layout commitments use the extracted `canonicalize_chunk` for
both serial and parallel normalization. `LiftCanonicalChunk.lean.in`
proves that running this loop on any slice succeeds and gives the
wordwise Goldilocks normalization. `chunks_exact` composes the result
for any ordered partition. `owned_borrowed` proves equality of the
resulting raw word vector with the borrowed `canonical_entries`
output, assuming the chunks cover the original slice in order and
their results occupy the corresponding locations. The checker guards
the dispatch to the loop. Rayon partitioning and writeback remain
outside the extraction. The algebra regression exercises lazy words
around the 4096-word chunk size and 16384-word parallel threshold,
including partial final chunks and allocation reuse.

Both borrowed and owned layout commitments pass a canonical table
by value to `prepare_lift_input`. The extracted function returns
the table together with its physical evaluation buffer. In
`LiftRetained.lean.in`, `Retained.prepared` characterizes successful
direct and padded preparation and `Retained.lengths` proves table
identity and buffer dimensions. For an admitted layout, given the
accepted table width and power-of-two cell and row counts,
`LiftCall.retained_count` and `LiftCall.retained_source` connect
successful preparation to the reader. Each physical row contains
the active words of the earliest corresponding logical row of the
returned table, with zeroes in any extra lanes.

After preparation, `lift_commit_group_retaining` keeps each owner
paired with its buffer through group encoding. `commit_lift_inputs`
consumes the resulting pairs directly. Both single and grouped
commitments use `finish_lift_slot` and the matrix layer uses
`wrap_lift_slot`. The checker extracts both constructors.

`LiftSlotState.lean.in` proves the exact acceptance condition for
each slot given a total root callback. The index must be below the
group size, the group size must fit u32, both dimensions must be
positive and their product must equal the buffer length without
overflow. `SlotState.handoff` shows that successful preparation
and construction with the same row width preserve the table, raw
evaluations, physical row count, tree handle, supplied tails and
both contexts. The commitment and state contain the same callback
result with the exact group index and size. `SlotState.opening_source`
relates the wrapped table to the retained physical block, including
padding and the earliest logical occurrence.

For grouped commitments, `plan_lift_group` traverses the input buffers
in order. `GroupPlan.plan_exact` in `LiftGroupPlan.lean.in` proves
the result of this extracted Rust loop. The width must be nonzero,
each buffer length must be positive and divisible by that width,
each height must fit the configured row limit and their sum must
fit in a machine word. On success, the ranges start at successive
prefix sums of the heights. The flattened map lists each group
index with its physical rows in order. The caller handles the empty
and singleton cases before invoking this planner.

`GroupPlan.table_masks` uses a successful plan for an arbitrary
table, including when the preceding tables have different heights.
It connects the actual range entry and corresponding row map slice
to the mask move, given a flat buffer containing correctly sized
masks at the expected position. The Rust regression uses heights
3, 1 and 2, plus malformed second tables. A seeded commitment
regression covers heights (3), (3, 1, 2), (3, 13), (1, 16) and
(3, 16, 2). It reconstructs all 128 mask words for each global row
in masked mode and checks for empty tails in unmasked mode. Both
modes check the next RNG word and compare every commitment root
from the SHAKE backend against a scalar SHAKE wrapper that always
uses the fallback. These groups straddle the 16-row batch threshold.
Use of the streaming path also depends on backend support.

Within the planner, `append_lift_rows` records the current row
map length before appending the physical rows of one table. After
encoding, `take_lift_tails` uses that offset and row count to move
the corresponding masks into the state. It checks the range before
moving any masks and checks each width as it moves. A width error
aborts the commitment and discards the partially consumed buffer.

`LiftTailPartition.lean.in` proves that the extracted row builder
preserves the prior entries and appends exactly the pairs
`(group, 0)` through `(group, rows - 1)` in order for a nonempty
table with room in the map. `TailPartition.aligned` relates the
returned range to the mask move. Given an encoded buffer with a
prefix as long as the prior map, one correctly sized mask per new
row and any suffix, the result contains those masks in order.
The prefix and suffix are unchanged and the moved slots are empty.
`TailPartition.partition` also covers malformed widths within an
in-bounds range. `TailPartition.disabled` proves that zero masking
width accepts exactly an empty flat buffer. The regression uses
unequal group members and consumes the second range first.

`Assembly.group` in `LiftAssembly.lean.in` proves the outputs of
the extracted `assemble_lift_group` loop using the extracted
`finish_lift_slot` constructor. The theorem takes a positive row
width, a group size that fits u32 and an ordered list of slots
with matching evaluation lengths, consecutive physical ranges and
correctly sized masks. The input vector, range plan and flat masks
must be the corresponding projections of that list. With masking
disabled the flat vector and every slot's mask vector are empty.
The proof tracks the consumed mask prefix and both output lengths
through each iteration. The resulting commitments and retained
states match the slot list in order, including each owner, buffer,
mask block, shared tree, group tag and bound root. The checker
guards the Rust closure binding at the call site.

`Assembly.planned_group` derives the ordered slots and all three
projections from a successful `plan_lift_group` on the same input
vector. It requires the group size to fit u32. For positive masking
width it needs one mask vector per planned physical row, each of
that width. For zero width it needs an empty flat buffer. It
derives the row counts, offsets, slot indices, evaluation lengths
and per-table mask partitions without a separate layout premise.

The Rust regression `lift_assembly_orders_slots_and_stops_at_first_error`
checks both masking modes and callback counts for a mismatched
plan length, missing masks and a rejected slot. The group theorem
covers well-formed inputs.

For masked groups the streaming and fallback paths both use
`place_lift_batch`. The fallback reuses the flat mask buffer
already allocated for streaming. `LiftBatchPlacement.lean.in`
proves that the extracted helper returns the codewords in order
and replaces exactly the corresponding interval of masks.
`BatchPlacement.same_as_full` shows that consecutive batches of
any sizes give the same codeword list and mask buffer as one
full batch, given the same ordered pairs and a buffer of the
correct length. `BatchPlacement.scheduled_table` combines this
placement with the group planner and mask move. A table can span
multiple batches. Its masks come from the second components of
the encoded rows for that table, assuming each has the requested
width. This theorem starts from the encoded pairs and makes no
assumption about the initial contents of the flat buffer.

`LiftBatchDriver.lean.in` checks the SHAKE backend's extracted
`visit_hash_batches` loop and the LiftWHIR batch count and range
functions. `BatchDriver.callback_order` proves that the loop has
the same effect as visiting the ordered windows for any stateful
callback. `range_exact` proves that each window is nonempty and
within bounds. `cover` proves that concatenating them gives precisely
the row indices from zero up to the total, excluding the total.
This includes partial final batches and machine-word endpoints.
`stream_equivalent` gives identical codewords and mask buffers to a
single full batch when parallel collection returns the ordered
encodings of each window. The caller checks guard the SHAKE closure
that prepares a batch, feeds all hash groups and drops the batch.

`LiftIndexedCollect.lean.in` models Rayon's indexed `Range<usize>`,
map and Vec collection. Each fork divides the producer and the
reserved output slice at the same midpoint. Each leaf records a
checked write offset and mapped value per input. Reduction joins
adjacent initialized regions, and collection checks the final count.
`IndexedCollect.drive_exact` proves that every finite split tree
produces consecutive write offsets and the mapped range in order.
The left and right subtrees can have different shapes. The model
uses element offsets and assumes the semantics of disjoint writes
and ordered join results. It does not verify unsafe pointer operations,
thread scheduling or the Rust allocator. The checker uses offline
Cargo metadata and checks the resolved Rayon 1.12.0 sources for
changes to the modeled path.

`IndexedCollect.encoded_group` applies this result to independent
split trees for the 16-row windows and the full fallback. For the
same deterministic row encoder, both produce the same codewords
and flat masks. In masked mode, successful extracted tail draws
with room for the appended coefficients imply the required mask
widths. In unmasked mode the flat mask vector stays empty.
With a successful plan and a group size that fits u32, the theorem
derives the input to `Assembly.planned_group` and its ordered outputs
for a supplied tree and root function. It does not require a
probability law for the seeds or a random oracle.

Masked LiftWHIR commitments draw one 32-byte seed for each physical
row in global row order before parallel encoding. The plain and lifted
opening masks draw one such seed per extension component. This replaces
the previous XOR of a public row index into a shared seed and avoids
relying on the behavior of row generators under those related keys.
The parent generator supplies 32 bytes per row or component, previously
32 per operation. The seed buffer uses the same number of bytes.
Deterministic test vectors and the position of the parent RNG after a
masked operation can change. The verifier and wire format are unchanged.
Unmasked commitments consume no seed bytes. Tests check the next RNG
output against a reference after both masked and unmasked commitments.

`LiftMaskDraws.lean.in` proves that the two extracted sampling loops
replay a stateful callback in order, including its final state. Given
room in the coefficient vector, `MaskDraws.retained` proves that a
successful tail draw appends exactly the retained values and preserves
the coefficient prefix. `MaskDraws.opening` combines a message and
its tail into one consecutive sequence of draws. A field draw may
consume multiple raw RNG outputs. The checker guards the Rust bindings
to seed filling and field sampling. These draw-order theorems do not
assert seed uniqueness, independence or cryptographic RNG security.

For Goldilocks and BabyBear, `Field::random` uses the multiply-and-reject
algorithm from the locked rand 0.9.5 uniform integer sampler. Its two
candidate functions and retry loop are extracted from
`algebra/src/random.rs`. For a word radix M and modulus p, the sampler
multiplies a word by p and rejects when the low word is below M mod p.
Otherwise it returns the high word. `LiftFieldDraw.lean.in` proves
the machine arithmetic and counts the accepted preimages of every
residue. There is one for Goldilocks and two for BabyBear.

`FieldDraw.gold_uniform` and `FieldDraw.baby_uniform` give the exact
probability of any residue event under independent uniform 64-bit
and 32-bit words respectively. They use the limiting law of the
unbounded rejection loop. `FieldDraw.prefix_run` connects a supported
successful prefix of that model to the extracted loop given a callback
supplying its recorded words, including rejected attempts. For
successful candidates, `gold_value` and `baby_value` prove that
the native field representations denote the accepted residue.
This includes the extracted BabyBear Montgomery conversion.
The bindings to the RNG and constructors are source checked.
The probability result assumes ideal words and does not prove
the behavior of `StdRng` or other field samplers.

`LiftRetryCost.lean.in` tracks how many words one draw consumes.
For every finite prefix of the ideal word stream, `FieldDraw.timed_law`
gives the joint probability of a successful return, its word count
and its residue. `FieldDraw.length_uniform` proves that restricting
successful returns to any set of word counts preserves the uniform
residue law whenever the selected event has positive probability.
This includes observing the exact number of retries. It says nothing
about other timing information or the internal state of a concrete RNG.

For a draw consuming `T` words, `gold_cost` and `baby_cost` give
the following ideal probabilities and expectations for every natural
number `f`. The prefix length `f` is only used in the analysis.
The Rust sampler continues until acceptance.

| Field | Probability that T exceeds f | Expected words |
| --- | --- | --- |
| Goldilocks | (4294967295 / 2^64)^f | 2^64 / 18446744069414584321 |
| BabyBear | (268435454 / 2^32)^f | 2^32 / 4026531842 |

The algebra test `uniform_words` compares 65,536 outputs per field
and the next RNG word with the previous sampler. It also forces two
rejections followed by the maximum input word for each field and
checks low products just below and exactly at the rejection threshold.

Both binomial extension `random` entry points now call the base
field's `Field::random` for each coordinate. Custom base fields that
override this method can therefore change the sampled sequence.
The `StandardUniform` path shares the fixed-array writer and keeps
its own base distribution. The regression compares 1,024 samples
from each `random` entry point and the next RNG word with the prior
sampler for all nine exported Goldilocks and BabyBear extensions.

In `LiftExtensionDraw.lean.in`, `ExtensionDraw.exact_draw` proves
that the extracted writer agrees with `MaskDraws.replay` for any
degree and stateful callback, including coordinate order, final
state, failure and divergence. Under the independent product of
the ideal base draw laws above, `gold_extension` and `baby_extension`
give probability `|event| / p^D` for any event on the D coordinates.
This accounts for BabyBear's Montgomery encoding. The argument
needs no random oracle. It does not establish independence for a
concrete RNG, uniformity of an arbitrary `StandardUniform` instance,
or irreducibility of the extension polynomial.

The slot constructor treats the tree and digest types as opaque.
It takes the prepared pair and supplied metadata at its boundary.
The FFT inside the row encoder, the correspondence between Rayon
and the collection model, random generator behavior and the hash
backends remain outside these theorems.

Both Boolean evaluation-to-coefficient routines use the same
`visit_monomial_stages` driver. For a row of length 2^k,
`LiftMobius.lean.in` checks the extracted loop through all k doublings,
including the last increment and the single-element case.
`Mobius.stage_exact` derives the stage from the action on each
aligned pair of half-chunks. The low lane is unchanged and the high
lane subtracts its low partner. `Mobius.gold_stage` obtains this
field relation from the extracted Goldilocks scalar subtraction
or a model of the two unsigned AVX-512 masked corrections, including
noncanonical representatives.

For any two input rows agreeing strictly before position i, the
output difference at i equals the input difference there.
`Mobius.triangular` proves this invariant for the entire schedule.
`Mobius.suffix_permutation` derives bijectivity on every suffix
over a finite additive commutative group with the prefix held fixed.
No triangular matrix or coefficients have to be supplied.
`Mobius.uniform` connects this to the extracted driver. For any
event on the output suffix, exactly as many input suffixes reach
the event as there are elements in it. Thus a uniformly random
suffix remains uniform for each fixed prefix. This argument uses
no random oracle. It concerns randomness in the evaluations before
the transform. The LiftWHIR masks appended afterwards are separate.

The callback still has to read and write the indicated pairs.
The checker pins both Rust loops, dispatch and SIMD code for review.
It does not verify Rayon, vector loads and stores, or the hardware
implementation of the intrinsics. The regression
`monomial_stages_recover_evaluations` compares serial and parallel
outputs and checks an independent scalar inverse at both parallel
cutovers. The result about suffixes alone does not establish the
FFT evaluations or the distribution of the original masks.

The serial cyclic FFT reuses a buffer whose inactive suffix can
contain arbitrary old field words. `LiftSparseFFT.lean.in` checks the
extracted `fft_split_active` loop, range copies and zero fill. When
the live prefix fits in the left half, the right half receives that
prefix and explicit zeros. Otherwise only the overlap needs sums and
differences. The rest of the right half copies the corresponding left
lanes. The live count on the left becomes the minimum of the previous
count and half the length. Its remaining words may still be stale.

`SparseFFT.gold_ops` identifies the pair of words returned by the
extracted scalar Goldilocks addition and subtraction. `gold_law`
proves the field equations for those words. `SparseFFT.stage`
proves that both resulting branches, interpreting
the inactive left suffix as zeros, agree with `NTTButterfly.reduced`.
`run_exact` composes the extracted splits in a model of the serial
driver. Each step uses a negacyclic transform for the odd branch and
recurses on the even branch with the squared root. It permits a
fallback at any depth. `prepared` includes copying the original
coefficients into arbitrary storage and gives polynomial evaluation
at the bit-reversed powers of the primitive root. This covers an
empty coefficient list and uses no random oracle.

For Goldilocks, `LiftDomainRoot.lean.in` supplies the primitive-root
premise. WHIR requests a candidate for log size `max(bits, 5)`.
The extracted validator rejects zero bits and squares the candidate
`max(bits, 5) + 1 - bits` times. It then squares the resulting root
`bits - 1` times and tests for minus one. In odd characteristic the
last test implies that squaring once more gives one and rules out
every smaller order. `DomainRoot.previous_checks` proves equivalence
to the former pair of power checks. Setup uses exactly
`max(bits, 5)` squarings after the lookup for positive bit counts.

`DomainRoot.gold_accepted` obtains the exact order from the successful
Rust check for any candidate word. This uses extracted multiplication,
negation and equality. A bad root provider can still cause setup to
fail. The same squaring loop supplies every round generator.
`generator` proves its order equals the initial size shifted right by
the cumulative shift, provided that shift is at most the initial bit
count. `gold_fft` and `round_fft` apply these results to the serial FFT
model. They require an accepted setup root and the matching buffer
size. A caller that overwrites the public parameters must establish
these conditions again. The surrounding setup, bit count and shift
calculation are guarded Rust source, outside the extraction.

The Rust regression `checked_domain_root_matches_both_order_checks`
compares the old and new tests on Goldilocks and BabyBear, including
zero, one, minus one and candidates of smaller order. It also checks
the squaring count. `round_generators_have_the_scheduled_order` tests
the initial, intermediate and final domains for three schedules.

The fallback uses radix-two decimation in frequency (DIF).
`LiftDIFModel.lean.in` defines the recursive computation on the two
halves. The even branch takes sums and the odd branch multiplies each
difference by its twiddle before recursion. `DIF.twist` proves that
this is equivalent to carrying the twiddle in the base of the
reference transform. `SparseFFT.run` uses this recursion whenever
the cached path stops.

`LiftDIF.lean.in` checks the extracted table builder, lane loop and
stage driver. `DIF.table` and `powers_value` establish the successive
powers of the root. `lanes_exact` checks each table index
`(base + j) * stride`, the two updated slices and their lengths.
`stages` proves the order of the passes and that halving the length
while doubling the stride preserves the domain size. `checked_round`
combines these results with the checked Goldilocks round root to give
polynomial evaluation at the bit-reversed powers of that root.
The result is relative to the input array at the start of the passes.
The Rust wrapper copies the coefficients into a zero-initialized
array and returns immediately at size one.

`LiftDIFRouting.lean.in` derives `Dispatch` for a model of the three
Rust scheduling paths. `DIF.Routing.partition` checks the extracted
choice of whole halves or 2048-element subchunks. The stride equals
the number of complete chunks in the array, so the Rust decision
uses that count directly. For each chunk and subchunk, `work_ok`
checks the extracted offset multiplication and executes the lane
loop on slices of the input to the pass. `collect_exact` records
the results by chunk and subchunk index. `halves` proves that the
two destination positions read the corresponding pair of outputs.

`DIF.Routing.checked` starts with a successful Goldilocks root
check, a bounded shift, the corresponding buffer length and a
coefficient slice that fits. It includes zero initialization, the
coefficient copy and the size-one return. For any permutation of
the jobs in each pass it gives polynomial evaluation in bit-reversed
order. This result no longer requires a caller to supply `Dispatch`.
The model reads each pass from a snapshot. The implementation still
relies on Rust and Rayon to give disjoint mutable chunks, pair them
in index order, and finish the pass before starting the next one.

`LiftNativeFFT.lean.in` specializes the serial model to Goldilocks.
`SparseFFT.nativeRun` takes the cached branch for a matching plan
only at domain logs 6 through 28. It runs `NativeGoldNtt.forward`
on the difference half at log one smaller. `nativeOdd_exact` proves
that the size and log checks succeed and that the scalar output
gives the required odd evaluations. `nativeRun_exact` extends this
to every level, squaring the root for the sum half and using the
recursive DIF model where the cached path stops.
`DomainRoot.native_round_fft` connects the accepted setup root,
bounded round shift and coefficient copy to this computation.

`LiftPlanSelection.lean.in` replaces the Boolean cache choice in
the Goldilocks driver model with `fft_matching_plan`, extracted
from the helper shared by both Rust serial drivers. For any
representable power-of-two length, `DomainRoot.selectPlan_exact`
checks the leading-zero count, both subtractions for the log,
the size limits and the lookup key. `selectPlan_iff` proves that
a plan is returned exactly when the domain log is in 6 through
28, the lookup at one log smaller succeeds and the advertised
root equals the current root in the field. The extracted
Goldilocks equality allows different representations of the
same residue.

`selected_odd` uses the advertised root for the scalar transform.
`driver_exact` applies the selection at every level and squares
the current root with the extracted Goldilocks multiplication.
`driver_round_fft` covers an arbitrary lookup function, including
misses and wrong roots, starting with an accepted setup root and
a bounded round shift. The Rust test
`fft_matching_plan_checks_size_lookup_and_root` covers each
power-of-two length representable by the host and checks the
lookup count, key and result for all three outcomes.

`LiftCachedFFT.lean.in` connects that selection to the Goldilocks
cache and constructor models. `CachedFFT.get_exact` proves that
both hits and misses in a valid cache return the constructed table
and leave a valid cache for all requested plan logs 5 through 27.
`stored_exact` proves equality of the entire forward twiddle array
with the scalar transform's raw words, including their bit-reversed
positions. `stored_odd` runs the scalar kernel on the stored array.

`snapshot_agrees` proves that a hit on a retained snapshot gives
the same table as a serial lookup, including a lookup that must
first construct the plan. `CachedFFT.round_fft` starts with a
reachable cache state. After each successful selection the next
level can use the updated state or a fresh view from any reachable
publication history. The result holds for every such schedule.

`NativeGoldSimd.lean` models the AVX2 and AVX-512 Goldilocks
forward kernels in the locked `concrete-ntt` dependency. Its
`widening_exact` proves the low and high words of the product
from four 32-bit products. `reduce_exact` checks the borrow and
carry corrections, and `butterfly_exact` checks both results on
canonical input words. `packed_exact` checks the input and output
interleaves and the twiddle permutation for the last two AVX2
stages and the last three AVX-512 stages. `blocks_fit` proves the
register and twiddle counts divide evenly for a transform of size
at least 16. `stage_exact`, `breadth_exact` and `depth_exact`
derive equality to the scalar output words, including the switch
to recursion above 1024 entries.

`CachedFFT.round_fft` allows a scalar, AVX2 or AVX-512 forward
kernel at each plan size. The checker guards the resolved source
of the widening multiply, permutations, dispatch and transform
against changes. The model describes lane values and buffer
indices. It relies on the Rust intrinsics, casts, in-place loops
and CPU dispatch implementing those operations. The inverse
kernel is covered separately by `NativeGoldSimdInverse`. The Rust regression
`forward_words_match_odd_root_evaluation` compares every output
word against direct polynomial evaluation at the bit-reversed
odd powers of the root at sizes 16, 32, 512, 1024, 2048 and 4096.

The Rust wrappers must supply the indicated slices, lengths, lookup
results and roots. Source checks cover both serial loops, the cache
adapter, Goldilocks cache methods and the prime64 table wrapper.
They flag changes for review. The actual memory behavior of ArcSwap,
allocation, retry progress and the entire Rust driver are outside the
proof. The fallback routing theorem above is separate from the
recursive DIF model used here.

`dif_partitions_cover_each_half_in_stage_order` checks all stages
for power-of-two sizes from 2 through 2^20. On a dense 2^14 input,
`dif_dense_outputs_agree_across_thread_counts` compares all outputs
using one, two and four workers.
`dif_fallback_matches_horner_across_parallel_cutovers` checks every
twiddle on domains of sizes 2048 through 16384 for Goldilocks and
BabyBear. It compares every output for 31 coefficients and samples
dense outputs at block boundaries and regular intervals. The Rust test
`sparse_fft_reused_storage_matches_direct_evaluation` compares the
serial routine with Horner evaluation on domains of size 1 through
512 using two root choices. It reuses the same output buffer while
changing the number of coefficients.

WHIR uses a field's optional `FIXED_LE_BYTES` view for direct copies.
The default uses serialization. On little-endian targets, Goldilocks
exposes the stored u64, including noncanonical representatives, and
BabyBear exposes the stored Montgomery u32. Both use safe bytemuck
views. Custom fields can opt in when the entire slice matches the
concatenation of fixed-int bincode element encodings and each element
occupies exactly its Rust size. The extension fields use serialization.
The regression `lift_columns_match_scalar_for_each_byte_view` compares
both base fields with scalar serialization and checks the fallback
selection for extension fields.

`LiftLeafBytes.lean.in` checks the extracted Rust helpers for selecting
a byte range, copying it into a buffer and replacing the column index.
`LeafBytes.word_block` derives the required range from a row of
fixed-width little-endian words. Given matching rows, an initialized
header and room for the data, `LeafBytes.packed_column` proves the
modeled loop's exact byte output for any word width, including four
bytes for BabyBear and eight for Goldilocks. Its 84-byte header contains
`LWH1`, the 64-byte context, the index and the element count.
`LeafBytes.column` specializes this to the verifier's 64-bit
`WhirLiftCache.column` layout.
For fixed dimensions, context and index, `WhirLiftCache.column_inj`
then gives uniqueness of the encoded block before hashing.
`LeafBytes.tile` relates the two slices in a 32-column tile to a
direct slice. `LeafBytes.streamed` proves that concatenating ordered
batches preserves the message. These statements need no random oracle.

The checker pins the Rust dispatch, lane order and field codecs for
review. These source checks do not verify the parallel loops, bincode,
bytemuck, or equivalence of incremental and one-shot hashing.

`LiftTaggedTree.lean.in` separately checks the current tagged Merkle
builder. The checker extracts the helpers in
`pcs/src/utils/merkle_tree.rs`, including `build_merkle_layers`.
It reuses the size and root access proofs from `MerkleWindow.lean`
against the live helpers. `TaggedTree.loop_exact` proves that
each window splits into the current layer and its parent slots,
that writing those slots preserves the other nodes, and that the
level starts at one and advances once per layer. The proof shows
that a layer with at least eight outputs always fills whole groups
of eight.

`TaggedTree.tagged_root` gives the complete flat tree and the digest
read from its last slot. It takes a depth at most 32 with room for
the allocation-size shift, leaves fitting the bottom layer, and a
buffer initialized with those leaves followed by default padding.
`TaggedTree.Writes` specifies each scalar or SIMD lane's output.
`lane_order` proves the two child offsets and the u32 position tag
agree with the scalar recurrence. The digest function is arbitrary.
`verifier_parents` relates that recurrence to the verifier's
`WhirMultiProof.node` and parent computation under a complete cache.
No random oracle assumption is used for this relation. The parallel
writes and hash backend implementations still have to satisfy
`Writes`.

`LiftTreeInit.lean.in` discharges the depth and storage premises.
`TaggedTree.depth_exact` proves that taking the bit length of
`n - 1` for more than one leaf and zero otherwise gives
`Nat.clog 2 n`. `initialize_exact` proves the result of allocating
the padding vector and copying the leaf prefix. `digest_builder`
combines these operations with the extracted traversal and root
read for arbitrary prior storage, using value-copy semantics for
digests. It accepts at most `2^min(32, usize::BITS - 2)` leaves.
This bound covers the node tags and the shift for the allocation
size. As elsewhere, the model assumes successful allocation.
The empty tree has a single padding slot and depth zero.

`LiftRootBinding.lean.in` checks the extracted choice of the
LiftWHIR v2 tag and tuple. Only slot zero of a one-member group
uses the singleton tag. The fixed-width model encodes the tag
length in eight little-endian bytes, each Digest512 as two 32-byte
arrays, and the group index and count in four little-endian bytes
each for the grouped format. `RootBinding.bind_exact` proves
agreement with `WhirLiftCache.bound` for all u32 indices and counts.
`TaggedTree.bound_tree` uses one digest function for the entire
tree and its outer binding. `RootBinding.authenticated` derives
the descriptor link from a successful binding lookup in the final
cache, given the existing cache protection and opening premises.
The checker guards the Rust wrappers and digest serializer. The
proof models bincode's fixed-width encoding and leaves the digest
implementation abstract. It adds no random oracle assumption.

The Rust test `tagged_layers_match_scalar_framing_and_paths` compares
every stored node with an independently framed scalar computation
for SHA-256, SHA-512, SHAKE256 and BLAKE3. It reuses each tree across
empty, singleton, padded and power-of-two inputs, and checks every
real leaf's authentication path.
The depth regression compares the previous formula at machine-word
power-of-two boundaries. `lift_root_matches_fixed_width_descriptor`
checks the binding bytes independently for SHA-512, SHAKE256 and
BLAKE3, including a multi-byte index and the maximum u32 count.

The checker guards caller bindings and a seeded
regression compares roots against low-level
commitments of independently assembled physical words. It checks
the retained states and owned allocation reuse for widths 3 and 4
and group sizes 1 and 2. The low-level reference shares the Merkle
builder. A separate boundary test exercises the largest u32 group,
invalid tags, zero dimensions, inconsistent lengths and overflow.

The script checks the wrapper and dense constructor against the
modeled layout operations. Rust regressions compare serialized bytes
with the previous owned representation and check all 9,330 combinations
of lengths 0 through 4, six entry choices and physical counts 0 through 5.
For every valid combination they also compare the selected indices
and slices with a linear search. The padding regression checks widths
1, 3, 4, 5, 7 and 8 with eight lanes.

`LiftCall.registered` constructs the reader from this preflight and
the successful return of `checked_lift_offsets` with the translated
auxiliary cursor.
`LiftCall.evidence` derives the two block lists and the allocation
result that the lower-level registration interface takes separately.
`LiftCall.scanned` supplies the scan result to `Instance.scanned_shapes`.
`LiftCall.indexed` and `mask` identify every returned row, cross and
mask offset. `LiftCall.callback` uses this registration to evaluate
the final cube given the transcript bytes and their public boundaries.
This still requires the incoming cursor, the stage conversion and routing
results, the plan, and the reader and table
inputs. The reader receives raw base
words and four-word extension coefficients. `WhirStageSerde.row_at` and `cross_at`
prove that every index in the resulting shape retrieves an actual
entry, including when other tables have different lengths.

`WhirStageSerde.parse_input` starts with nested lists and their actual
lengths. Given the row and cross shape checks, the public head length
and the gamma exchange length, the parser returns the normalized row
words and the original cross coefficients. `packet` connects those
values to assembly and `Instance.callback_bytes` to the final cube.
`wire_scalar` and `wire_row` connect the extracted scalar normalization
and its pointwise application to the modeled row encoding.

From FormalProof4FHE, run `scripts/check-hasteboots-lift-frames`.
The Rust test uses the transcript audit feature to capture one synthetic
SHAKE input. Lean compares the complete bytes, decodes the two frames,
and checks rejection after corrupting lengths, labels, kinds, the
quartic degree or frame boundaries. The fixture includes an empty
vector and the bincode length transition at 251. It places the frames
next to each other to exercise serialization in isolation. The formal
transcript proof accounts for the intervening gamma exchange.

### Main LiftWHIR final check

For the blinded main opening, `WhirLiftFinal.program_eq` derives
the 12 challenges from four sumcheck records of lengths 1, 4, 4 and 3.
The final check uses the stage callback once to produce 64 weights
on the remaining six variables. Both DEEP terms use all 12 challenges.
The three saved constraints start at offsets 1, 5 and 9, so they use
11, 7 and 3 challenges respectively. Each starts with the out-of-domain
point and keeps the queried points in order, including repetitions.
The first point has coefficient gamma and each successive coefficient
gains one factor of the same round's gamma.

`WhirLiftFinal.reconstructed` proves equality with sequential folding
at each of the 64 indices. `Instance.callback_recorded` connects the
decoded rows and challenges to the recorded values when the verifier
has the corresponding draw receipts. `Instance.optimized_eq` proves
equality of the two Lean oracle programs on both sides of the verifier,
including oracle requests, continuations and rejection paths. This
equality holds before choosing a distribution on oracle responses.

The adapter derives the lane count and stage tags from the reader.
`WhirPlanRange.tables` proves successful Goldilocks table construction
for every power of two from 16 through 2^27. The kernel checks the
root search at depth 27 and a prefix argument covers smaller depths.
The row cap for the calibrated verifier remains 2^18.
`Instance.plan_valid` uses the existing row cap, a power-of-two width
and the block geometry to discharge the table premise of
`Instance.combined_cube`. For either canonical role plan,
`Instance.calibrated_ready` suffices given width 4, polynomial size
1024 and at least eight low variables.

`Instance.optimized_risk` transfers the single-stream failure bound
of 2^-80 to this verifier given valid geometry on each side, the
auxiliary equation fit check and the primary command budget
`q ≤ 2^46`. The ROM assumption enters through the single-stream law
described below. No extra oracle calls or Rust checks are required.

Run `cargo test --locked -p pcs --lib whir::tests` for the Rust
regressions. The blinded opening test compares the final allocator
cursor, every sparse term and every right-hand side with the prover's
output. Six malformed messages exercise the four row errors and both
cross length errors with an allocator that panics if called. The test
uses zero masks solely to make the fixture deterministic.

The proof script's `check_final_sources` checks digests
of the stage callback, point and challenge recording, final check,
and three arithmetic and sumcheck helpers. These checks flag source
changes for review. The Lean equality concerns the functional model.

### Random-oracle boundary for the input verifier

Concrete hash security and the underlying protocol extraction
guarantees remain explicit assumptions. The random-oracle analysis
models a shared byte stream. Applying its security estimate to the
deployed hash requires a separate assumption about that implementation.
The deterministic arithmetic and root checks above use neither the
random-oracle law nor the protocol extraction guarantee.

The prover's private randomness has a separate assumption. For
efficient observers at the claimed work budget, we assume that
the concrete RNG and field sampler, initialized with fresh independent
seed material, produce draws computationally indistinguishable from
the ideal draws used by the hiding proofs. This assumption supplies
no numerical advantage by itself. It does not cover seed reuse,
incorrect draw counts or a mismatch between the Rust and Lean
samplers. The verifier's random-oracle law is independent of this
prover-side assumption. For the adaptive Goldilocks block-value
game and the serialized, grouped and shared-tree leaf games,
`SeedHybrid` allows the assumption to be stated on raw RNG streams
alone, even if some seeds never produce the required suffix.
Application to the prover requires the modeled draw order.

`WhirPointwiseAudit.accepts_iff` and `Instance.deterministic` hold
for every fixed response function. They use the shared byte-stream
addressing rules. They require no independence, uniformity or
probability estimate. Acceptance is equivalent to the recorded
machine result together with the table and digest checks, stage and
mu draw coverage, terminal observations, both checked GKR traces
and both main opening execution records. The adapter also supplies
the exact stage shapes and offsets. Execution records alone do not
prove that the opened words satisfy the circuit.

`WhirPointwiseAudit.failure` contains exactly the response functions
that admit an accepted result without `WhirWireAudit.ExtractionReport`.
This remaining conclusion covers frozen metadata, extraction and
the circuit and opening statements about the extracted memory.
`Instance.guarantee_iff` proves for any measure and any error budget
that the full report guarantee outside an exceptional set of that
budget is equivalent to bounding the mass of this one event.

`WhirExtractionReplay.same_failure` proves that fixing just the
stream bytes in the completed log preserves failure in both directions.
This log includes full 64-byte cache reveals for observed keys.
`stream_only` proves that every coordinate in these logs belongs to
the SHAKE stream. Digest reads use the same stream at offset zero.
The distribution of an independent digest oracle is irrelevant.
`Instance.stream_risk` states the 2^-80 failure bound directly on
`WhirStreamLaw.Responses`. This space has one random byte for each
input and offset. Repeated reads at the same address always agree.
`WhirStreamLaw.cylinder` proves that expanding these responses
preserves the probability of every finite stream assignment.

For a fixed verifier, let `L` be its finite set of reachable completed
logs. Write `C(l)` for the assignments matching log `l`, and `d(l)`
for the number of distinct byte coordinates in that log. Under the
preflight bounds, `Instance.risk` gives the following transfer bound
for any distribution `μ` of response functions.

```text
μ(failure) ≤ 2^-80 + Σ[l in L] max(0, μ(C(l)) − 256^(-d(l)))
```

The ideal estimate enters through `WhirPointwiseAudit.risk`.
`Instance.audit` recovers the original bound because the excess
vanishes for the shared ideal law. `WhirExtractionReplay.limited`
also proves zero excess from jointly uniform SHAKE bytes on finite
sets up to the largest replay footprint. This is a sufficient
condition. The primary command budget alone does not give that
byte bound. The finite sum is a proof device and adds no verifier
work. No small excess has been established for a concrete hash.

`WhirExtractionReplay.accepted_transfer` and the adapter theorem
`Instance.accepted_risk` let the comparison ignore rejected logs
entirely. Let `A` contain the logs for which replay passes the input
verifier. For any nonnegative factor ρ the bound is

```text
μ(failure) ≤ ρ · 2^-80 + Σ[l in A] max(0, μ(C(l)) − ρ · 256^(-d(l)))
```

For example, if every accepting log has at most twice its ideal
probability, the bound is 2^-79. Checking this sufficient condition
requires no classification of which accepting logs fail extraction.
All probabilities here are unconditional. The event is acceptance
together with failed extraction. Conditioning on acceptance would
require accounting for the probability of acceptance.

### Comparing one byte at a time

`WhirByteTransfer.extraction` gives another bound for any probability
law μ on response functions, including correlated bytes. It uses the
joint command and ledger limit and both stage plan bounds. The only
ideal extraction estimate it uses is B = 2^-80 from
`WhirPointwiseAudit.risk`.

For each accepting log, reveal distinct stream coordinates in order
of first observation. Within an observation the proof uses the
coordinate set's list order. Include the cache reveals. Each step
extends an assignment P by fixing one previously unseen byte to
its recorded value, giving a smaller event C. Write I(C) for its
ideal probability, 256^(-d) after d distinct coordinates. Take the
union of the steps across accepting logs, counting equal triples
of coordinate, C and P once. Then

```text
δ(P,C) = max(0, μ(C) − μ(P) / 256)
μ(accept and fail extraction) ≤ B + Σ min(δ(P,C), δ(P,C) × B / I(C)).
```

This uses joint probabilities even when μ(P) is zero. Rejected
logs need no separate test, though their probability can contribute
to a shared prefix. If μ(C) ≤ μ(P) / 256 on these steps,
`loss_zero` recovers the ideal bound. `ideal` verifies this for the
ideal law. No independent digest distribution is needed.

`telescoping` adds the positive increases in the likelihood ratio
along each log. For a shared step, the failing logs that use it
are disjoint and lie inside C. Their total ideal probability is
bounded by both I(C) and B, giving the minimum in the sum.
For example, if the first byte has probability 1/128 for one value
and no other step has positive excess, this step contributes at
most B even if many accepted logs use it. The bound does not
establish a small error for a concrete hash.

### Which extra digest bytes enter the extraction bound

`WhirScopedReplay.transfer` and `WhirScopedReplay.byte_transfer`
give the two comparisons above with shorter replay logs. They keep
every primary observation, including short reads at arbitrary
offsets. For each distinct exposed input, `trace` appends its
first 64 bytes only if the input passes one of these tests.

* The final cache uses `finalKeys` throughout the primary run.
  The auxiliary root in the primary output selects one layout
  for each branch. For every physical row, `table` allows a
  descriptor encoding for its assigned group's context or a
  column encoding with that context and the group's row count.
  Mask columns use four rows and one of the two mask contexts.
  Column addresses have 19 bits and each row has two base
  elements. Merkle node encodings must have a valid level and
  parent index for a depth-19 tree.
* The auxiliary cache uses the commitment context and the prefix
  before the first exposure of the eta request key. The key comes
  from the primary result's `preEta` and the public profile. If
  there is no such exposure, the prefix is the whole bounded run.
  Within this prefix, `auxiliary` recognizes a WHIR group descriptor
  encoding or a plain leaf encoding for that context. A leaf uses
  a 15-bit address, a positive 32-bit row count and four base
  elements per row. This includes the mask leaves. Merkle nodes
  must fit a depth-15 tree. These encoding tests are mathematical
  predicates and can be expensive to decide.

`path` proves that the recursive Merkle lookup stays within these
level and index bounds. `result_eq` uses the root equality in
each extraction witness to select the same layout as the primary
output. Even if the witness uses a different parent, its auxiliary
root agrees. No agreement on columns from other layouts is needed
unless their encodings are also selected by these tests.

`window_eq` and `needed_eq` prove that the primary observations
determine the cutoff and the selected inputs even though the eta
key is chosen from the result. For a byte absent from the primary
log, `added` gives the exact rule for its inclusion. Its offset
must be below 64 and its input must be exposed and pass one of
the two tests. For example, suppose an auxiliary leaf first appears
after the cutoff and only offsets 0 through 7 are read. Unless it
also matches a final-cache test, `late` excludes the other 56 bytes.

`covered_iff` proves that the shorter log and the primary log have
identical byte footprints exactly when the primary reads already
cover offsets 0 through 63 of every selected exposed input. Several
overlapping reads can supply this coverage. In that case,
`primary_iff` proves that fixing only the primary bytes preserves
acceptance for each output and preserves extraction failure. Only
the original run needs to satisfy the coverage condition.

The modeled input verifier also makes digest requests after the
primary run. `observations_eq` identifies its complete observation
log, with hashes represented as 64-byte stream reads. The monitor
uses the broader `WhirLoggedColumns.relevant` tests. `final_relevant`
and `fetched` prove that these requests and the original reads
together cover all selected final-cache inputs. They also cover
the auxiliary Merkle nodes.

`finished_iff` characterizes when the replay footprint is contained
in that completed log. For each auxiliary descriptor or leaf input
exposed before the eta cutoff and outside the monitor, the primary
log must cover its first 64 bytes. Those bytes may be read later
in the same run. Under this condition, `verifier_iff` proves that
agreement on the modeled verifier's observed bytes preserves both
acceptance and extraction failure. This condition concerns byte
coverage. The probability bounds above also apply when it fails,
with the missing bytes included in the replay comparison.

`prior` proves agreement on the relevant cache entries at the
earlier challenge. `report_eq` uses equality of the decoded
descriptors, frame and Lift words to preserve the full extraction
report. `accept_stable` and `failure_stable` show that fixing the
shorter record preserves both acceptance and extraction failure.
The sets of response functions matching distinct records are
disjoint, and `mass` sums their probabilities exactly.

For any response measure and finite nonnegative factor ρ,
`improvement` proves that the accepting-log likelihood error
cannot increase. The proof groups full logs by their shorter
record and compares the event consisting of records with positive
excess. The byte-level estimate is valid on the shorter logs too.
There is no corresponding monotonicity claim for its sum of
local charges. This changes the proof's probability comparison
only. It makes no change to verifier requests or Rust execution.

### Completing the log after acceptance

`WhirAuxFinish.verifier` is an optional Lean wrapper for
`WhirInputAudit.verifier`. It removes the early byte-coverage
premise from replay by requesting any missing auxiliary digests
after the verifier has decided. `preserves` proves that the wrapper
returns the same result and preserves the original log as a prefix.
The complete log is unchanged on rejection. On acceptance it is
unchanged exactly when `earlyCovered` holds.

The wrapper reconstructs the primary history from the observed
log on a tape with zeroes at unread coordinates. `schedule` proves
that this gives the same request list as the original world.
An input appears on the list exactly when all of the following hold.

* It is an auxiliary descriptor or leaf for the selected context
  and was exposed before the eta cutoff.
* It lies outside the existing column monitor.
* At least one byte at offsets 0 through 63 is absent from the
  primary log, counting all overlapping reads together.

Each listed input gets one whole-digest request. `cover` proves
that the resulting observations cover the replay footprint.
`necessary` and `minimal` prove that every list of whole-digest
requests appended to the same verifier log that covers that
footprint must include all these inputs. This is a minimum for
that coverage task. It makes no claim about the minimum work
needed to decide extraction failure.

The existing digest completions and the wrapper's requests are
disjoint subsets of the distinct inputs exposed by the primary
run. By `joint_count`, their combined count is at most the primary
log length. Thus the total stays within **2q observations**,
including both completion phases. Individual accepting runs can
still make more requests than before.

`observed_eq` proves that testing failure on the completed log's
zero-filled tape gives exactly the original failure event for
every response function. `risk` retains the ideal bound of 2^-80
under the joint ledger and stage limits. `transfer` gives the
likelihood comparison using only this wrapper's accepting logs.
It holds for any response measure, with the same explicit excess
term as above computed on those logs. No extra coverage hypothesis
is needed. The wrapper and failure test use noncomputable Lean
definitions. No requests were added to the Rust verifier.

### A common extraction witness for each completed log

For fixed public parameters and verifier inputs, `WhirLogWitness.recover`
uses the completed log alone to select five polynomials and four
decoded memories. It tests candidates on the zero-filled tape.
`WhirScopedReplay.reportVia_eq` preserves the report with a specified
witness, so the selection remains valid when unread responses change.

For an accepting run outside the original failure event, `uniform`
proves that every response function producing that log accepts the
same output and satisfies the full report with the selected data.
This allows multiple valid witnesses. The proof uses classical choice
and gives no running-time bound for finding one.

By `missed_eq`, acceptance with no returned witness is exactly the
original failure event, pointwise. The ideal 2^-80 bound under the
same budget and stage limits and the accepting-log transfer therefore
apply without any additional probability loss. This result concerns
the optional Lean wrapper. Concrete hash and extraction guarantees
remain separate assumptions.

### Checking the relaxed bounds before witness recovery

`WhirGuardedWitness.verifier` checks the public parameters before
making any request. It requires `q ≤ 2^46`, `q × n ≤ 2^140` and
`Plan.DegreeBound` for each side. The stage test checks for missing
routes only if the two degrees exceed their allowance. The ledger
check uses Lean natural numbers. The gate capacity alone bounds the
number of gates and leaves the length of the equation list open.

`exact_check` proves equivalence with these numerical conditions.
`compatible` and `unchanged` prove that every input passing the older
`WhirPlanBudget.preflight` keeps the same completed program as
`WhirAuxFinish.verifier`, including its result and observations.
A failed new check gives immediate rejection and an empty log.
`calls` bounds the completed run by `2^47` observations.

For this wrapper, `risk` bounds acceptance without a returned
witness by `2^-80` under the shared ideal oracle, without additional
numerical premises. Outside that event, `valid` certifies the actual
output using the data selected from the completed log.

For any measure μ on response functions, `mass` expresses the
probability mass of this event exactly as a sum over the accepted
logs on which `recover` returns `none`. Let R denote these logs,
C(L) the response functions giving log L, and b(L) its number of
distinct observed byte coordinates. For any nonnegative factor ρ,
`transfer` gives

```text
μ(missed) ≤ ρ × 2^-80 + Σ_{L ∈ R} max(0, μ(C(L)) − ρ × 256^(-b(L))).
```

Rejected logs and successful recoveries contribute no comparison
term. The identity and bound are mathematical statements. Computing
R can require classical witness selection. Bounding the excess for a
concrete hash remains an external assumption.

### Recovering the witness and four round indices from one log

`WhirJointWitness.verifier` is an optional Lean wrapper with the
same result as `WhirGuardedWitness.verifier`. It runs the same
parameter checks. On acceptance it completes the full primary
digest cache so that the round trace can also be replayed.
The two wrappers can return different logs.

After the column completion, `WhirDigestClosure` requests one digest
for each remaining exposed key with a gap in its first 64 bytes.
It skips keys whose bytes are already available across several
observations. It makes no additional requests on rejection.
`minimal` proves that any list of whole-digest requests appended to
the same column log and covering the full primary cache must include
these keys. This leaves open whether a smaller part of the cache
would suffice for the chain alone. The primary log and both completion
steps together use at most `2q` observations, hence at most `2^47`
after the parameter checks.

`WhirJointWitness.recover` selects the five polynomials and four
memories together with a round trace and four list indices from
the completed log. `WhirChainReplay.replay` preserves those specific
indices, including the last round whose seed depends on the oracle.
`WhirJointWitness.uniform` proves that every response function
agreeing with the recorded observations gives the same output and
certifies the selected data. The selection uses classical choice
and makes no claim of efficient extraction or witness uniqueness.

For fixed inputs under the shared ideal oracle, `risk` bounds
acceptance without joint recovery by **`2^-80`**. This is one
exception bound for both conclusions. `mass` and `transfer` give
the same formula above using this wrapper's logs and joint recovery
failures. The concrete distribution comparison is still required.

### Choosing guarded verifier inputs after oracle queries

`WhirLogSelection` allows a finite Lean oracle program to choose an
entire guarded instance, including its proof data, public parameters,
registry, machines and budget. The selector and verifier use the same
response function. The selector's requests are additional to the
guarded verifier's own command budget. The selected instance is fixed
once selection ends.

The selector can set `Case.joint` to request the authenticated chain
alongside extraction. It defaults to false. The bounds below use the
actual logs for the selected mode, including digest completion in joint
mode. `Case.mode_result` proves that both modes give the same verifier
result and each uses at most `2^47` observations.

The choice of mode alone can even be delayed until after seeing all
oracle replies. For fixed inputs, `WhirJointWitness.guarded_subset`
proves that every extraction miss is a joint miss on the same response
function. A joint certificate would supply the missing extraction.
Consequently `Case.both` bounds the probability that either certificate
fails by **`2^-80`**. The observation cap applies to one run. Running
both wrappers separately can cost more.

For each selector log L, write R(L) for the accepted logs of the
selected verifier on which witness recovery fails. Write C(L) for the
response functions agreeing with L. The event E is acceptance with
no recovered witness after selection. Outside E, `certified` gives
the witness and its certificate for the actual accepted output.
For any measure μ, `mass` proves

```text
μ(E) = Σ_L Σ_{V ∈ R(L)} μ(C(L) ∩ C(V)).
```

In the shared ideal oracle, `joint` proves that conflicting answers
give zero mass. For compatible logs the mass is 256 raised to the
negative number of distinct byte coordinates in their union. Hashes
and byte reads use the same coordinates. Repeated reads count once.

The following bounds hold under the ideal law.

* `fresh` retains `2^-80` if the selector and verifier footprints are
  disjoint on compatible failed pairs. The selector can still make
  queries and use their replies to choose the instance.
* `risk` gives `256^k × 2^-80` if each such pair shares at most k
  distinct byte coordinates. `tail` removes this worst-case condition
  by adding the probability that the two actual logs share more than
  k coordinates. For example, k = 0 charges the probability of any
  overlap. The tail event can be defined without recovering witnesses.
* `family_risk` gives `M × 2^-80` for M distinct sets R(L). This
  applies even if the selector reads every byte that verification
  uses. If all choices have the same failed logs the loss is zero.
  `unique_logs` also lets a shared failed log be counted just once
  across different sets.
* `both_risk` covers both modes simultaneously for adaptively chosen
  inputs. Count M using only the failed log sets of `jointPick`, which
  retains the selector's log and sets the selected mode to joint.
  The bound is `M × 2^-80` even if the final choice of mode uses
  information outside the selector log. For any measure, `both_subset`
  also lets a bound on joint misses cover both certification failures.

For arbitrary μ, `transfer` uses the actual selector marginal.
For any nonnegative ρ, the bound is

```text
μ(E) ≤ μ(universe) × ρ × 2^-80
       + Σ_L Σ_{V ∈ R(L)} max(0, μ(C(L) ∩ C(V)) − μ(C(L)) × ρ × ideal(C(V))).
```

The comparison only concerns pairs that can fail. It requires no
uniformity assumption on the selector's own replies. The bounds can
be vacuous if many choices have different failure sets and extensive
overlap. They give no universal 80-bit guarantee for unrestricted
adaptive proof selection. The residual sets involve classical
witness selection and need not be efficiently enumerable.

### Exact risk with unrestricted selection

Fix any set S of allowed verifier cases. A miss means that verification
accepts and recovery returns no witness in the chosen mode. Write U for
the union of the miss events of all cases in S on the same oracle.

`WhirUnrestricted.sharp` proves that for any measure μ, the supremum
of miss probabilities over finite oracle programs returning cases in S
is exactly μ(U). There is no common query cap. For a nonempty finite S,
`attained` constructs a selector reaching the union. It runs cases in
order and stops at the first miss. Its test uses only the observed log
and the verifier result. Recovery uses classical choice, so this is an
information bound with no guarantee of efficient computation.

For infinite S, each miss has a finite observation log. These logs are
countable even when the cases contain arbitrary functions. Finite groups
of logs approximate the measure of U from below. Any strict violation
of a proposed uniform bound therefore has a finite selector witness.
By `unrestricted`, allowing an arbitrary function of the entire oracle
to select the case gives the same uniform bounds.

Under the shared ideal oracle, `WhirSelectionDensity.exact_test` gives
a necessary and sufficient condition for a uniform bound of `2^-k`.
For every finite collection T of possible miss logs from S, take the
union of the byte coordinates in those logs. Let d be its size and H
the number of assignments matching at least one of the logs. Check

```text
H × 2^k ≤ 256^d.
```

Each assignment counts once even if several logs match. If a collection
violates the inequality, `violation` gives a selector exceeding the
bound with at most `|T| × 2^47` observations before final verification.
The test does not establish this inequality at k = 80 for all inputs.
It can be expensive even for small collections, and membership in the
set of possible miss logs itself uses the recovery predicate.

### Adaptive choices that retain the 80-bit bound

For a guarded case with command budget q and n ledger equations,
`WhirGuardPrice.weighted` uses the smaller range
`q ≤ 2^41` and `q × n ≤ 2^134`. The second inequality holds throughout
that range for an unsigned 64-bit equation count. These are conditions
for a tighter proof. The verifier still uses its original parameter
checks. Each unit below represents a probability of `2^-92`.

| Grinding bits | Units per case | Fixed-case upper bound | Cases fitting 4096 units |
| --- | ---: | ---: | ---: |
| 17 | 355 | 2^-83 | 11 |
| 18 | 227 | 2^-84 | 18 |

`WhirAnchorLoss.guarded_empty` proves that the guarded execution
cannot accept with missing branch, stage or anchor evidence. This
removes the reserve for that event. The other stage costs are at most
`83 × 2^-93 + 2^-(67+g)` for g grinding bits. The opening checks and
their associated costs add at most `115 × 2^-93`. Adding these before
rounding gives the weights in the table.

For a fixed pool of cases in this range, `WhirCompactSelection.mixed`
checks whether `355 × N17 + 227 × N18 ≤ 4096`, where each N counts
cases at that grinding setting. Under this condition, `adaptive`
retains **`2^-80`** even when both the choice from the pool and the
witness mode depend on the entire oracle. No independence, selector
query bound or disjointness of the failure logs is required.
`density` proves the counting inequality above for every finite
collection of miss logs from the pool.

For cases outside the smaller range, `charge` uses all 4096 units
unless the original command or ledger check already forces rejection.
`covered` also applies to an infinite input set if each of its miss
logs implies a joint miss log from the pool. Establishing that coverage
for arbitrary inputs remains open.

### Pricing cases by their command budgets

The four-round query loss in `WhirCausalExtraction` now retains the
command count through the guarded verifier. For a case with budget q
and at most `2^64` ledger equations, `WhirScaledPrice.price` bounds
the loss in units of `2^-138` by

* `3020 × (q + 2) + 7 × 2^28` for PoW17
* `2943 × (q + 2) + 7 × 2^28` for PoW18

The four rounds contribute 154 or 77 to the coefficient, respectively.
The remaining 2866 covers other stage and opening costs. The fixed
term allows for costs independent of q. The verifier's command limit
remains `2^46`.

`WhirScaledSelection.fee` takes the smaller of this bound and the
previous charge multiplied by `2^46` to convert units. For larger
ledgers it keeps the converted charge. The theorem `previous` proves
that every pool passing the old test passes the new one. Sum the fees
over distinct cases and check that the total is at most `2^58`.
This gives the same `2^-80` bound for adaptive selection.

For a common upper bound on q and at most `2^64` equations per case,
`WhirScaledPool.counts` verifies these sufficient pool sizes. The mixed
column allows either difficulty for each case.

| Commands per case | Mixed | PoW18 only |
| ---: | ---: | ---: |
| 2^32 | 22,218 | 22,799 |
| 2^36 | 1,388 | 1,425 |
| 2^40 | 86 | 89 |
| 2^41 | 43 | 44 |
| 2^42 | 21 | 22 |
| 2^43 | 10 | 11 |
| 2^44 | 5 | 5 |
| 2^45 | 2 | 2 |
| 2^46 | 1 | 1 |

These counts use the whole allowance for the pool. Reserving a share
for late nonce winners changes the calculation below.

### Choosing a different pool after each selector history

`WhirAdaptivePool` removes the fixed-pool requirement when the selector
discloses limited information about verification. It permits an oracle
machine with unbounded retries and any number of possible pools. The
selector sees a fixed function of each response byte, which can vary
by coordinate. It returns a finite pool and assigns each member an
allowance. The allowances must sum to at most 4096 units on that path.
The final choice within the pool and the witness mode can then use
the entire oracle.

`WhirDisclosure.admits` uses the actual selector log and the completed
joint verification log. For each distinct coordinate i they share, let
F(i) count how many of the 256 byte values yield the selector's observed
answer. Let m be the number of these coordinates. The test is

```text
case charge × 256^m ≤ case allowance × product of F(i).
```

Hash bytes and stream bytes at the same position share one coordinate.
The test needs no recovery predicate. For a selector that sees only low
bits, each shared bit doubles the required allowance. Unshared bytes
are free. For example, if one case receives all 4096 units and meets
the smaller command and ledger bounds, `WhirLiveSelector.single_risk`
allows three shared bits at 17 grinding bits or four at 18.

Under the shared ideal oracle, `lifetime` bounds the probability of
any certification failure passing the test by the probability the
selector finishes times `2^-80`. The same event covers all stopping
times and both witness modes. For unmodified verification, `tail`
adds the probability of an accepted pool member exceeding its allowance.
This extra term can be large for selectors that see many full bytes.

`WhirLiveSelector.replay` proves that applying the byte function to
selector continuations gives the same result as running on the
transformed oracle. It preserves the request count and footprint of
that run. Verification uses the original oracle. For an independent
analysis of an existing input selection rule, `comparison` adds the
probability of an accepted choice missing from the returned pool or
failing the disclosure test, including when the selector never returns.
These statements concern Lean programs. They do not establish the
disclosure limit for the deployed verifier.

### Which shared bytes can affect selection

`WhirSelectionBias` groups the selector paths by candidate failed
verification log V. Write A(V) for the event that the selector picks
a case whose failed logs include V. This event depends on the choice
alone. The actual verifier may produce some other log. Let C(V) be
the set of oracles agreeing with V, and let E be acceptance without a
recovered witness for the chosen case.

`mass` proves the following identity for any measure μ, summing
over distinct candidate logs from all reachable choices.

```text
μ(E) = Σ_V μ(A(V) ∩ C(V)).
```

For any nonnegative ρ, `transfer` bounds this by

```text
μ(universe) × ρ × 2^-80
  + Σ_V max(0, μ(A(V) ∩ C(V)) − μ(A(V)) × ρ × ideal(C(V))).
```

`sharper` proves this excess is at most the earlier sum over pairs
of logs. Grouping allows offsets between paths selecting cases that
can fail on the same V.

For the ideal law P, let F(V,w) replace exactly the coordinates
recorded in V by their recorded values in oracle w. All other answers
remain as in w. `exact_risk` gives

```text
P(E) = Σ_V P(C(V)) × P({w | F(V,w) ∈ A(V)}).
```

* `balanced` preserves the 80-bit bound if forcing each V does not
  increase the probability of A(V). The choice can still change.
* `gains` adds to the 80-bit bound only the sum, weighted by P(C(V)),
  of the probabilities that forcing V moves w from outside A(V)
  into A(V).
* `influential` counts a coordinate of V only if setting that single
  byte to its recorded value can move some oracle into A(V) from
  outside. `prune` proves all other replacements can be omitted
  when bounding the probability of entering A(V). If each selector
  path choosing a case with V among its failed logs reads at most k
  distinct influential coordinates for V, `risk` gives
  `256^k × 2^-80`. This test covers all such selector paths,
  including ones whose other replies conflict with V. `stable`
  gives the 80-bit bound when no byte can cause such a change.

For example, arbitrary extra oracle probes after selection can
read the whole verifier log. If their results are discarded,
`discard` proves pointwise equality of the failure events, even
for nonideal oracles. More generally, `refine_failure` allows a
later adaptive phase to change the chosen case if every actual
failed log of that refinement also belongs to the earlier case's
failed logs. `covered_iff` makes this a pointwise implication.

These are sufficient conditions and quantitative bounds for the
Lean program. They do not establish the conditions for an arbitrary
prover or provide an efficient test for membership in A(V).

### Accounting for partial use of shared bytes

A selector may read a whole digest but use only one bit to choose
the case. `WhirSelectionBits` bounds the loss using the number of
alternative values of each byte that preserve the selection event.

For a candidate failed verification log V, let A(V) again mean that
the selector chooses a case whose failed logs include V. At coordinate
c of V, count a byte value as an alternative if replacing the recorded
byte by that value preserves A(V) for every setting of all the other
coordinates. Write m(V,c) for this count. The recorded byte itself
always qualifies. `preserve` proves that these replacements can be
made together. A selector can change its next query after seeing a
replacement.

For each selector log L that selects a case with V in its failed
logs, let S be the intersection of their distinct byte coordinates.
Only selector paths whose replies on S are all alternatives need
to pass the following test. For a common allowance k, `risk` proves
an ideal failure bound of `2^k × 2^-80` if every such pair satisfies

```text
256^|S| ≤ 2^k × ∏_{c ∈ S} m(V,c).
```

This integer comparison combines fractional costs before rounding.
For example, 256 alternatives cost zero bits, 128 cost one bit,
and one alternative costs eight bits. A coordinate that matters
only through its low b bits has at least `2^(8-b)` alternatives for
`0 ≤ b ≤ 8`, by an explicit injection into the residue class.

`WhirSelectorView.restrict` gives a Lean selector whose continuations
receive the chosen number of low bits at each coordinate. The raw
observations retain all bytes. Hash positions use the same width
as the corresponding stream positions. `result` proves that the
selected case equals the original program's choice on the projected
oracle. Verification itself still uses the full oracle.

`comparison` also allows the projection to be used only in the proof
if it preserves all candidate failed logs of the original choice.
Equality of the chosen case suffices. The regression example in
`HasteBootsWhirRoundsAudit` reads the same 64 bytes by hash and
stream, then selects either of two arbitrary cases by the low bit
of the first byte. The original selector has ideal failure probability
at most `2^-79`. This example does not imply that a selector using
both cases always incurs a loss, or that an unrestricted prover uses
only one bit.

### Averaging adaptive selection over rare paths

`WhirSelectionProfile` allows a fixed function at each byte coordinate
to control what the selector sees. Examples include the full byte,
a threshold decision and a low-bit projection. The verifier uses the
original oracle throughout. For a visible selector log L, its branch
contains the response functions that produce L after this mapping.
The branch probability p(L) is the product, over distinct observed
coordinates, of the fraction of byte values giving the recorded
answer. Repeated reads of a coordinate use the same mapping.

A failed verification log V is compatible with L if its bytes give
the recorded answers after mapping at every shared coordinate. For
compatible pairs, `joint` proves that the ideal joint probability is
the ideal mass of V times the product for L over coordinates outside
V. Incompatible pairs have zero mass. Let d(L) be the largest such
remaining product over compatible failed logs for the chosen case,
with zero for an empty set. Then `risk` proves

```text
P(acceptance without recovery) ≤ Σ_L min(p(L), d(L) × 2^-80).
```

This applies to the original selector by taking the identity mapping.
It requires no common disclosure limit. The bound can still be large.
For other oracle measures, `transfer` caps each contribution by the
actual branch mass and charges excess only on compatible failed pairs.
The comparison multiplier can differ by branch.

For low-bit projections, `bit_average` allows d(L) to be replaced by
p(L) times `2^k(L)`, where k(L) is the largest number of retained
shared bits over compatible failed logs. `original_tail` avoids
searching those logs. For any chosen threshold k, it bounds the
original selector's loss by `2^k × 2^-80` plus the probability of
the union of two events.

* The projected selector reads more than k retained bits at distinct
  coordinates.
* The projected and original selectors choose different verifier
  cases on the same underlying response function.

A simpler exception rule, `override_bound`, permits an arbitrary
adaptive program when a fixed n-byte stream segment matches a fixed
target. The extra loss is at most `256^(-n)`, even if the fallback
or the exceptional program reads the segment again. The regression
in `HasteBootsWhirRoundsAudit` proves a bound of `2^-79` for a fixed
fallback case and a ten-byte match. This estimate requires a public
input, offset and target fixed before sampling.

### Charging adaptive search on the shared oracle

`WhirAdaptiveSearch.risk` allows the selector to read the oracle
before choosing which tests to run. A test specifies a finite set of
coordinates and the allowed byte values at each one. Consider all
tests that can be chosen on any reachable path. On each actual path,
charge each such test once if the selector reads any of its coordinates
or chooses it at the end. The probability that any chosen test passes
is at most the expected sum of the charged tests' unconditional
probabilities.

The key step in `charge_mass` is to fix one test. On paths where it
is uncharged, the trace fixes only bytes outside the test. Its joint
mass there factors exactly. Subtracting those paths from the whole
sample space gives the same factorization summed over charged paths.
Individual charged paths can be highly correlated with the test.

For guarded verification, `guarded` charges the chosen instance's
failed traces at most `2^-80` in total. The additional term is the
expected sum of the masses of reachable failed traces touched by
the selector and absent from the chosen instance's failed traces.
`no_extra` keeps the original bound whenever every touched reachable
failed trace belongs to the chosen instance.

`WhirAdaptiveInputs` specializes this result to stream reads and
digest queries, which expose the same first 64 bytes at a given input.
Let q bound the number of distinct inputs with nonempty responses
on each path, including the final candidate even if previously unread.
A selector log of length at most m gives q = m + 1.

* `calibrated` bounds the probability of returning an input passing
  the 18-bit or 17-bit proof-of-work predicate by `q / 2^18` or
  `q / 2^17`, respectively. This includes choosing an encoded seed
  and nonce from earlier replies. These are search bounds in the
  shared random oracle model, separate from the guarded failure bound.
* `override_bound` permits a different prescribed offset and n-byte
  target for each input. Searching for the input adds at most
  `q × 256^(-n)` to the fallback program's risk. For example, with
  256 candidate inputs, eleven bytes keep this term at most `2^-80`.
* `adaptive_match` also permits choosing the offset and target from
  replies. Here q must count distinct charged triples of input, offset
  and target. Counting only inputs would fail when the selector copies
  a reply into its target, which guarantees a match.

### Search bounds without a supplied trial budget

For a finite selector, `WhirSearchSurvival` computes two quantities
from its reachable paths. Let C(L) count the charged tests on path L,
M be the maximum C(L), and A be the sum of C(L) times the probability
of path L. The counts include the selected test even if the selector
never read it. Multiple reads of one test count once. A test is charged
only if it can be nominated on some reachable path.

If every test has probability at most r, `expected` bounds success by
A × r even for overlapping tests. If the coordinate sets of distinct
tests are disjoint and each test has probability r < 1, `automatic`
bounds success by the smaller of A × r and `1 - (1-r)^M`. Both A and
M are defined from the program. Evaluating them by enumerating every
possible reply can be impractical.

The proof allows early stopping. Write D(L) for the event of taking
path L and failing every test charged on that path. The exact identity
proved by `WhirSearchSurvival.identity` is

```
sum over L of Pr[D(L)] / (1-r)^C(L) = 1.
```

To see why, consider failure of all N reachable tests. On each path
the N - C(L) uncharged tests use bytes outside both the observations
and the charged tests. Their failure contributes an independent factor
of `(1-r)^(N-C(L))` to Pr[D(L)]. Summing and dividing by `(1-r)^N`
gives the identity. This argument avoids conditioning on a fixed
stopping time.

For WHIR, `WhirSearchWork.geometric` gives `1 - (1 - 2^(-b))^q`
when a cap q is available for b = 17 or 18. Without a supplied cap,
`work` proves that A is at least the success probability times
`2^b`. The rounds audit checks that a selector passing the 18-bit
predicate at least half the time charges at least 131,072 distinct
candidates on average. The unit is a candidate, including any final
guess. This result does not estimate CPU cycles or hardware cost.
`finite_search` also proves success has probability strictly less
than one for every finite program. An unbounded retry loop needs a
separate termination argument.

For byte-match overrides with a positive length n and one prescribed
offset and target per input, `WhirSearchWork.override_bound` uses the
same minimum with `r = 256^(-n)` for the risk added to the fallback.
The disjointness argument does not extend to arbitrary overlapping
targets on a single input. The expected bound remains available there.

### Unbounded selectors and grinding retries

`WhirLifetimeSearch` extends the search bound to causal machines
that can run forever. A suspended machine has no final candidate. It
still pays for observed coordinates of reachable tests. A completed
machine retains its answer and observations at every larger prefix.
As the prefix grows, more tests can become reachable, so previously
observed bytes can count towards tests first nominated at a later
depth. The charged sets on each tape increase by inclusion.

The lifetime success event is the union of completed successes over
all finite prefixes. Its probability is bounded by the expected
supremum of the summed test probabilities on each tape. For tests of
probability at most r the bound simplifies to r times the expected
lifetime number of charged tests. `mean` identifies this expectation
with the supremum of the finite prefix expectations. These statements
include nonterminating executions and require no retry limit.
`WhirPowRetries.work_lower` thus gives the same expected candidate
lower bound for a possibly unbounded miner that returns a passing
input with probability p, namely p times `2^b`.

`WhirLifetimeGuard.guarded` bounds the probability of returning an
uncertified guarded WHIR instance by `2^-80` if, almost surely, each
prefix's charged failure traces fit within one guarded case's
residual set. The covering case may vary with the path and prefix.
`after_return` supplies this cover from the final selected case when
all reachable alternative failures touched by its selector trace
already belong to that case. A proof using only completed traces must
also cover divergent runs or establish that they have probability zero.

### Full oracle replies and replayed choices

`WhirForcedSelection` sharpens the touched-log bound without filtering
the replies delivered to the selector. Start from one shared background
tape w. For each candidate failure log r, replace only the coordinates
of r by their recorded bytes and rerun selection. Keep r if this replay
returns a case for which r is a failure log. Add the ideal probabilities
of the kept logs, counting each log once.

`WhirForcedLifetime.exact_joint` proves that the expected supremum of
this sum over finite prefixes **equals** the probability that selection
ever returns a case with a joint recovery miss. The proof uses the same
background tape for all replays. It requires neither independent trials
nor termination. `sharper` bounds the sum on each tape by the earlier
charge for all touched or nominated logs. The exact formula involves
the recovery predicate.

`WhirReplayPool` provides an upper bound using accepting logs alone.
At each prefix include a case if imposing any one of its accepting
joint logs makes the selector return that case. Equivalently, `by_logs`
matches an ordinary selector log returning that case with an accepting
joint verifier log. They must agree on shared coordinates, and the
background tape must match the selector elsewhere. This is an analysis
procedure with no claim of efficient enumeration.

Charge each included case once at the rates in `WhirCompactSelection`.
The pool grows by inclusion as the selector runs. `risk` retains
`2^-80` for both witness modes if the expected lifetime sum of charges
is at most 4096. Individual tapes may exceed this limit. The total
number of globally reachable cases and the number of shared bytes can
both be unbounded. In particular, `stable` proves the bound if imposing
an accepting log of a case never makes the selector newly return that
case at the same prefix. For other selectors the expected charge still
needs to be bounded.

### Charging the inputs a selector actually reads

`WhirInputSwitch.locate` connects the replay pool to an ordinary
selector run. Consider an alternate case selected after imposing one
of its accepting verifier logs. Restore the selector's original replies
one input at a time, in the order the actual run read them. Once all
observed bytes have been restored, the selector follows the actual path.
At some step it must stop returning the alternate case. That step
identifies a byte shared by both logs on which the replies differ.

`WhirSwitchLogs.exact_test` checks this change using the actual log,
one accepting verifier log and two possible selector logs for the runs
immediately before and after restoring the input. The test is finite
at each prefix. Enumerating these logs may be expensive.

`WhirSwitchWork` charges the actual case if the selector has returned
and sums the charges of the alternate cases for each distinct input.
Hash and stream reads of the same input count once. Empty replies do
not count. An alternate case can contribute under several inputs, so
this sum can exceed the replay pool's charge. The theorem `risk`
retains the 80-bit bound if the average bill at every prefix is at most
4096 units. The bill itself need not increase with prefix length.

For a simpler work bound, let B bound the returned case's charge and
D bound the sum of alternate charges at any one input on any reachable
selector path. Let R count distinct inputs with nonempty replies over
the run's lifetime. The theorem `work` gives

```text
2^92 × Pr[selector returns a case lacking either certificate] ≤ B + D × E[R].
```

If every reachable case satisfies the smaller command and ledger
bounds and uses the same grinding setting, let d bound the number of
alternates per input. Then `compact` retains the 80-bit bound for
`d × E[R] ≤ 10` with 17 grinding bits or `d × E[R] ≤ 17` with 18.
There is no per-run input cap. The degree d still needs justification
for the selector. Counting distinct inputs alone does not limit how
many cases can depend on one response.

### Deriving the influence bound from allowed cases

`WhirInputIncidence.work` derives B and D from any fixed finite set
of allowed cases. B is the largest individual charge. For each input
x, sum the charges of cases with at least one accepting joint verifier
log that reads a byte of x. Count a case once per input, regardless
of repeated reads or how many accepting logs use it. D is the largest
of these sums. Hashes use the corresponding stream coordinates.
`risk` retains the 80-bit guarantee when `B + D × E[R] ≤ 4096`.
This test needs the allowed cases and an expected read bound. It
requires no separate assumption about the number of alternatives.

The per-input calculation has a converse for bounds below
`255 × 227` units, which includes the entire 4096-unit allowance.
`WhirInputIncidence.sharp` proves that a proposed cap in this range
holds for **every selector** on the domain exactly when D is at most
that cap. For an unweighted degree below 255, `exact_degree` gives
the analogous test by counting cases. These tests extend to infinite
domains by checking every finite subset. A particular selector may
have much lower costs.

For the general degree test, fix one input and a background reply.
Count the cases with an accepting log that disagrees with that reply
at some byte of the input. `WhirInputDegree.computed` takes the maximum
over inputs and finite reply assignments. `WhirSharpDegree.optimal`
shows that this is the least uniform degree. For the smaller caps
above, one can skip the reply search. A violating group can be reduced
to at most 255 cases of positive charge. Choose one read byte per case.
At least one of the 256 byte values is absent from this list, so a
constant reply conflicts with every case in the group.

`WhirDegreeWitness` shows why counting input names cannot improve this
uniform cap. For a nonempty finite group with conflicting logs, the
selector reads one input far enough to include all relevant positions.
On a different reply it reads a suffix of the same input beyond those
positions to choose a case. At the two-command prefix every case in
the group can appear as an alternative to the same observed path.
The selector finishes within three commands on every tape, but a single
command may request many bytes. This proves tightness of the switch
count. It establishes neither a high failure probability nor a lower
bound on physical hash work. Enumerating accepting logs can be costly.

### Computing the budget from selector logs

For a selector with a known completion bound `q`, enumerate its
realizable logs at that prefix. Weight each log by the ROM probability
of its observed byte assignments. Two useful quantities follow.

* Weighting the number of distinct input names gives the exact expected
  read count (`WhirReadExpectation.stable`). For unbounded selectors,
  `exact_reads` takes the supremum of the prefix averages. This includes
  reads on paths that never return.
* For each log, take the union of its selected case, if any, and all
  reachable alternatives from the input switch test. Sum the charges
  of the distinct cases in this union, then average over logs.
  `WhirCaseUnion.finite_risk` gives the uncertified-event bound
  `1 / 2^80` if this average is at most 4096. Without a completion
  bound, `WhirCaseUnion.risk` requires that inequality at every prefix.
  Both tests derive reachable cases from the selector.

For example, if two input names can both switch to the same alternative
of charge 227, its contribution to that log drops from 454 to 227.
`no_increase` proves the new cost is at most the old bill on every log.
The average cost bounds risk and need not equal the actual failure rate.

There is also a shortcut for a finite allowed case set. Suppose every
returned case has some accepting verifier log using an input that the
selector read on that path. Suspended paths satisfy the condition
automatically. The returned case is already in the union of incident
cases. Then `WhirCaseUnion.read_risk` only needs the expected distinct
read count times the peak incident charge to be at most 4096. Without
this overlap, retain the output allowance or use the case union directly.
These are mathematical tests on the Lean selector. Enumerating all
prefix logs and switch witnesses may be impractical.

### Checking certification risk without a completion deadline

`WhirCertificateEvent.wrappers` identifies the joint recovery failure
event exactly. A world is in that event if and only if at least one
wrapper fails to certify. This concerns the Lean certificate definition.
A missed certificate alone does not establish acceptance of a false claim.

Fix any selector prefix length `q`. Let `L(q)` count the probability
of returning a case by that prefix and failing certification, and let
`R(q)` be the probability of still running. Both are finite sums.

* For each completed selector log, pair it with every residual log of
  the returned case in joint mode. Discard pairs that assign different
  values to a shared byte. For every remaining pair add `256^(-k)` to
  `L(q)`, with `k` the number of distinct coordinates across both logs.
* For each unfinished selector log add `256^(-k)` to `R(q)`, counting
  only coordinates in that log.

`WhirCertificateInterval.interval` puts lifetime uncertified acceptance
probability between `L(q)` and `L(q) + R(q)`. For a target such as
`2^(-80)`, an upper endpoint at or below the target suffices. A lower
endpoint above it disproves the bound. Otherwise the prefix alone is
inconclusive. These sums can require many logs and access to the
residual predicate, which the earlier charge test avoids.

The supremum of the lower endpoints equals the true probability, even
if the selector can diverge. The upper endpoints decrease to that
probability plus the probability of never returning a case
(`WhirCertificateLimit.limit`). Thus with almost sure termination
and a strict gap from the target, some finite prefix settles the test.
At equality, a finite prefix need not suffice.

### Excluding paths that loop forever

The selector runs deterministically on a fixed shared oracle tape.
If it reaches the same suspended state twice, resuming from either visit
gives the same future outputs. Any first return after the second visit
would therefore have occurred earlier. Such paths can never return
a case and contribute zero to lifetime uncertified acceptance.

For each unfinished log at prefix length `q`, replay prefixes 0 through
`q` on its canonical tape. Every tape realizing the log gives the same
sequence of states (`WhirOpenLogs.replay`). Keep only logs with no
repeated state. Let `W(q)` be the sum of their probabilities. Then

* `WhirOpenLogs.bound` replaces `R(q)` above with `W(q) ≤ R(q)`.
* `WhirPrefixCharge.calibrated` proves the same `2^(-80)` target if
  the case union average at `q` plus `2^92 * W(q)` is at most 4096.
  This test avoids enumerating residual recovery failures.
* If the selector has `N` possible states, a still-running path at
  `q = N` has visited `N + 1` suspended states including the initial
  state. Some state repeats. Hence `L(N)` is exact
  (`WhirOpenPath.finite_exact`). The same conclusion holds earlier
  whenever the retained log set is empty (`WhirOpenLogs.exact`).

For an infinite state space, the upper endpoints decrease to the true
risk plus the probability of running forever without repeating a state
(`WhirOpenLimit.limit`). It suffices for almost every run to visit only
finitely many distinct states, with no common bound, for the limiting gap
to be zero. State equality here includes every field used by the selector,
including any retry counter. The cutoff concerns analysis of the Lean
machine and gives no runtime bound for a looping execution.

### Deterministic grinding schedules

For a deterministic sequence of inputs, `WhirPowRetries.scan` issues
one digest request per trial and stops at the first passing input.
If the first q requests contain D distinct inputs, the exact chance
of still waiting is `(1 - 2^(-b))^D`. The expected number of requests
is the sum of these probabilities over q starting at zero.

* Infinitely many distinct inputs suffice for almost-sure completion.
  An injective schedule uses exactly `2^b` requests in expectation.
* For a fixed seed, cycling through the 64-bit nonce space leaves
  probability `(1 - 2^(-b))^(2^64)` of never returning. This is
  positive and at most `2^-128`. On those tapes further cycles
  repeat the same failed requests. The expected number of requests
  for indefinite cycling is therefore infinite.
* Checking the first `128 × 2^b` nonces suffices to bound exhaustion
  by `2^-128` for one fixed seed. A union bound over all `256^32`
  seed strings extends the guarantee to a seed chosen after arbitrary
  probes of the same tape by increasing the factor to 384.
  `witness` proves that outside one exceptional set of mass at most
  `2^-128`, every 32-byte seed has a passing nonce below the
  corresponding exclusive limit.

| Grinding bits | Fixed seed | All 32-byte seeds |
| --- | ---: | ---: |
| 17 | 16,777,216 | 50,331,648 |
| 18 | 33,554,432 | 100,663,296 |

These are sufficient ranges in the shared random oracle model.
The witness applies to any order covering the range. The precise
request counts above describe the sequential Lean machine. They
exclude parallel scheduling, speculative requests and wall time.
The Rust implementation and its retry behavior are unchanged.

### Selecting a case by the first passing nonce

Fix a seed before sampling the oracle tape and fix a function assigning
a WHIR case to each attempt index. `WhirNonceSelector.step` returns the
case at the first passing digest. After one full 64-bit cycle, even a
selector with an unbounded retry counter cannot return a new answer.
Every later digest has already failed on that tape. The lifetime
probability of uncertified acceptance equals the exact first-cycle
prefix probability (`WhirNonceSelector.cycle_exact`).

There is a shorter sufficient check for the `2^(-80)` target.
`WhirNonceWindow.risk` needs the following conditions only for indices
below `62 × 2^b`, where `b` is the grinding difficulty. This covers
8,126,464 indices at 17 bits or 16,252,928 at 18 bits.

1. The cases in this range are compact and share a verifier PoW mode.
2. For every accepting joint verifier log of the case at index `i`,
   either the log leaves all three tested bytes of attempt `i` untouched
   or it fixes at least one of them to a failing value. Thus replaying
   the log cannot create a passing result at `i`.
3. Count earlier indices where that log fixes at least one tested byte
   to a failing value. Allow at most 17 in verifier PoW18 mode or 10
   in PoW17 mode. `WhirNonceBill.exact` recovers this set by decoding
   observed input names and rechecking the candidate indices against
   the actual nonce tests. No scan of the preceding indices is required.

To see why this works, consider the latest winner among replays on
one tape. Every earlier replay winner already passed on the original
tape. The latest winner's log must invalidate every such earlier hit.
Including the latest winner costs at most `18 × 227 = 4086` units or
`11 × 355 = 3905` units. A first hit beyond the checked range costs
at most `(1000 / 2718)^62` in probability. Lean verifies that adding
this to `4086 / 2^92` stays within the target.

The range is an analysis bound. The selector may continue indefinitely,
and cases beyond the range need no checks. This result does not cover
adaptive seed selection or establish the log conditions for a particular
verifier. In particular, a log that records the winning digest with
passing bytes can violate condition 2. The exact first-cycle identity
still holds in that situation.

### When the verifier reads the winning digest

For the same fixed seed and index-to-case function, two further tests
allow unrestricted overlap with verifier reads. They apply to 17-bit
and 18-bit grinding. Neither requires a compact case or a cap on the
number of earlier attempts touched.

On a realizable verifier log `r`, let `p(j,r)` be the probability that
attempt `j` passes given the bytes in that log. A recorded byte that
fails its test makes this zero. Otherwise multiply the allowed fractions
of the unread test bytes. A fully recorded passing digest gives one.
For example, if only the first two tested bytes are recorded and both
are zero, the chance of passing at 18 bits is `64 / 256`.

Before wraparound, distinct nonce inputs use disjoint coordinates.
`WhirNoncePosterior.exact` therefore gives the conditional probability
that attempt `i` wins as

```text
score(i,r) = p(i,r) × product over j < i of (1 - p(j,r))
```

`WhirNonceSparse.exact` groups all untouched earlier attempts into one
power of the usual miss probability. The remaining indices can be
recovered from observed input names. This avoids enumerating all
earlier digests for each log.

**Exact test.** For each index below the cutoff, sum `score(i,r)`
times the log probability over joint residual logs of its case.
`WhirNonceRisk.interval` bounds the remaining uncertainty by the
probability of still waiting at that cutoff. For a full cycle,
`WhirNonceRisk.exact` gives equality with lifetime uncertified acceptance.
The residual predicate may be expensive to evaluate.

**Accepting-log test.** Group indices that select the same case.
For each accepting log of that case, let `P(r)` be the sum of its
scores at those indices. With a threshold `t`, the case contributes at most

```text
t × charge(case) / 2^92 + sum over accepting logs r of
    max(P(r) - t, 0) × probability(r)
```

`WhirNonceBudget.optimal` proves it suffices to minimize this expression
over zero and the observed values of `P(r)`. The minimum never exceeds
the original case charge divided by `2^92`. Sum the minima over distinct
cases. For a partial cycle, add the probability of still waiting.
`risk` and `cycle_risk` prove the target when the resulting bound is at
most `2^(-80)`. The minimization is optimal for this expression only.
These Lean results do not establish that a particular case assignment
meets the numerical target or that enumerating its logs is practical.

### Adaptive seeds and the Lean nonce miner

`WhirAdaptiveNonce` allows a finite oracle program to choose the seed,
17-bit or 18-bit difficulty, and nonce-to-case assignment after probing
the same tape. The assignment is fixed by the preparation result before
the scan. In the framed version, the preparation log includes the
32-byte WHIR seed challenge on the chosen transcript. Even a probe of
a future nonce input is allowed.

For each preparation log and candidate verifier log, check agreement
on shared bytes. Conflicting pairs contribute zero. For compatible
pairs, compute the first-hit score above on the concatenated log.
Multiply by the probability of the combined byte assignments, counting
each coordinate once. Summing over preparation logs, winning indices
and joint residual logs gives the exact failure probability through
the cutoff (`WhirNonceJoin.branch` and `WhirAdaptiveNonce.interval`).

For a shorter analysis of an unbounded scan, add the probability of
a later first hit. On each preparation log, subtract the probability
of exhausting all `2^64` nonces from the probability of exhausting
the checked prefix. Both probabilities include the mass of that log.
`WhirNonceSurvival.exact` justifies this subtraction. Tapes with no
winner contribute zero. The cutoff can depend on the preparation log.

The accepting-log alternative, `WhirAdaptiveNonceBudget`, groups every
way of returning the same case across seed histories. It divides the
joint probability of selecting the case and realizing a verifier log
by the probability of that verifier log. The finite threshold search
then uses these conditional probabilities and the command-sensitive
fee. For every threshold, `previous_curve` bounds the optimized cost by
the old formula evaluated at that threshold. Repeated selection across
seed histories still incurs only one optimized contribution per case.

`WhirMinedCase` connects these tests to `WhirGroundQueries.mine`.

* For a retry cap determined by the preparation log and clipped to one
  nonce cycle, `prefix_exact` gives the exact risk. `prefix_risk` needs
  only the accepting-log budget through the cap to be at most `2^(-80)`.
* For arbitrary retry limits, `risk` suffices if the accepting-log
  budget through `240 × 2^b` attempts is at most `4088 / 2^92`.
  These windows cover 31,457,280 attempts at 17 bits and 62,914,560
  at 18 bits. A single exceptional set of probability at most `2^(-89)`
  covers exhaustion across both difficulties and all 32-byte seeds.
  This spends the remaining eight units of the 4096-unit budget.

For a common pool, `WhirScaledMiner.early_risk` avoids evaluating
individual log contributions. It suffices to cover the early windows
with cases whose fees sum to at most `4088 × 2^46`. The remaining
`2^-89` covers all later winners, so their case assignments are
unrestricted. The miner may also stop early.

`WhirScaledMiner.routed` divides this reduced allowance by the
per-case price. At `q = 2^41`, `counts` still gives 43 mixed cases
or 44 PoW18 cases. An arbitrary function of the preparation result,
seed and nonce index selects a slot in the fixed family. The PoW18
restriction applies to cases in that family. The miner may choose
either difficulty. Applying this result to a specific implementation
requires establishing the corresponding assignment and parameter
bounds. The probability here concerns uncertified acceptance by the
Lean model on the shared oracle.

### A local test without a pool-size limit

`WhirNonceInflation.normalized` proves that, for any fixed trace,
the conditional probabilities of selecting the distinct cases sum
to at most one. No winner is possible on some paths. The empty trace
gives the unconditional selection probabilities.

Suppose each accepting trace of case c increases its selection
probability by at most a factor K(c) over the unconditional value.
The theorem `weighted` then needs only `K(c) × fee(c) ≤ 2^58` for
each case. For example, at most `2^41` commands and `2^64` equations
allow a factor of 43 for mixed cases or 44 for PoW18 cases. These
factors bound the increase in probability. There is no limit here
on the number of distinct cases.

`WhirNonceReuse.inflation` derives a factor of `256^k` from a bound
of k shared oracle bytes. For each accepting verifier trace, compare
its coordinates with the union of the preparation trace (including
the seed) and every nonce test through the first winner that selects
that case. Count each shared coordinate once. Skip combinations
that cannot occur on the same tape. The proof uses independence
only for the remaining verifier bytes and allows the preparation
itself to read nonce coordinates.

`WhirMinerReuse.check` calculates k for each case as the integer
base-256 logarithm of `⌊2^58 / max(1, fee(c))⌋`. Lean verifies these
sufficient allowances for either grinding setting and at most
`2^64` ledger equations.

| Maximum commands per case | Shared bytes allowed |
| ---: | ---: |
| 2^38 | 1 |
| 2^30 | 2 |
| 2^22 | 3 |

With zero shared bytes the price always fits. `prefix_risk` uses
the local test through a retry cap computed from the preparation log.
`lifetime` uses it over one nonce cycle and covers arbitrary retry
limits. Both give `2^-80` for uncertified acceptance. The local
condition still needs to be established for the chosen assignment.
When traces share many bytes, the conditional probabilities themselves
or the common pool bound may give a better result.

### Accounting for earlier failures and the winning nonce

A verifier may read all three tested bytes of a nonce. For an earlier
attempt, selecting a later winner tells us only that the earlier
attempt failed. For the winner, the pass probability depends on the
grinding difficulty. Charging all shared bytes can overestimate both
effects.

`WhirDiscountMiner.allowed` lets each compatible branch use any of
three selection multipliers. Each must fit within
`⌊2^58 / max(1, fee(c))⌋` when used. Let S be the product of the
conditional failure probabilities of earlier nonce tests touched by
the verifier, given the preparation trace. Lean checks the inequalities
by multiplication, so it never needs to divide by zero.

* The original byte count gives `256^k` for k shared coordinates across
  preparation and all tests through the winner.
* `WhirNonceDiscount.factor` removes the touched earlier tests at cost
  `1/S`. The multiplier is `256^k / S` with k now counting shared
  coordinates in preparation and the winner only.
* `WhirWinnerCost.passing` proves that on a possible winning branch,
  preparation leaves pass probability at least `2^-b` for b grinding
  bits. This gives `256^k × 2^b / S` with k counting only shared
  preparation coordinates.

`WhirNonceDiscount.half` proves `S ≥ 1/2` when the sum of the
conditional pass probabilities of those earlier tests is at most
one half. Tests already ruled out by preparation contribute zero.
If preparation has read none of the remaining tests' coordinates,
up to `2^(b-1)` such tests fit. With this allowance the second rule
permits 0, 1, 2 or 3 shared preparation and winner bytes at command
limits of `2^45`, `2^37`, `2^29` or `2^21`, respectively, with at
most `2^64` equations.

For a simpler sufficient test, `WhirDiscountMiner.check_inputs`
requires disjoint preparation and verifier input keys. For each
preparation trace, check the following bounds on each reachable case
and its accepting verifier traces, again with at most `2^64` equations.
The first column refers to the miner's difficulty. Either case
grinding setting is allowed.

| Mining bits | Maximum commands per case | Maximum distinct nonce tests touched |
| ---: | ---: | ---: |
| 17 | 2^28 | 65,536 |
| 18 | 2^27 | 131,072 |

The count includes the whole nonce cycle for the selected seed,
including any winning test. `WhirNonceSparse.touched` obtains candidate
indices from the observed inputs. There is no need to scan all
`2^64` nonces to calculate this count. `prefix_risk` and `lifetime`
retain the `2^-80` bound under the local test. The table gives
sufficient conditions. Whether a particular assignment satisfies
them remains to be checked.

### A different pool for every nonce index

`WhirIndexMiner.machine` allows the preparation program, miner and
verifier to share all their oracle inputs. At each nonce index i,
fix a family of cases. The family can change completely at the next
index. The preparation result, seed and i may determine any slot in
that family. The preparation result may also determine the transcript,
and the difficulty can depend on the result and the seed. The bound
covers arbitrary retry limits.

For at most n preparation commands before the seed and q commands
per case, set `m = n + 2 + q`. The seed adds two observations.
`WhirVerifierKeys.same` proves that both digest-completion passes
reread keys in the original history. The joint verifier therefore
exposes at most q distinct keys, even when its log is longer.

A combined trace can reveal the winning nonce and at most m distinct
earlier tests. At least `max(0, i - m)` earlier failures remain
unobserved. `WhirNonceEnvelope.point` bounds the first-hit probability
conditional on the trace by `(1 - 2^-18)^max(0, i - m)`. The sum of
these bounds over the nonce cycle is at most `m + 2^18`. Summing over
preparation traces at each index charges the union of that index's
case failures once. Thus `WhirIndexPool.risk` suffices if each pool
has total fee at most `⌊2^58 / (m + 2^18)⌋`.

`WhirIndexMiner.counts` verifies these sufficient family sizes for
either grinding setting and at most `2^64` ledger equations per case.
Each entry applies separately at every index.

| Commands per case | Cases per index with n = 0 | Cases per index with n = 2^20 |
| ---: | ---: | ---: |
| 2^16 | 423 | 100 |
| 2^18 | 205 | 68 |
| 2^19 | 105 | 45 |
| 2^20 | 43 | 24 |
| 2^21 | 14 | 10 |
| 2^22 | 4 | 3 |
| 2^23 | 1 | 1 |

Even one slot permits a distinct case for every 64-bit nonce. The
`2^-80` guarantee concerns uncertified acceptance in the Lean model.
Using it for an implementation requires identifying the families
and establishing the preparation and case bounds. No test of verifier
log overlap or conditional selection probabilities is needed here.

### From mining to registered circuit soundness

`WhirStatement.holds` is a relation on the case, parent and accepted
output. A single tuple of four memories must satisfy the terminal
consistency check, every registered linear equation, the multiplication
gates and the GKR checks for both sides. Each side must also have a
measurement of its registered table that satisfies the lookup identity,
including nonzero denominators. The relation contains no oracle response
function or recovery algorithm.

`WhirStatement.verifier` runs the public guard and the input verifier
with its column checks. `accepted` proves it returns the same accepted
result as the joint witness wrapper. `sound` projects the joint
certificate to the relation above. Thus the additional digest fetches
for joint recovery can be omitted when comparing the distribution
of **false acceptance**. The column checks remain part of the model.

`WhirStatementMiner.machine_ideal` gives probability at most `2^-80`
for a mined, accepted result with no such memories. It uses the
nonce-indexed families above, allows arbitrary retry limits and
requires no separate recovery-success hypothesis. The application below specializes
this result to a particular family of registered equations.

### From registered rows to canonical PBS

`WhirPbsRelation.Registered` describes where to find the equations for
a public Goldilocks PBS claim in the final circuit selected by the
accepted parent. The claim fixes the input, key, parameters and output.
A layout names the accumulator wires and digit sources for each step.
Registration only refers to public rows and gates. It does not require
a hypothesis about what a satisfying assignment computes.

* `WhirRadixRows` allows a linked public literal or a hidden word with
  64 checked bits. For the hidden word the equation
  `(2^32 - 1 - high) * y = low` forces a zero low half when the high
  half is all ones. This excludes every 64-bit representation at or
  above the Goldilocks modulus. Each digit then comes from the canonical
  integer representative.
* `WhirPbsRows` checks the sign on wrapped convolution coefficients,
  decomposition of the negative mask, and the extracted output coordinates.
* `WhirPbsRotation` links each rotation difference to both halves of
  the external product and checks the next accumulator. The public
  initialization and final body bias are included. A layout may retain
  all rounds or omit zero exponents by `WhirPbsRelation.schedule_run`.

Given registration and `WhirStatement.holds`, `WhirPbsRelation.output`
proves equality to `CanonicalPBS.evaluate`. The theorem `relation`
supplies a recomputed trace satisfying `CanonicalPBS.Relation`.
These implications use no oracle law. Under the same eligibility and
routing conditions as the mining theorem, `WhirPbsRelation.machine_ideal`
bounds the probability of accepting **any** registered claim with an
incorrect output by `2^-80`. The claim may depend on the accepted parent.
For other response laws, `machine` inherits the distribution loss below.

For a preexisting circuit, the application must establish registration
for its public claim and accepted parent or reject the claim. A circuit
with no matching layout gives no PBS guarantee.

### Compiling a PBS claim into the Lean verifier

`WhirPbsCase.build` constructs a verifier case from a base case, a
fixed public PBS claim and a choice of wires for each root digest.
The registry selects the compiled template before the parent payloads
are filled. The base case retains its work budget, equation count and
difficulty setting.

* `WhirPbsEmit` links a literal with one equation. A hidden word uses
  65 multiplication gates and 67 linear equations. Each bit uses one
  squaring gate linked to its input. One more gate checks the high
  and low halves, with two linear links. The last equation links the
  packed word to its source.
* `WhirPbsCompiler` generates all rotation and key-switch equations.
  It uses the previous state for each input and the supplied next
  state for each output. It can omit zero rotations.
* `WhirPbsPlacement` writes the equations consecutively after the
  right mask check. The template must have room there. Gate indices
  must be distinct and lie after the last GKR layer. The proof shows
  that the mask, lift, terminal, GKR and multiplicity checks preserve
  these writes. The caller should reserve these slots because the
  compiler replaces their previous contents.

Under these placement conditions, `WhirPbsCase.registered` proves
registration for every parent. `WhirPbsCase.machine_ideal` bounds
the probability of mining a nonce and accepting a wrong output by
`2^-80` under the same base-case eligibility and routing conditions.
The event itself requires only acceptance and a mismatch with the
reference output. `machine` carries over the response-law loss below.

### Honest assignments for the compiled PBS rows

`WhirPbsWord` fills hidden words with the 64 bits of the canonical
representative. For a nonzero high-half gap it supplies the low half
divided by the gap. When the gap is zero the canonical low half is
zero as well, so the same field expression works at the boundary.
It also constructs the gate memory from the masked products, using
the four base-field coordinates of each extension-field value.

`WhirPbsWitness` and `WhirPbsHonest` follow the reference accumulator
through the selected schedule, including the negative-mask key switch.
For each root digest the caller supplies the auxiliary pad memory, cell
locations, gate indices and a choice of hidden or literal sources.
The construction fills the values in these locations. The placement
conditions above still apply. The choice of pads is arbitrary for
these arithmetic results and carries no hiding guarantee.

`WhirPbsAssignment.zero` proves that every reserved equation vanishes
at its installed position for the reference output and any correct
gate memory. With the constructed gate memory, `constructed` proves
the following equivalence for each parent.

* All circuit equations and multiplication checks hold if and only if
  the claimed output equals reference evaluation and all equations
  outside the reserved PBS region hold.

### Preserving the base circuit during PBS compilation

`WhirPbsFrame` proves that every equation outside the reserved rows
and every gate outside the patch retain their original definitions
through all stages of verifier assembly. Gate memory can still change.
`WhirGateFrame` proves that a retained equation keeps its value if
each gate it reads has the same definition, the auxiliary memory is
unchanged and the two gate memories satisfy their respective circuits'
multiplication checks.

`WhirPbsTransfer.Separate` tests this condition on the original
equations. For every term in a retained equation's gate list, divide
its base-field address by four and check that the resulting gate
index is absent from the PBS patch. Bounding all those addresses
below four times the end of the GKR gate region suffices.

With this separation and a valid base assignment using the same
auxiliary pads, `compiled` proves that the constructed circuit
assignment is valid exactly when the output matches reference
evaluation. If the reserved rows originally held zero equations,
`equivalent` also proves the converse for the base circuit. In that
case the compiled assignment is valid exactly when the original
assignment is valid and the output is correct.

These results still require a satisfying base assignment for honest
operation. They do not prove acceptance by the full verifier, fit
for production parameters, correspondence to Rust or decryption
correctness.

### Honest multiplication checks and folded openings

`WhirGateHonest` proves that the constructed gate memory satisfies the
multiplication identity at every Boolean point. Unused slots through
the next power of two contribute zero. The sum of the masked polynomial
on that cube is therefore exactly the initial mask contribution.

`WhirGateMessages` constructs a cubic for each round. In round `i`
the full cube sum repeats each suffix `2^(i+1)` times, so the prover
divides by that factor. The endpoint sum matches the incoming claim,
and evaluating at the new challenge gives the next claim. The theorem
`causal` proves that changing this or later round challenges leaves
the message unchanged. This is an existence construction using
polynomial coefficients in Lean. It gives no runtime estimate.

`WhirGateBalance` fills the dedicated gate blind slot to cancel the
constant coefficient of the linear ledger. The slot lies beyond the
padded gate array, so the adjustment preserves the gate polynomial.
`WhirHonestBatch` encodes the messages and terminal values in quartic
words. The resulting batch satisfies the loop checks for nonzero
`rho` and the terminal consistency equations.

`WhirHonestMatrix` constructs all sixteen entries of the opening
matrix. The two folded diagonals follow from the ledger and terminal
equations. `WhirHonestWire.opened` uses the registered multiplicity
words for the other two diagonals under both group separation
conditions. With the twelve encoded cross terms, the verifier stage
satisfies `WhirAuxBatch.Opened` for every batching challenge.

`WhirHonestStatement.compiled` supplies the gate batch witnessing
`WhirStatement.holds` for the correct PBS output given a valid base
assignment, gate separation, and both lookup branches' group separation
and measurement identities. The statement examines only the batch
field of the output. The next argument connects it to execution.

### Replaying an honest verifier prefix through eta

`WhirHonestLoop.draw` obtains challenges sequentially on the shared
oracle. It fills unknown future coordinates with zeros when choosing
the next frame. Causality ensures that replacing those zeros by the
eventual draws leaves the frame unchanged. For valid messages,
`replay` proves equality of the returned series and the ordered log
of oracle observations, including repetitions.

`WhirHonestGate.generate` first draws the gate evaluation point and
mask scalar, then the cubic challenges. `WhirGateFailure.reason`
characterizes failure exactly. Either a scalar sampler on the actual
path exhausts its fuel or the mask scalar is zero. The profile check
always succeeds for a finished extension request. No assumption about
the distribution of oracle responses enters this argument.

`WhirHonestFork.generate` keeps the supplied parent and the remaining
opening fields of the supplied wire. It fills the multiplicity, gate
and cross words in transcript order. `WhirHonestPrefix.ready_iff`
reduces successful generation through eta to the individual draws,
the nonzero mask scalar, valid group slots, the first path count
and agreement with the four commitment roots. For grouped rows this
agreement uses the hash from the same shared world.

`WhirHonestCompiled.compiled` shows that under these conditions and
the base, separation, lookup and correct-output hypotheses above,
`WhirForkVerifier.verify` returns the generated output with exactly
the generator's log. The opening matrix and `WhirStatement.holds`
both hold for that output. The theorem covers the prefix ending
at eta. It does not construct the remaining opening proof or prove
acceptance by the later verifier stages. It gives no probability
estimate for sampler exhaustion or a zero draw.

### Constructing honest Merkle openings

`WhirHonestSiblings.consume` proves that one verifier level consumes
exactly the missing sibling digests, leaving the rest of the proof
intact. A pair of requested siblings needs no extra digest.
`WhirHonestTree.verified` iterates this argument up to the root for
nonempty, strictly increasing lists of in-range indices at depths up
to 32. The root is computed from the full table independently of the
query list. Agreement with that table at the requested indices suffices.
Correctness uses the same shared hash world on both sides and needs
no collision-resistance hypothesis.

`WhirHonestQueries.exchanged` derives these index conditions from a
successful exchange with positive query count and at most 32 index
bits. Repeated draws are allowed. Sorting and deduplication determine
which blocks to send. This argument works for every returned byte
string and gives no distributional guarantee about a concrete RNG.

`WhirHonestRound.first` constructs the standalone or group-bound
commitments from the descriptors, generates one path per group and
a separate mask path, and proves both preparation and the first
round succeed. It requires a valid group table and descriptor roots
matching the corresponding full row trees. The generated mask root
comes from the full mask table. `WhirHonestRound.extension` proves
round acceptance with the extension tree and its generated opening.

### Generating the sumcheck and checking the final polynomial

`WhirHonestDraw.evaluate` computes the query result from the actual
transcript and nonce. The draw fails exactly when the seed-dependent
proof-of-work check fails. The exchange can also exhaust scalar fuel
at the evaluation point or at gamma. `WhirRoundFailure.first` and
`extension` characterize acceptance with generated openings by these
conditions and the preceding sumcheck checks, following the scalar
requests actually reached.

`WhirHonestExecute.generate` encodes each honest quadratic before
drawing its challenge. For an initially correct weighted claim and
a row size divisible by the full folding factor, `exists_replay`
proves that the verifier accepts the generated messages and preserves
correctness whenever generation avoids scalar exhaustion.

`WhirHonestFinal.verified` reduces the final opening check to nonce
validity, the sampled fold equations and the final weighted sum.
`WhirFinalCode.accepted` constructs the last table and all 64
coefficients from one row. The table is fixed before the terminal
challenge. The exact coset fold identity then proves the comparison
at every index, including every sampled one.

`WhirHonestWeights.rebuilt` derives the 64 verifier weights from
the three actual shifts and the last challenge. Given a correct
claim on the 128-entry row after the third shift, the matching
committed root, a completed terminal scalar draw and a valid final
nonce, `WhirHonestTerminal.continuation` completes the actual
auxiliary verifier program after its three round checks. It installs
the generated terminal polynomial and final proof in the same wire.

`WhirHonestShift.carry` gives a way to establish both an extension
round check and correctness of the next claim. It starts with a
correct claim on the input row, completed honest sumcheck generation,
a successful exchange and the correct out-of-domain evaluation.
It uses the same row for the committed table, sampled responses
and next folded claim. Every draw maps to an authenticated position,
even when repeated. The shift identity holds for every gamma.

### Replaying one generated auxiliary proof from the compiled PBS prefix

`WhirHonestSource` uses the first domain generator's half-order
identity to show that evaluating the four base rows stays in
Goldilocks. It encodes those rows and packs the four coordinates
of each mask evaluation into the verifier's lane order.
`WhirHonestInitial.initial` derives the mixed weighted claim from
the opened matrix and the computed mask claim.
`WhirHonestResponse.sampled` proves that the grouped rows and mask
return the fold of this same mixture at each sampled index.
`WhirHonestFirst.carry` uses that equation to prove the first shift.

`WhirHonestStage.generate` computes each next root from the folded
row before sampling the evaluation point. It then encodes the
evaluation at that point and draws the queries and gamma.
`WhirHonestChain.build` threads the actual replies through all
three shifts and the terminal check. `WhirHonestReplay.generated`
proves acceptance by `WhirContinuation.program` and derives the
first path count from the generated proof.

`WhirHonestMasked.generate` computes the path count from the group
descriptors and fills the mask root and claim before eta. Replacing
the temporary paths with the completed proof preserves the entire
prefix observation log. `WhirHonestCompletion.compiled` gives a
single generated wire, the PBS statement, prefix replay, and
acceptance by the auxiliary program and its unit-returning check.
The parent, group descriptors, representative flags, mask row and
four nonces are inputs. The theorem requires the correct PBS output,
the base and separation conditions, lookup hypotheses and agreement
between the group roots and the encoded rows.

`WhirHonestCompletion.available` characterizes exactly when the
generator returns a result. The prefix needs completed scalar draws,
gate generation (including a nonzero mask scalar), a valid group
layout and matching parent commitments. After eta the remaining
failure cases are scalar exhaustion and nonce rejection on the
reached path. These are deterministic conditions on a shared world.
The theorem supplies no probability or runtime bound for obtaining
valid nonces or completing the samplers. It does not construct the
parent or prove the preceding lookup programs accept.

### Constructing the parent from the registered rows

`WhirHonestHeader.finish` takes the prior transcript and its three
size fields, the auxiliary and multiplicity memories, and an ordered
partition of the four rows. It fills all four parent roots.
`WhirHonestParent.seed` constructs the descriptors and selects the
lower field representatives. The other seed fields are placeholders
that the prover fills during generation.

The auxiliary root selects the registered multiplication gates.
`WhirHonestTemplate.gates` proves that changing the lookup payloads
while keeping this root fixed leaves those gates unchanged. The
constructor first hashes the auxiliary group, then selects the gates
and builds the balanced gate row. This order requires the gate row
to be outside the auxiliary group. The gate row can share a different
group with a multiplicity row.

`WhirHonestLayout.filled` characterizes the one possible layout
failure for these descriptors. Two distinct multi-row groups cannot
use the same tree digest because the verifier would merge their
slots. Standalone keys include the row index. With at most one
multi-row group, no digest separation premise is needed.
`WhirHonestGroups.committed` proves the verifier's table reconstructs
the exact ordering used to hash the blocks.

`WhirFixedAssignment.single` and `one_group` specialize compiled PBS
to auxiliary memory fixed before selecting the root. Wiring can still
depend on that root. Given a correct output, valid base equations,
separation of the compiled slots and the lookup hypotheses, successful
generation and verification are equivalent to the scalar, gate and
nonce conditions on the reached path. `grouped` also covers multiple
multi-row groups with the digest condition above. The general
`WhirHonestHeader.compiled` permits root-dependent auxiliary memory
when its value at the computed root agrees with the committed memory.
These results leave the prior transcript and size fields as inputs.
They do not show that the preceding lookup programs produced them.

`WhirHonestRegistered.single` and `grouped` also construct the
BR and KS multiplicity blind slots before commitment. For each row
the prover writes the four coordinates of the auxiliary pad minus
the multiplicity pad. The capacity condition places these writes
outside the range read by every group sum. As a result the constant
term cancels and both lookup measurements are unchanged.
`WhirHonestMultiplicity.lookups` reduces the remaining lookup
hypotheses to the group equations and measurements on the original
rows, evaluated at the newly constructed parent. It does not assert
that measurements for a different parent carry over.

### Building BR and KS multiplicities from lookup entries

`WhirHonestHistograms.single` and `grouped` construct both multiplicity
memories before computing the parent. Each branch supplies logical
lengths, raw entries, membership of the active entries in their
registered tables and a tail memory. The prover counts each active
cell once, using the first matching index for duplicate entries.
Requests sharing a table contribute to the same histogram. Each
challenge checks one repetition of every matching request, so the
histogram is independent of the repetition count. The prover adds
the auxiliary pad and installs the blind slots as above.

`WhirHonestEntries.checks` derives both group equations and both
measurements at the resulting parent. The compiled equations give
valid top fractions. Decoding the four masked tree values then gives
nonzero leaf denominators and the sum of the leaf ratios. The proof
handles both tuple and affine lookup columns.

The caller still supplies evidence about the earlier stages. For each
branch the physical rows must agree with the logical lengths and active
entries. The transmitted top words must encode the computed tree values
with their pads. The individual row claims and the two deep evaluations
must agree with the source rows and polynomial tails. Individual claims
are a stronger condition than the compressed equality alone. This
theorem gives a sufficient construction for honest inputs and leaves
the earlier transcript generation, base equations, slot separation
and correct PBS output as obligations.

### Generating the lookup frames from source rows

`WhirHonestBranches.single` and `grouped` take a source plan and
explicit polynomial tails for each branch. The plan gives the public
column schema, row pointers, Goldilocks rows and unused multiplicity
memory. Active entries loaded through the pointers must belong to their
registered tables. Agreement with the schema and the pointers at each
registered root then gives the physical entries, including repeated
uses of a root. The same rows and the lookup challenges determine the
four masked GKR top words.

`WhirHonestPayload.values` writes the masked query lanes before gamma.
Direct stages fold the source rows. For a virtual NTT stage the prover
first applies the forward transform to each block. The transpose proof
covers a successfully constructed table with block size dividing the
row of length 2^18. After gamma, `WhirHonestPayload.cross` supplies the
missing cross evaluations. Writes to a shared destination must agree.
Injective destinations satisfy this automatically. The reader recovers
the individual claims from the two frames at their actual byte offsets.

The remaining transcript obligations include agreement with those
frames and the gamma challenge, the generated top words, and the deep
evaluations of the encoded rows with the supplied tails. The theorem
also retains the base equations, slot separation and correct PBS output.
It does not prove that a particular sampling program issued these bytes
or that a commitment binds the supplied tails.

`WhirHonestDeep.criterion` describes the weaker existential tail check
in the public measurement relation. At a zero challenge the answer must
equal the base polynomial at zero. Equal challenges must receive equal
answers. These conditions suffice because a line can interpolate the
residuals at two distinct points. For distinct nonzero challenges this
check alone accepts any two answers. The honest construction evaluates
the specified tails directly. The interpolation argument supplies no
evidence that a polynomial was chosen before the challenges.

### Constructing base validity and separating PBS gates

`WhirHonestArithmetic.single` and `grouped` derive the base assignment
and the separation required by `WhirHonestBranches`. The gate memory is
computed from the installed multiplications and the auxiliary pads.
There is no need to supply a separate gate-memory witness.

`WhirHonestPrefixRows.covered` proves that each installed equation
either reads only gates before the PBS suffix or equals the original
template equation at the same index. Both GKR branches fit in that
prefix. The terminal, lift, mask and multiplicity equations use no
gate memory. The reserved PBS rows also retain their original template
values before compilation.

For a blank template, `WhirHonestBaseCircuit.blank` discharges the
template conditions. For a gate-free template, `linear` additionally
requires its constants to cancel its auxiliary evaluations. For a
custom template, `Template` checks that rows outside the reserved PBS
positions avoid the written PBS gates and that all template equations
vanish on the computed base gate memory. This sufficient condition
also checks template equations later replaced by verifier rows.
The more general `WhirHonestBranches` theorem remains available if
only the assembled equations hold.

The arithmetic construction uses the same source rows for both the
decoded stage frames and the physical lift. It computes the masked
source openings, top sums, products and inverses, child words, cubic
messages and multiplicity claims. For a fixed layer oracle each cubic
message uses only the preceding coordinates. The generated messages
give both endpoints of every layer and the last tree evaluation,
including the case with no inner layers.

The caller must still show that the actual transcript contains the
generated fields at the resulting parent. In particular the stage
frames, source bank, masked words, mask right-hand sides and deep
evaluations must agree. The construction requires nonzero leaf
denominators at **all** cells, including inactive ones. It also retains
source membership, layout and capacity requirements, the correct PBS
output and the draw conditions of the auxiliary prover. It supplies
no probability bound on zero denominators and no complete transcript
sampler.

### Discharging denominator checks with reciprocal retries

`WhirHonestRetryProver.single` and `grouped` use the accepted
reciprocal challenges for both branches. The retry predicate excludes
zero and the negative compression of every entry in the registered
table. Source membership therefore supplies the nonzero denominator
check for every active cell. `sampled` derives the branch condition
from a successful challenge run when each inactive entry belongs to
its table or compresses to zero for every tuple challenge. A list of
zero field elements suffices. For an affine column the offset is part
of the entry, so zero source lanes alone need not suffice.

For arbitrary padding, `WhirHonestPadding.criterion` characterizes
the remaining check exactly for accepted draws. Fix the plan, group
and tuple challenge. Collect the negative compressions of inactive
entries assigned to the group, skipping table entries and zero
compressions. All leaf denominators are nonzero exactly when each
group's reciprocal shift avoids its set. Duplicate values contribute
once. The set size is at most the number of inactive positions in that
group. This is a counting bound. A probability estimate would also
need the distribution of the shift after retries.

### Sampling both stage messages

`WhirHonestStageSampler.generate` writes the masked source rows, draws
gamma, writes the cross frame and draws beta. After drawing the row
coefficients it computes the mask right-hand side and passes it to
the suffix writer. The two final mixing draws follow the suffix.
`exact_run` characterizes success by equality to the constructed message
and verifier replay with exactly the same observation log.

`WhirHonestStagePair.both` samples BR then KS in one world. Its log
is the concatenation of the two stage logs. For fixed plans and world,
`succeeds` holds exactly when neither sampler exhausts its fuel on a
request it reaches. This gives no numerical estimate of failure.
`WhirHonestRoutes.consistent` allows two present routes to reuse a
table row in a stage if their source values and mask offsets agree.
For a shared missing entry the stages must also agree under this
sufficient condition. These checks are independent of the sampled
challenges. Direct consistency of the written words also suffices.

`WhirHonestStageRun` derives the frame boundaries, mask equality and
zero mask residual. `WhirHonestGenerated.single` and `grouped` apply
the result to both compiled branches. Given stage runs and successful
lookup retries in a common truthful log, the caller can drop separate
proofs of the frame and mask equalities and retry acceptance. The
caller still supplies the padding condition, source and layout checks,
bank, arithmetic and deep evaluation fields, template validity, correct
output and the auxiliary draw conditions described above.

A fixed verifier must read gamma and beta at the corresponding prefixes.
`WhirHonestStageReplay.recorded` constructs readers from the observation
log for replay. It does not establish this property for arbitrary fixed
readers. The two final mixing draws do not determine the earlier deep
evaluation points. The compiled theorem still requires matching the
sampled payloads to the registered parent. It does not generate the
entire parent.

For the prelude using `WhirPreludeObserved.guardMode`,
`WhirHonestPrelude.transcript` derives both retry traces from one
successful checked prelude in the common log. The guard links each
branch to the registered job, so the proof uses its actual child
prefix. An arbitrary prelude without this link still needs separate
evidence for the retry draws.

### Recovering the polynomial tails and composing the logs

`WhirHonestCompiledFields.single` and `grouped` take source plans.
The caller no longer supplies polynomial tails or a common observation
log. For each branch, `WhirHonestLogs.local_iff` shows that checking
the branch against its own replay log is equivalent to finding a
truthful containing log. `WhirHonestCombined.combined` runs the checked
prelude and then replays the two registered stages in BR, KS order.
Its observation log is exactly the concatenation of the three local
logs. Repeated observations are allowed. The prelude must still return
the parent determined by the plans, and both stage samplers must
produce its registered messages with matching challenge readers.

There are two different questions about the two DEEP evaluations.

* **Arithmetic completeness.** `WhirHonestResolved.exact_branch`
  characterizes existence of a tail for the branch equations. At a
  zero point the reported value must equal the source polynomial at
  zero. Equal points must have equal reported values in every row.
  These are the only restrictions from the two equations. A tail
  of degree at most one suffices. At distinct nonzero points these
  conditions hold for any reported values. This explains why the
  arithmetic argument alone cannot bind the reports to a commitment.
* **Consistency with a given word.** For a known source row, subtract
  its evaluation from each selected symbol and divide by the domain
  point raised to `2^18`. All main-domain points are nonzero. Any 228
  distinct positions then determine a unique tail of degree below
  228 by interpolation. `WhirHonestSampledDeep.criterion` tests both
  reported values against that same polynomial, including when a point
  coincides with a selected node. `WhirHonestResolved.bound_word`
  additionally requires re-encoding to match the entire word. Fitting
  only the selected positions gives no guarantee for the rest. These
  are algebraic statements given the word and source row. They do
  not authenticate the word or require 228 new protocol queries.

`WhirHonestCompiledFields.automatic` discharges the arithmetic DEEP
and padding checks for distinct nonzero points in each branch and
valid padding. The general theorem allows the exact exceptional-point
conditions and the draw-dependent padding test. Source layout, bank,
remaining arithmetic fields, template validity, output correctness
and auxiliary draw conditions remain explicit. The composed replay
does not sample the entire parent.

### Generating the registered arithmetic package

`WhirHonestCompiledPackage.single` and `grouped` use a successful run
of `WhirHonestPackageRun.program` that returns the expected parent and
its registered package. The program runs the checked lookup prelude,
then samples BR and KS in the same world. A recipe supplies a template
with the placement, roots, challenge coordinates, physical registration
and terminal encoding choices, along with the two source plans, memory
tails and encoding flags. The theorem still requires membership of
active entries and compatible routes.

The generator fills the following fields.

* `WhirHonestRegisteredPlan` gets the column schema and pointer map from
  the public registration. `WhirHonestChainWriter` computes the top
  evaluations, rational sums, denominators, inverses, child words and
  cubic messages. Rewriting with the same inputs gives the same chain.
  The layer challenges are inputs to this construction.
* `WhirHonestBank` clears the registered stage openings and finishes
  the remaining folds for each root representative. Each occurrence of
  a shared root uses the same clear result and its own mask address.
  `WhirHonestRebind` preserves the payload and public layout when the
  generated chain and bank are installed, including at depth zero.
* `WhirHonestPackageWriter` combines the two chains, writes the
  multiplicity claims and encodes the layer messages. The reader
  recovers the generated cubic coefficients and child words.

There are three distinct checks on a run. First,
`WhirHonestCompiledPackage.success` characterizes the existence of an
output by success of the checked prelude and absence of fuel exhaustion
in either stage. Second, the output must match the expected parent and
registered package. On such a match, `WhirHonestPackageRun.replay`
reproduces the prelude result and the exact observation log without
any assumption about the challenge readers. Third, the arithmetic
proof uses agreement of the fixed gamma and beta readers, the route
conditions, DEEP and padding checks, template validity and correct PBS
output. The auxiliary draws and grouped layout conditions still apply.

`WhirHonestRootFamily.criterion` characterizes when a proposed family
of packages can be registered. For parents sharing a root, taking the
first package and replacing its two stage payloads with the second
package's payloads must give the second package. This allows different
payloads for the same root. `register` uses a representative parent per
root and `WhirHonestPackageRun.registered` connects this construction
to the two sampled messages. A fixed registry still needs to agree
with the generated family at the relevant parents. The proof does
not establish that an arbitrary template, lookup prelude and auxiliary
prover will produce mutually consistent challenges or the same parent.

### Sampling the lookup and GKR challenges

`WhirHonestCompiledGkr.single` and `grouped` use a generated lookup
branch for each of BR and KS. Each producer starts at the child
transcript, runs the table retries and uses the resulting table draws
to compute the top frame. It then draws the initial fold and mask
challenges and runs all layers in increasing order. The initial GKR
coordinates in the seed are overwritten.

Within each layer, `WhirHonestGkrLayer.generate` draws alpha, sends
each cubic before drawing its rho coordinate, sends the child values
and draws the next fold challenge. `WhirHonestGkrPrefix.poly` proves
that the cubic depends only on the earlier coordinates for this
layer, its alpha and the preceding state. The child frame is independent
of the fold challenge it precedes. `WhirHonestGkrSampler.replay` proves
exact verifier replay with the same ordered observations, including
the case of zero layers.

The terminal bytes must be available before sampling delta.
`WhirHonestTerminalWriter` inverts the scalar row and lane layout to
recover the physical tables from the source pointers. It folds them
at the sampled point and applies the bank masks. For matching routes
and openings, these bytes equal the later stage package's terminal
frame. The producer can therefore sample delta without first obtaining
that stage payload. Successful table retries guarantee that weight
construction succeeds. `WhirHonestBranchProducer.replay` gives the
same weights and observation log as branch verification.

For a given world, the two branch runs and the stage run establish the
alignment check on the actual prelude path. The original prelude gate
must still allow that path. `WhirHonestPathHeader.parent_iff` takes
the prior frames and counts from the finish record. Equality with the
auxiliary prover's parent then amounts exactly to matching the auxiliary,
BR multiplicity, KS multiplicity and gate roots. In standalone mode
`single_iff` computes the first three roots before the gate row is filled.

These are conditional completeness proofs. The caller still needs the
initial, second and finish steps of the prelude, successful producer
runs whose chains and weights match the recipe and path, and a
successful stage run returning the registered package. Root agreement,
active source membership, route and reader checks, DEEP and padding
conditions, template validity, correct PBS output and auxiliary draw
conditions remain explicit. The proof gives no probability bound on
obtaining such a path.

### Constructing the prelude from the commitments

For a newly constructed honest proof, `WhirHonestCompiledWriter.install`
computes all four roots from the compiled assignment, source plans and
layout in one oracle world. It supplies the proof packets while keeping
the registry, claim and wiring fixed. `attached` proves that the resulting
parent agrees with the one used by the arithmetic package.

`WhirHonestCommitPlan.write` takes the prior and intervening frames,
sizes, header and body as input. Its initial, second and finish steps
return the serialized fields without querying the oracle. The writer
uses no optional observation filter. The package guard still applies.
`WhirHonestProducerPair.exact_log` proves that replay through
`rawBefore` consumes exactly the BR log followed by the KS log whenever
the paired producer returns the recipe's chains and the given weights.

For this writer, `single` and `grouped` dispense with the separate
prelude path, filter permission and four root equalities. They still
require successful production of the recipe chains, a stage run matching
the registry, source membership, routing, reader and arithmetic checks,
template validity and correct PBS output. The draw conditions remain,
as do the layout conditions for grouped commitments. This construction
is per world. It gives no acceptance guarantee for an independently
chosen prelude or probability bound for sampling a matching recipe.

### Selecting and registering an honest stage package

`WhirHonestWorldReader.reader` computes gamma and beta using the shared
response function at the corresponding frame boundaries. For each
successful sample, `WhirHonestReaderPair.linked` proves agreement with
the combined BR and KS observation log. Each branch history is a sublist
of that log. The proof needs no disjointness between the two histories.

`WhirHonestReaderSetup.fixed` constructs an instance for one world from
a recipe family indexed by the auxiliary digest. The registry samples
both stages for the selected recipe. Default payloads keep its template
function total at every digest. `run_iff` proves that returning the
registered package is equivalent to avoiding scalar exhaustion on both
reached stage paths, even when a default payload is present.

For a fixed profile, memory and package recipe with positive scalar
fuel F and row counts L and R, `WhirHonestStageRisk.bound` proves

    Pr[¬Ready] ≤ (L + R + 8) × (F + 3) × loss(F).

Here L and R are the numbers of row-fold coefficients in the two
stages. Each stage also samples four other scalars. Each scalar costs
at most F + 3 logged commands, including setup and finalization.
The bound covers early exits as well as completed paths.
`WhirHonestScalarLoss.posterior` identifies loss(F) with the exact
conditional probability of failing to collect four Goldilocks
coefficients in F trials at a fresh stream under the shared ROM.

`WhirHonestStageExposure.combined` locates a read of an exhausted
stream whenever the package sampler fails. `WhirHonestScalarSearch.search`
charges the first exposure of each stream in a fixed machine's history.
This covers adaptive prefixes and all scalar labels together, even
when two requests use the same stream. For a recipe selected after
observing the oracle, applying the search bound requires accounting
for the selected sampler's reads in that history. The fixed-recipe
estimate alone does not justify such selection.

`WhirHonestSelectedRisk.bound` runs an oracle program before the
sampler. Both memory and recipe can depend on its return value. If
the program takes at most B observations, the resulting bound is

    (B + (L + R + 8) × (F + 3)) × loss(F).

For the actual first commitment, `WhirHonestRootProgram.computed`
counts every leaf and internal hash. `WhirHonestRootSelector.exact_cost`
adds the binding hash when required. This gives B = 65,535 for
standalone commitments and B ≤ 65,536 for every layout.
`WhirHonestRootRisk.bound` uses this cost with fixed initial rows
and a fixed digest-to-recipe function. With the auxiliary row alone
in its group, `registered` gives one exceptional set for all later
parent and multiplicity choices. Outside that set, sampling returns
the package registered under the final parent.

When the first commitment group contains only the auxiliary row,
`WhirHonestRecipeSelection.selected` proves that the final parent
selects the recipe computed before filling the multiplicity and gate
rows. This covers standalone commitments. Other rows can share groups.
For a first group containing multiplicity rows, the more general
`WhirHonestRegisteredWriter.verified` requires explicit agreement
between the recipe and the parent's registry entry.

For the constructed instance, `WhirHonestRegisteredWriter.single` and
`grouped` derive reader alignment and package registration. They retain
placement and source membership, successful lookup production matching
the recipe chains, stage non-exhaustion, routing, DEEP and padding checks,
template validity, correct output and the draw and layout conditions.
The registry and reader functions depend on the world. These theorems
give conditional completeness for that construction. They do not prove
that a verifier fixed before oracle sampling implements these readers
or that a world-dependent registry can enter a fixed-verifier security
bound.

### Proving stage routing before sampling

`WhirHonestDestinations.check` compares the destinations of all
logical stage rows. Present rows use a stage, table and row number.
Missing rows use a global vector and row number. For a book admitting
a source, `criterion` proves that the check succeeds exactly when
every source satisfies `WhirHonestRoutes.Compatible`. Necessity uses a
source that distinguishes any two logical row indices. An intentional
alias can still work for a particular source. In that case use the
source-specific proof in `WhirHonestRegisteredWriter`.

`WhirHonestDenseBook` constructs a layout that passes the check. It
keeps the requested tables and vectors, then assigns consecutive rows
in stage and source order. A table starts counting at its stage.
A cross vector counts requests from all stages. The input shape must
have space for each request, including ones that previously shared
a row. The allocator can change row numbers and pad addresses.
`WhirHonestDenseRows.bijective` recovers the logical source for each
allocated table row. `WhirHonestDenseStage` uses that inverse and the
existing cursor to build a matching reader and terminal registration.
It still needs the cursor capacity, query selection and cube layout.

`WhirHonestCheckedRoutes.automatic` transfers the two public book
checks to every recipe, including resized specifications and the
shared-world readers. The dense constructors discharge both checks.
The Boolean check quantifies over pairs of logical rows. It is a Lean
layout check and introduces no Rust runtime work.

`WhirHonestStaticWriter.single` and `grouped` give a sufficient
condition for the remaining per-parent arithmetic checks. Each base
reader must supply two distinct nonzero DEEP points for every input,
and both source plans must satisfy `ValidPadding`. Under these stronger
conditions the proof derives DEEP compatibility and padding exclusions
for the selected parent. The other production, sampling, template
and layout requirements of the registered writer remain in force.

### Computing DEEP fields from the stage source

`WhirHonestEncodedReader.spec` selects source rows and a bounded
mask using the first `headBytes` of the stage input. It computes the
entire main-domain word and both DEEP values from the same encoded
polynomials. It preserves the challenge fields. The argument works
at zero and at repeated points, where independently supplied evaluations
could conflict. Any 228 distinct main-domain positions recover the
selected mask from this word given the source rows.
`WhirHonestEncodedSymbols.encode` also constructs the mask directly
from 228 symbols per row. Extraction and construction are inverse for
fixed rows and positions.

`WhirHonestEncodedStage.header` derives the header from a successful
sampler run. Changing only the reader's word and DEEP fields preserves
the exact sampler log. `WhirHonestEncodedRecipe.recipe` takes the
prover rows from the same header-indexed source as the reader. It
requires active table membership for those rows. Recipes using the
same header in one branch share that branch's rows and mask. Changing
the source rows can change the sampler log.

`WhirHonestEncodedWriter.single` and `grouped` derive arithmetic
DEEP compatibility without the static writer's regularity premise.
They retain valid padding, public routing checks, placement and template
conditions, lookup production, successful stage sampling, correct PBS
output and the draw and layout conditions. The reader construction
establishes polynomial consistency for the generated fields. It does
not authenticate the generated word against a separate commitment or
prove independence of the source selection from the oracle world.
The per-world restriction of the registered writer still applies.

### Testing actual denominators and constructing padding

`WhirHonestDenominators.exact_row` proves that the unmasked product
written for a top row is nonzero exactly when every leaf denominator
below that row is nonzero. After the table retry succeeds, active rows
are covered. For a matching recipe the two top tests therefore reject
exactly the remaining padding hits for the actual draws.

`WhirHonestGuardedProducer.checked` filters the output of the paired
producer. The complete observation log is unchanged on success and
failure. The filter introduces no oracle calls or retries. A rejection
returns no output. `WhirHonestGuardedWriter.single` and `grouped`
require successful guarded production of the recipe chains. They need
no separate universal padding premise. `of_valid` transfers the earlier
encoded-writer conditions, and `recipe_run` characterizes success for
arbitrary padding. This does not bound the probability of a rejection.

`WhirHonestSparseRecipe.clear` gives a way to rule out these
rejections before sampling. It zeros source-domain cells unused by
active columns and keeps the active tuples and affine values. Suppose
no padded column reads a cell used by an active column. In this case
`WhirHonestSparsePadding.criterion` proves that the cleared plan has
valid padding exactly when each affine column with padding has zero
offset or its singleton offset belongs to its lookup table. Tuple
columns automatically give zero. Aliasing among active columns is fine.

For a fixed compiled assignment and registry, clearing preserves the
masked multiplicity memories and the four commitment roots. Apply it
before generating the lookup and stage messages. The codewords and
oracle history can change when source values change. The no-rejection
result compares the guarded and original producers on the same cleared
recipe. All of these constructions are in Lean.

### Bounding the additional rejection from the denominator guard

For a fixed paired producer under the shared random-oracle law,
`WhirHonestGuardRisk.bound` bounds the probability that the producer
succeeds within Q observation commands and the denominator guard
rejects. Let A be the reciprocal retry cap and C the number of distinct
candidate entries across both branches. The bound is

    A × Q × C / (2^64 − 2^32 + 1)^4.

`WhirHonestPaddingCandidates` counts a padded entry only if it is
outside its table and can compress to a nonzero value. Repeated raw
entries count once, even across groups and branches. An empty candidate
set is equivalent to valid padding. The bound covers every successful
producer output, including chains that differ from the recipe.

The proof locates the accepted reciprocal request and counts preceding
retry receipts. For each possible retry position it reconstructs the
tuple challenge from an earlier prefix without reading the reciprocal
stream. `WhirGamma.trials` charges the first exposure of that stream.
The union over positions and the shared command history requires no
independence between retries or between branches.

`WhirHonestGuardBudget.bounded` gives a loss of at most 2⁻¹²⁸ when
A × Q × C ≤ 2¹²⁷. For uncapped histories `total` adds the probability
of exceeding Q commands. This is a sufficient threshold, with no claim
that a particular runtime configuration meets it. This loss concerns
additional guard rejection only. It does not cover failure to produce
a chain, sampler exhaustion or failure to match the recipe.

`WhirHonestGuardCompletion.single` and `grouped` use one exceptional
set for a fixed machine, start state, profile, command and retry caps,
and candidate cover. Outside it, a successful original producer run
matching the recipe suffices if its observations form a sublist of the
machine history and the cover contains the recipe's candidates. In
this version C counts the entire fixed cover. Choosing a smaller cover
after seeing the oracle world would require a separate argument.

`WhirHonestSampleCompletion.single` and `grouped` also account for
stage sampler exhaustion in the compiled construction. For fixed
positive fuel F, the combined exceptional probability is at most

    A × Q × C / (2^64 − 2^32 + 1)^4 + Q × loss(F).

Here Q covers one machine history. The original producer log and the
stage sampler log must each be a sublist of that history. They may
overlap. The sampler log is taken from its execution even if it
returns no package. Under this coverage condition, the proof derives
readiness for the selected world-dependent recipe outside the same
exceptional set. The fixed digest-to-recipe restriction of the
standalone selection estimate is unnecessary in this version.
The original producer must still succeed and match the recipe.

### Accounting for lookup producer failure

`WhirHonestProducerRisk.bounded` includes failure to produce either
chain as well as rejection by the denominator guard. For positive
scalar fuel F and at least one reciprocal attempt, the probability
that the original log has at most Q observations and the guarded
producer fails is bounded by

    Q × T / (2^64 − 2^32 + 1)^4 + Q × loss(F).

T counts distinct raw rows in the union of both lookup tables and
both padding candidate sets, with the empty row added to cover zero.
The proof charges a forbidden first reciprocal even if a later retry
would recover. This gives a sufficient bound independent of the
positive retry cap. The smaller padding-only pool above still applies
when estimating just the extra rejection of an already successful run.

`WhirHonestFirstTry.allRows` handles the challenges of every group.
`WhirHonestGkrProgress.generate` covers the initial draws and each
layer of the GKR sweep. `WhirHonestProducerProgress.both` includes
the child transcripts, delta draws and weight construction.
`WhirHonestFirstGuard.recorded` shows that outside the exceptional
event the accepted reciprocals in the chain are the first ones.
Their exclusions therefore also cover the padding guard.

For compiled inputs, `WhirHonestProducerCompletion.single` and
`grouped` use the same bound with T equal to the size of a fixed
cover. The machine history must include the actual producer and
stage sampler logs, including any failed prefix. The scalar loss is
charged once across these logs. Outside the exceptional set the
theorems give either the earlier completeness equivalence or a
successful guarded run whose BR or KS chain differs from the recipe.
They leave chain matching open. The command cap, template, output,
layout and routing conditions still apply.

### Deriving the observation budget from the producer

For a fixed branch let G be the number of lookup challenge groups,
including repetitions, and H the number of GKR layers. With scalar
fuel F and reciprocal limit A, `WhirHonestProducerCost.cap` is

    7 + (G × (1 + A) + 3 + ∑_{j=0}^{H−1} (j + 3)) × (F + 3).

The child fork costs seven observations. Each group samples a tuple
challenge and at most A reciprocals. The remaining draws cover initial
mu, the mask challenge, delta, and alpha, j + 1 coordinates and mu
in each layer j. The sum of both branch caps bounds the producer log
even on failure. `WhirHonestProducerCost.failure` uses that sum for Q
in the guarded failure estimate, without an excess-length term.

`WhirHonestRetryExtension.guarded` proves that raising the reciprocal
limit preserves a successful output and its exact log. Consequently
the analysis can set A = 1 and cover every positive retry limit with
one exceptional event. This leaves the actual retry policy unchanged.

`WhirHonestFixedSampling.bound` applies this result to a fixed
compiled assignment with the auxiliary row alone in its first group.
The recipe can depend on that digest. The fields and both seed chains
can depend on all four commitment roots. The proof computes the first
root before selecting the multiplicity memories and gate template.
It then computes the remaining three roots and proves agreement with
the compiled writer's commitments.

For this result use Q equal to the sum of

* the four Merkle costs from `WhirHonestFourRoots.budget` (262,140
  observations for standalone rows, counting hashes without caching),
* both branch caps at A = 1, and
* the stage sampler cap (L + R + 8) × (F + 3).

With positive F and a fixed cover of size T for every recipe's table
and padding pool, the probability of failure is at most
Q × T / (2^64 − 2^32 + 1)^4 + Q × loss(F). Outside this event both
stages are ready and the checked producer returns the same output and
log for every positive retry limit. `WhirHonestJointHistory.logs`
derives coverage by executing the selection, production and sampling
programs together, including their failure paths.

This result does not establish that the returned chains match the
recipe. For compiled inputs with additional dependence on the oracle
world, the earlier history coverage condition still applies unless
that dependence is accounted for by a selection program.

### Filling recipe chains from the producer

`WhirHonestRecipeRisk.flat` uses the selected template's two chains
as producer seeds. When both registered lift depths are zero, the
same joint failure bound covers the absence of a matched recipe.
The auxiliary row must still have its own first group. The fixed
assignment, positive scalar fuel and common candidate cover are the
ones used for joint sampling.

The construction populates the two chain fields after sampling.
`WhirHonestChainPosition.pair` recovers the original circuit locations
and multiplicity slots from the successful producer. The Boolean
addresses of source cells depend on query dimensions and the split
depth. `WhirHonestAddress.address` and `WhirHonestRechain.same` show
that replacing the query coefficients leaves these addresses unchanged.
This preserves the source plans and their lookup membership proofs.

`WhirHonestMatchedSampling.filled` constructs the updated recipe.
Under the same compiled assignment, its four commitments agree with
those of the seed recipe in every oracle world. Its stage sampler
returns its own registry entry. For every positive retry limit the
guarded producer with the original seeds returns exactly the updated
chains, with the same weights and observation log.

For positive lift depth, `WhirHonestRecipeRisk.bound` covers failure
on the event that the producer's first-attempt output preserves the
registered prefix of each terminal matrix query. At depth zero these
prefixes are empty. For other depths the fixed-query result needs
this check. The construction below rebuilds the registered queries
after production.

The matched recipe can depend on the sampled world. The proof does
not identify it with a preselected immutable recipe or establish that
the original fixed registry already returns its new entry.

### Installing the matched entry and replaying the verifier prefix

`WhirHonestRegistryUpdate.packet` replaces the package at the selected
auxiliary digest. Every other digest retains its original template
and parent-dependent payloads. `WhirHonestRegistryPlacement.transfer`
shows that filling the chains and terminal bank preserves the space
needed for the PBS equations and gates. It suffices that the seed
package's right mask slot and final gate boundary are no later than
those of the original registry template. Taking that template as
the seed package satisfies both inequalities automatically.

The new registry can change the gate commitment. When the gate row
is separate from the other three rows, `WhirHonestRegistryReplay.roots`
proves that the auxiliary and two multiplicity roots remain unchanged.
The lookup producer uses only these three roots. The proof retains
the prelude fields selected before installation, recomputes the four
commitments, and supplies the new gate digest to the finish packet.
`WhirHonestRegistryRun.registered` proves that the resulting parent
selects the installed entry and that `WhirHonestCombined.program`
executes the checked lookup prelude and both stage replays.

`WhirHonestRegistryRisk.single` gives the same joint failure bound
for this construction with standalone rows, original template seeds,
zero lift depths, positive fuel and retry limit, a successful routing
check and the fixed candidate cover. The grouped version `bound`
requires a separate auxiliary group, isolation of the gate row and
the placement inequalities above. It bounds failure on the event of
terminal prefix compatibility.

The registry and serialized prelude are constructed per world. The
sampling bound covers the combined prefix. Security for a fixed
verifier remains open.

### Conditional completeness after installation

`WhirHonestLocalReader.linked` characterizes reader linkage after a
successful package sample. On each emitted frame, compare the reader's
gamma and beta at the frame prefix with the two scalars in the payload.
These four equalities are necessary and sufficient. No agreement on
unused prefixes is required.

`WhirHonestRegistryWriter.valid_iff` uses the original seed's two
encoded source banks and row equalities to prove DEEP compatibility
after installation. The refreshed recipe retains the source headers
and rows. The successful guarded producer supplies the two padding
exclusions for the actual draws. With positive attempts, successful
routing, an isolated gate row, a matched recipe, sufficient space and
selection of the installed packet, writer validity is equivalent to
the circuit template condition, the claimed output equation and the
four scalar equalities.

`WhirHonestRegistryComplete.single` derives packet selection and
reduces completeness to `draws` under these conditions. For grouped
rows, `grouped` uses an auxiliary-only first group and reduces
completeness to `draws` together with `Clean`. The prefix failure
bound above does not bound failures of the additional conditions,
including the four reader comparisons.

### Checking the seed before registry replacement

`WhirHonestSeedRows.preserved` proves that the installed template has
the original seed equations for every header. For rows with no gate
reads, `exact_test` reduces the template condition to a finite check
on the seed. Each constant must cancel the auxiliary terms evaluated
on the fixed memory. Blank rows pass automatically. Templates that
read gates can still use the general template condition above.

`WhirHonestSeedReader.preserved` moves the four comparisons back to
the stage messages sampled from the seed. These messages still depend
on the oracle world. `WhirHonestSeedRisk.Agree` requires the comparisons
only when both stage samplers succeed. Failed samples remain in scope
regardless of the fallback payloads. Readers configured from the same
world satisfy this implication.

With the seed row test, encoded sources and correct output in addition
to the registry sampling hypotheses, `WhirHonestSeedRisk.bound` bounds
the probability of the joint event that terminal prefixes are compatible,
readers agree and no matched installation satisfies the completeness
equivalence for all values and nonces. The bound is the same sampling
cost as above. For original standalone seeds at zero lift depth,
`single` removes prefix compatibility and `WhirHonestParent.separate`
supplies `Clean`. This estimate does not divide by the probability of
reader agreement or assert that the remaining draws succeed.

### Deriving reader agreement in each oracle world

`WhirHonestReaderFixed.fixed` replaces the gamma and beta readers
on both branches with readers computed from the sampled world.
It maps every registry template and its parent-dependent messages
to the new specifications. The jobs, wiring, source rows and pointer
plans stay the same. `WhirHonestReaderBranch.failure` proves that
the stage failure event is unchanged, even when evaluated in a
different world from the one used to configure the readers.

The sampling experiment still uses the original fixed inputs.
`WhirHonestReaderReplay.replay` keeps the fields chosen from the
original commitments. Isolation of the gate row preserves the three
roots consumed by the lookup producer, so the same program and
observation log work for any retry limit. The updated gate root is
used when forming the parent. `WhirHonestReaderSampling.matched`
then transports successful sampling to the new instance.

`WhirHonestReaderRisk.bound` removes reader agreement from the
joint event above at the same sampling cost. It retains terminal
prefix compatibility. For standalone rows with original template
seeds and zero lift depths, `single` bounds the probability that
no matched installation gives the completeness equivalence. It
still requires positive fuel and attempts, routing and seed row
checks, encoded sources, a common candidate cover and the claimed
output equation. This result concerns the existence of an honest
installation in each world. It does not show that one immutable
verifier accepts across worlds or bound the remaining draw failures.

### Scalar draws through eta for a fixed verifier case

`WhirHonestDrawHeader.bound` bounds failure of `WhirHonestDraws.Samples`
for a fixed case, header, three memories and mask values. It requires
positive scalar fuel and an initial commitment group that excludes the
gate row. The parent and seed are computed in the sampled world.
`WhirHonestDrawRoots.scheduled` retains both the raw tree descriptors
and the committed digests in one pass, including grouped layouts.

For fuel `F` and gate dimension `k`, the observation budget is

```text
Q = WhirHonestFourRoots.budget l + 7 + (2^16 - 1) + (2*k + 5)*(F + 3)
```

The four roots cost 262140 observations for standalone rows. The
next two terms cover the child fork and the mask Merkle tree. The
last term covers the two gate series and the linear, rho, fold, beta
and eta requests. The failure probability is at most
`Q * WhirHonestScalarLoss.loss F + Q / (2^64 - 2^32 + 1)^4`.
The first term covers scalar exhaustion and the second covers a zero
rho. Both charges use first exposure in the same history, so repeated
stream keys need no independence assumption.

`WhirHonestDrawHeader.completion` applies this bound to the joint
event that circuit validity, lookups and group cleanliness hold and
some nonce choice passes the remaining post-eta checks yet fails
completion. The exceptional set works for all nonce choices at once.
The estimate does not bound post-eta rejection itself.

`WhirHonestDrawRisk.bound` also allows an oracle program to select the
task. It replaces the four-root cost with a selector budget and bounds
failure on the event that this budget is met. Applying it to the
per-world installation above still needs a bounded program for the
installed inputs or a proof that the same observations suffice.

### Bounded nonce search and rejection after eta

`WhirHonestPostChain.program` searches for all four nonces on the
shared oracle. Each of the first three rounds computes its quadratic
messages, commits the folded table, draws the point and encodes the
evaluation before searching. The winning nonce determines the query
list and hence the gamma transcript. The last search follows the
final polynomial commitment.

`WhirHonestPostReplay.generated` proves that the chosen tuple passes
the existing rejection check when the scalar streams have enough
fuel and the searches succeed. The three state equalities show why
the selector can omit authentication paths when computing the next
state. The response uses the opened rows and masks. The full proof
builder still supplies authentication paths.

For difficulty `g` of 17 or 18 and positive scalar fuel `F`, the
search cap is `N = 267 * 2^g` per nonce. For a fixed post-eta setup,
`WhirHonestPostRisk.fixed` bounds the probability that no tuple with
each nonce below `N` passes the rejection check. With `D` distinct
profile digests among the four rounds the bound is

```text
Q = 40971 + 15*(F + 3) + 4*N
failure ≤ D * Q * WhirHonestScalarLoss.loss F + 15 / 2^133
```

The 40971 entries cover the three trees and seed and query requests.
The experiment fixes one difficulty before sampling. For that difficulty
`WhirHonestPostRisk.nonce` charges all 2^256 seeds together at most
2^256 × (1000/2718)^267 ≤ 15 / 2^133. This covers all four searches,
including adaptively selected transcripts. `WhirRoundTail.shorter`
remains the simultaneous estimate for both difficulties.
`WhirHonestPostRisk.bound` adds the setup selector's observation cap
to `Q` and bounds the joint event that the selector succeeds within
that cap, returns the specified fuel and has no successful tuple.

### Combining the draw bounds for the actual continuation

`WhirHonestEtaSelector.hit` proves that the bounded selector returns
the actual continuation setup whenever the honest through-eta program
returns a wire and verifier output. The selector computes all four
descriptors and commitments, the mask tree and the child transcript.
It runs the same scalar and table checks with the computed mask root.
The selector costs at most four observations beyond the through-eta
budget because each group binding checks at most one hash.

Let `P` be the through-eta observation budget above and `Q` the
post-eta budget for a fixed setup. With `L = WhirHonestScalarLoss.loss F`
and `D` distinct continuation profiles, the combined bound is

```text
P * L + P / (2^64 - 2^32 + 1)^4 + D * (P + 4 + Q) * L + 15 / 2^133
```

`WhirHonestEtaCompletion.single` bounds the probability that circuit
validity and lookups hold at the computed parent but no nonce tuple
below the stated cap achieves honest completion. For grouped layouts,
`grouped` includes group cleanliness in the joint event and requires
the first group to exclude the gate row. Both results use positive
fuel and difficulty 17 or 18. They combine the exceptional sets on
one oracle tape without assuming independence.

For the grouped layouts used in recipe selection, `FirstOnly`
places the auxiliary row in its own group. `WhirHonestClean.leader`
proves that any two groups of width at least two share a row among
the other three, so they have the same leader. This gives `Clean`
for every world without a hash collision assumption.
`WhirHonestClean.bound` therefore drops the cleanliness condition
from the grouped failure event at the same cost.

The case, header, memories and mask values are fixed before sampling.
The estimate does not bound failures of circuit validity or lookups,
or establish the same bound for a registry selected per world.

### Completing a registry selected by the producer

`WhirHonestAdaptivePlan.selected` recovers every matched recipe,
the original commitment fields, the auxiliary digest and the sampled
package from a single bounded program. The first producer attempt
suffices because the matched witness covers every positive retry limit.
`bounded` charges at most the existing joint sampling budget `J`.
The selector returns a fallback on failure. The recovery theorem
ensures that a matched package with sufficient space takes the
installation branch.

`WhirHonestAdaptiveRisk.bound` charges this selection before both
scalar sampling and nonce search. With the notation above, the added
failure bound after sampling is

```text
(P + J) * L + (P + J) / (2^64 - 2^32 + 1)^4
  + D * (J + P + 4 + Q) * L + 15 / 2^133
```

`WhirHonestAdaptiveCompletion.bound` adds the joint sampling failure
bound once. Success supplies a matched recipe, space for its package
and four bounded nonces that complete the installed proof. There is
no independence premise or sum over possible installed packages.

The original assignment, recipe family, field function and mask
remain fixed. The theorem uses the seed checks and layout conditions
of `WhirHonestSeedRisk.bound` and difficulty 17 or 18. It bounds
failure jointly with terminal compatibility and reader agreement.
For standalone layouts with flat template seeds, `single` removes
terminal compatibility.

### Completing the proof with readers from the seed transcript

`WhirHonestReaderTape.messages` reconstructs a response tape from the
seed sampler's observations. The two stage messages agree on this
tape and the live oracle after reader configuration. The proof uses
the exact sampler runs, including their logs. On successful sampling,
`agree` therefore supplies the four gamma and beta comparisons.
No premise about responses outside the recorded transcript is needed.

`WhirHonestReaderPlan.selected` recovers the matching installation
with the original prelude fields and the reconstructed readers.
It uses one producer attempt and observes the seed sampler once.
Replaying the recorded bytes locally leaves the selector budget at
`J`. The verifier and later draws still run on the live oracle.
`WhirHonestAdaptiveRisk.taped` allows the selector to return both
the reader configuration and the package at this cost.

`WhirHonestReaderCompletion.bound` gives the same combined estimate
with only terminal compatibility in the joint failure event. For
standalone layouts with the original template seeds and zero lift
depths, `single` bounds failure directly. Both results retain the
fuel, retry, routing, seed row, source, candidate cover, claimed
output and difficulty hypotheses above. The installed verifier can
vary with the transcript. The estimate does not guarantee acceptance
by a single immutable reader configuration across all worlds.

### Rebuilding terminal queries at arbitrary lift depth

At positive lift depth the registered coefficients depend on the
sampled GKR point. `WhirHonestRequery.registered` writes the new
prefix into each slot used by the terminal registration. Multiple
representatives can share a slot because they need the same prefix.
`preserved` leaves every other slot alone. Query lengths are unchanged,
so the old width bound still holds. `same` proves that every source
cell retains its row and lane address.

`WhirHonestRetarget.program` preserves the checked lookup producer
when both queries are updated. `WhirHonestQueryFixed.fixed` specializes
the registry and PBS wiring to the selected auxiliary digest. It uses
that digest's template space and wiring for all entries in the new
instance. The original routing, encoded sources and seed row checks
transfer. Gate isolation preserves the three commitments consumed
by the producer. The new gate commitment is used for verification.

The order of operations matters. `WhirHonestQuerySchedule.scheduled`
first selects the original commitments and runs the producer with one
attempt. It then samples the stage messages using the rebuilt queries.
Both logs occur in the same bounded history of at most `J` observations.
`WhirHonestQueryTape.exact_family` recovers the package and its reader
configuration from this second log.

`WhirHonestQuerySampling.bound` charges the same joint sampling
failure bound as before. `WhirHonestQueryCompletion.bound` adds the
scalar and continuation estimate above and bounds failure directly,
without either reader agreement or terminal prefix compatibility.
It applies at any registered lift depth with the auxiliary and gate
isolation conditions. `single` supplies both conditions for standalone
layouts. Both theorems use positive fuel and attempts, difficulty 17
or 18, a common padding candidate cover, checked routing and seed
rows, encoded sources, sufficient template space at each digest and
the claimed output equation.

Success includes a checked producer run for every positive retry
limit, the sampled package and bounded nonces completing the installed
proof. The result is about honest completion for a transcript-dependent
installation. It does not establish that a preselected immutable query
book has the sampled prefixes or that changing the verifier preserves
soundness against a malicious prover.

### Building the honest inputs before sampling

`WhirHonestQueryInputs` builds both registry templates and prover
plans from the same digest-indexed encoded designs. Each source bank
uses the header chosen by the plan. Template space and source agreement
then follow by construction. The designs still need room for PBS rows
and distinct available multiplication gates.

`WhirHonestGateInputs.build` allocates the PBS gates starting at
`gateEnd`, immediately after the last GKR layer. For a PBS of dimension
n with output mask length d, let k be the number of scheduled rotations
after applying the configured zero-skip rule. Let H count hidden wires
across both digit vectors of those k rotations and the final key switch.
`WhirHonestGateLayout.compiled` proves that the compiler uses exactly
65H consecutive gates and 4nk + n + d + 1 + 66H linear rows. A hidden
wire uses 64 bit gates and one guard gate. Literals consume no gates.
The allocation preserves the pad offsets. `WhirHonestGateInputs.check`
tests that these counts fit after the GKR gates and right mask row
respectively. Passing both inequalities per design supplies the two
placement proofs. This construction changes gate indices and does not
certify an arbitrary pre-existing numbering.

#### Checking a finite registry before collection

`WhirHonestGateTable.Table` stores the encoded seeds in a finite table.
A function of the initial digest selects an entry. The registry and
producer use that same entry, so `WhirHonestQueryInputs.space` supplies
the placement relation. Two checks replace the caller's proof for
every possible digest.

* `fixedWires` associates one wiring with each table entry. It checks
  the actual schedule and hidden digit count of each entry. If every
  entry is reachable, `exactTest` proves equivalence with checking
  every digest. Unreachable entries are still checked.
* `dynamicWires` permits the wiring to depend on the full digest,
  even when two digests select the same seed. For PBS dimension n and
  mask length d, there are at most d rotations. Each rotation has two
  vectors of n digits, and the final key switch uses n more digits.
  With H = 2nd + n, reserve 65H gates after the GKR gates and
  4nd + n + d + 1 + 66H rows after the right mask slot. The check
  depends only on these dimensions and the position of each seed.
  A particular wiring with literals or skipped rotations may fit in
  less space.

`WhirHonestGateMaximum.attained` constructs a wiring that hides all
digits and keeps all rotations. It attains both maxima simultaneously.
For a route reaching every entry, `exactDynamic` proves the dimension
test passes exactly when every possible digest-dependent wiring passes
the original capacity check. This is a statement about the compiler's
resource counts. It does not require the maximizing wiring to yield an
accepting witness.

`WhirHonestGateVerifier.perEntry` and `perDigest` cover both
constructions. Failure returns rejection before the first oracle
command. On success the outer rule uses the stopped verifier described
below. The incorrect-output bound is 2^-81 for the outer rule and each
of the two selectors. The missing-report bound is 2^-80 for the outer
rule. These soundness bounds do not guarantee acceptance. The capacity
check is local computation outside the oracle command count.

The identity routing in `WhirHonestGateTable.reference` represents
an arbitrary digest-indexed design. `referenceTest` proves the original
condition is exact in this case, and `WhirHonestGateVerifier.original`
proves equality of the outer programs when it holds. Enumerating all
2^512 digests is impractical. The reference case establishes equivalence
in Lean. Small tables require a design that routes to a small set of
seeds. No Rust registry representation is assumed.

`WhirHonestQueryOutput.preserved` proves that replacing the output with
the canonical PBS evaluation preserves the multiplication gate list
and the number of linear rows. This lets the honest producer reuse the
placement proofs. `WhirHonestQueryBounds.completion` and `single` bound
failure for this computed output. They require positive fuel and
attempts, difficulty 17 or 18, checked routing and checked seed rows.
The general layout also requires the two isolation conditions above.
For false acceptance, `WhirHonestQueryBounds.compare` keeps the original
claim, including its supplied output.

`WhirHonestQueryCover.least` characterizes the union of the candidate
sets over all digests. This is a mathematical bound and requires no
extra work by the prover. With valid padding on both sides of every
recipe, the union reduces to the two table sets and the empty row.
Let E be one plus the sum of the BR and KS table lengths, counting
each representative once per side. If the joint sampling command
budget times E is at most 2^127, `padded_completion` bounds the
denominator failure term by 2⁻¹²⁸. Scalar sampling and continuation
losses remain separate.

For a finite seed table, `WhirHonestGateCover.tableCompletion` allows
arbitrary padding. Let P be the sum of the numbers of padding positions
on the BR and KS sides over all entries. The shared tables and empty
row cost at most E candidates once. Padding adds at most P, even
when the same row occurs repeatedly. The exact union of candidates
over entries equals the digest union when every entry is reachable
(`tight`). The upper bound E + P works for any route.

After capacity validation, `eligible` checks the seed rows once per
entry, the route check on the base case, positive attempts and fuel,
difficulty 17 or 18, and the joint sampling command budget times
(E + P) ≤ 2^127. It also checks that rows zero and three each have
group width one. `isolation` proves these two widths are equivalent to
the two layout conditions used by the completion proof. Passing these
checks yields the same 2⁻¹²⁸ denominator term without a valid-padding
hypothesis. This result concerns completion with the computed output.
It does not bound the probability that the stopped verifier accepts.

#### A combined honest-completion bound

`WhirHonestCompletionTable.perEntry` and `perDigest` bound
`WhirHonestQueryBounds.failure` by **2^-128**. The event includes
failure to sample the package or to obtain a completed proof with four
bounded nonces for the computed PBS output. This is a completeness
estimate in the shared random oracle model. It makes no claim of
128-bit soundness or acceptance by the capped or Rust verifier.

Use the corresponding capacity check (`staticTest` or `dynamicTest`)
and `WhirHonestCompletionTable.test`. The latter checks the same
conditions as `eligible` with at least nine scalar trials and a bound
of 2^47 on the honest history through the final nonce search.
`exactTest` shows that this check is independent of the digest routing
function and wiring. The probability statement applies to each fixed
choice before sampling the world.

Write J for the joint sampling command budget, B for the four-root
budget, k for the gate dimension, F for scalar fuel and g for the fixed
difficulty. `WhirHonestCompletionLimit.formula` gives the total
history bound T. The 2^46 cutoff used for verifier soundness counts
a different execution.

```text
T = J + B + 106517 + (2k + 20)(F + 3) + 4 × 267 × 2^g
```

Let C be the number of distinct reciprocal candidates, U the command
bound through eta including the producer, D the number of distinct
continuation profiles, and M = (2^64 - 2^32 + 1)^4. The proof bounds
J × C by 2^127, both J and U by T, and D by four. At F ≥ 9, the scalar
exhaustion probability L is at most 2^-183. Keeping M exact until the
last inequality gives

```text
J × C / M + (J + U + D × T) × L + U / M + 15 / 2^133 ≤ 2^-128.
```

Rounding the reciprocal term alone to 2^-128 would leave no room for
the other failure events. The proof combines all four terms before
rounding and does not require independence.

For acceptance by the capped Lean verifier, see
[Completeness of the checked PBS verifier](#completeness-of-the-checked-pbs-verifier).
That result also charges the main WHIR openings and checks the submitted
transcript against the fixed decoder.

#### Trading command count against candidate count

`WhirHonestCompletionTradeoff.test` replaces the separate limits on
J × C, T and F with one integer comparison. It uses the table's upper
bound E on C and counts distinct continuation profiles D. The route,
seed row, width, attempt and difficulty checks still apply. The
`previous` theorem proves that every table passing the earlier test
passes this one. Both wiring strategies retain the 2^-128 bound on
honest failure to compute the output in the shared random oracle model.

Let R = 2^64 and P = R − 2^32 + 1. Count length-f sequences of words
yielding fewer than n accepted coefficients by splitting on the first
word. For nonnegative f and n the recurrence is

```text
W(f, 0)         = 0
W(0, n+1)       = 1
W(f+1, n+1)     = (R − P) W(f, n+1) + P W(f, n).
```

`WhirHonestScalarCount.exactLoss` proves L = W(F, 4) / R^F.
Substituting this value and reserving 15 / 2^133 for nonce exhaustion
leaves 17 / 2^133 for the other terms. The comparison in
`WhirHonestCompletionScore.exactTest` is equivalent to checking the
analytic upper bound with E substituted for C.

```text
2^133 × ((J × E + U) R^F + (J + U + D × T) W(F, 4) M) ≤ 17 M R^F
```

For example, Lean checks that F = 9, J = 2^48, E = 2^79 + 1,
U = 2^48 + 2^20, T = 2^48 + 2^30 and D = 4 pass despite exceeding
both previous size limits. This example tests the arithmetic only.
For either supported difficulty, T ≥ 4 × 267 × 2^17 and D ≥ 1.
Even at these minima, setting J, E and U to zero cannot make F ≤ 8
pass. This establishes a limit of the bound. It gives no lower bound
on the actual failure probability.

#### Charging only the recipe selected by the first root

`WhirHonestSelectedPool.reciprocal` allows the candidate set to depend
on the initial commitments. Suppose each possible selected set contains
at most E candidates. The probability of a bad reciprocal in the first
attempt is at most J × E / M, even when the sets for different roots
are disjoint.

The commitment program reads only inputs of at most 220 bytes. The
reciprocal request includes the earlier tuple challenge and its
receipt, so its input is longer than 220 bytes. Stopping the commitment
program just before it would read this key therefore recovers the
actual selection. The proof reconstructs the tuple challenge from the
same prefix and counts at most E forbidden reciprocal values. Both
computations use the same oracle as the sampler.

`WhirHonestSelectedTable.test` uses the integer comparison above with
the following choice of E. Let L and R be the lookup table lengths
and let P(j) count padding positions on both sides of entry j.

    E = L + R + 1 + max_j P(j)

The previous test sums P(j) across the registry. The `previous`
theorem proves that all previously passing tables still pass.
`perEntry` and `perDigest` retain the **2^-128** honest completion
failure bound with the corresponding capacity check. Duplicating a
recipe leaves the new maximum unchanged.

For example, the Lean arithmetic check uses two padding counts of
2^79 and a shared contribution of one. At F = 9, J = 2^48,
U = J + 2^20, T = J + 2^30 and D = 4, the test passes with the
maximum and fails with the sum. This example exercises the score
comparison only.

For an arbitrary digest-indexed family, `WhirHonestSelectedCells.calibrated`
uses the sum of the two lookup cell counts in place of the maximum.
Each count is the number of request keys times 2^(layers + 1). This
bound needs no enumeration of digests or common pool of candidate
values. It still requires the seed row, routing, attempt, layout,
difficulty, fuel and combined cost checks. The event is failure to
construct the honest proof for the computed output.

#### Seed equations that read gates

`WhirHonestStableRows.test` checks that a seed equation evaluates to
zero on the seed's auxiliary and gate memory. Coordinate j reads gate
slot ⌊j/4⌋. Below the end of the GKR allocation the coefficients of
all terms at each coordinate must sum to zero. A gate has four
coordinates, so opposite coefficients on two different coordinates
do not suffice. Every slot read must still be absent from the PBS
compiler's multiplication list. Computing the honest output preserves
that list. Changing the terminal queries preserves the allocation and
seed.

`WhirHonestGateSupport.exactTest` characterizes independence from
arbitrary changes in the GKR prefix. If a coefficient sum is nonzero,
adding one to just that memory coordinate changes the expression.
Conversely, zero sums eliminate every changed coordinate from the
evaluation. `WhirHonestStableRows.exactCheck` combines this result
with the PBS exclusion and the equation's zero value. The prefix
test allows arbitrary replacements, which can include changes that
the actual GKR installation never makes.

For example, the Lean check in `WhirHonestStableTable` uses coordinate
8, which reads slot 2. With the first free slot at 1, patching slot 1
passes. Patching slot 2 fails even if its replacement happens to
give the same value. The check is sufficient and conservative.
`WhirHonestStableTable.gain` gives a second example. Two terms at
coordinate zero with coefficients 1 and −1 pass when GKR replaces
slot zero, whereas the earlier check rejected them. A PBS reservation
of slot zero still fails. The seed equations themselves still need
checking because a template can contain an inconsistent equation.

For a finite registry, `WhirHonestStableTable.perEntry` checks each
entry once using the actual number of gates for its wiring.
`perDigest` reserves the worst-case gate count for every entry.
Both check the PBS interval by its endpoints. `preserves` proves
that every template passing the old interval check still passes.
`previous` proves that the earlier maximum-based test implies the
new test. For arbitrary digest-indexed families,
`WhirHonestStableEstimate.cells` uses the lookup cell bound with
the gate list for each digest.

The 267-batch score already forces at least nine scalar attempts at
difficulty 17 or 18. The new calibrated theorems therefore omit the
separate positive fuel hypothesis. They retain the **2^-128** bound
on honest completion failure. This change concerns the prover's
ability to finish and leaves the verifier's soundness bound unchanged.

#### Smaller reservations for digest-dependent wiring

Two additional checks cover designs between the fixed and unrestricted
cases. Both use the same registry and the same honest completion event.

* **Finite wiring patterns.** Each seed has its own finite set of
  patterns. A pattern specifies which digits are hidden and whether
  to skip zero rotations. The digest selects a pattern and supplies
  the digit values, multiplication rows and pads. `WhirHonestWireShape.size`
  proves that varying these data preserves both counts.
  `WhirHonestWireMenu.capacity` checks each permitted pattern once.
  `WhirHonestMenuCompletion.ready` checks the seed equations at the
  largest gate count for that entry. For nonempty sets, `exactRows`
  proves equivalence with checking the equations for each pattern.
  A singleton set per entry gives exactly the earlier fixed test.
* **Always skip zero rotations.** `WhirHonestSkipCapacity.checked`
  sets `skipZero` to true and leaves all other wiring choices to the
  digest. It preserves an already skipping wiring. The schedule uses
  the public controls of the claim. If s of the d rotations are
  skipped, the all-hidden case needs H = 2n(d − s) + n hidden words.
  The `savings` theorem gives the exact decrease from the unrestricted
  reservation, 130ns gates and 136ns rows. Each omitted rotation
  saves 2n hidden words and 4n further rows. The counts include the
  final key switch. When s = 0 the reservation is unchanged.

Each `exactCapacity` theorem proves necessity as well as sufficiency
for all permitted choices when routing reaches every entry. Unreachable
entries still undergo the checks. Both `previous` theorems show that
the unrestricted test implies the corresponding new test. Both
`reliable` theorems retain **2^-128** honest completion failure under
their respective checks. The savings concern circuit capacity. No
change to Rust execution time or to the verifier bound is claimed.

#### Checking only reachable decisions

`WhirHonestReachable` indexes the checks by the digest information
that selects the pair of seed and wiring pattern. A registry may have
unreachable entries. Even for a reachable seed, a pattern that the
selector never pairs with it has no effect on this test. Row data
can still depend on the complete digest.

For a selector that reads a set of b byte positions, `bytes` projects
the digest to those positions. Every assignment extends to a digest,
so there are exactly 256^b keys to check. For example, routing on one
byte gives 256 keys even if it selects just three distinct pairs.
`WhirHonestDecisionTest.projected` proves that the result agrees with
checking just the image of the selector. For arbitrary selectors,
`image` gives a mathematical reference. Constructing the image by
enumerating all 2^512 digests would be impractical.

The capacity test is equivalent to checking the actual allocation
for every digest. Once capacity passes, `exactRows` proves the same
equivalence for the stable seed check using the actual list of PBS
gate slots. No surjectivity assumption on the registry route is
needed. These equivalences concern the checks themselves. An equation
that reads an overwritten slot can still fail the stable check even
if its value happens to be preserved.

`WhirHonestReachableScore` counts distinct candidates in each
selected recipe's pool, including the empty candidate, both lookup
tables and both padding sets. It takes the maximum over reachable
keys. `exactPool` proves this is the least uniform bound on those
cardinalities. `exactScore` proves that using it gives the same
answer as applying the score comparison for every digest.
`previous` preserves every passing finite-pattern test.

`WhirHonestDecisionTest.invariant` equates tests that give the same
digest-indexed design. `completion` retains the **2^-128** honest
completion failure bound. The exact candidate count can cost more
to compute than the earlier size estimate. These Lean results do
not assume a particular Rust registry implementation.

#### Charging scalar exhaustion across all profiles

`WhirHonestProfileTable.ready` keeps the reachable capacity, routing,
seed, attempt, difficulty and layout checks. It needs no list or count
of continuation profiles. For the computed PBS output, `reliable` gives
an honest completion failure probability of at most **2^-128** for
each fixed auxiliary configuration of the checked difficulty.

At a first read, the history fixes the requested oracle input. Even if
two different triples of profile, tag and transcript encode that same
input, the scalar sampler reads the same words starting at the same
offset. It exhausts its fuel in exactly the same worlds
(`WhirHonestProfileSearch.sameStream`). Thus one representative of
the input suffices to bound the conditional failure probability by L.
`search` charges the first observation of each stream across all
profiles, including profiles chosen using earlier replies. It needs
neither injectivity of the encoding nor independence between rounds.

With the notation of the combined bound above, the estimate is now

    J × E / M + (J + U + T) × L + U / M + 15 / 2^133.

The continuation term decreases from D × T × L to T × L. For four
distinct profiles this saves three quarters of that term. The nonce
and reciprocal estimates are unchanged. `WhirHonestProfileEstimate.cells`
also supports the lookup cell bound for arbitrary digest-indexed
families. The integer comparison uses the existing `fits` function
with its final argument set to one, even when all profiles differ.

`WhirHonestProfileTable.previous` proves that every passing reachable
test still passes. As an arithmetic example, `strictGain` checks
F = 9, J = 2^55, E = 1, U = J + 2^20 and T = J + 2^30. The new score
passes and the four-profile score fails. This example concerns only
the integer comparison.

`WhirHonestProfileDecision.exactTest` equates the finite test with
checking the actual design for every digest. `invariant` and
`projected` preserve the result across equivalent representations.
The bound concerns honest proof construction. It leaves verifier
soundness and Rust execution unchanged.

#### Charging only nonce seeds reached during execution

`WhirHonestReachedSeed.search` bounds the probability that a log of
at most T commands touches a 32-byte seed for which all of the first
n nonce trials fail. For difficulty g in {17, 18} and n ≤ 2^64, the
bound is T × miss(g)^n, where miss(g) is the single-trial failure
probability. The limit on n prevents nonce wraparound.

The proof stops just before the first exposure of any trial input for
each seed. Even a partial read counts. The fixed seed length makes the
seed bytes unique at that command, regardless of which transcript
produced them. At this point all trial inputs for that seed are fresh.
The conditional failure probability is therefore miss(g)^n. Taking a
union over commands covers adaptive seed selection and repeated uses
of the same seed. The proof never conditions on the final list of seeds.

`WhirHonestReachedMining.valid` shows that a positive search budget
places the first trial in the log. `WhirHonestReachedReplay.generated`
uses the same log for all four searches. With n = 128 × 2^g trials
per search, `WhirHonestReachedPost.perSeed` bounds the exhaustion
probability at a fresh seed by 2^-184. The four searches together
therefore cost at most T / 2^184 in probability. The command budget is

    T = J + B + 106517 + (2k + 20)(F + 3) + 4 × 128 × 2^g.

The combined completion bound becomes

    (J × E + U) / M + (J + U + T) × L + T / 2^184.

`WhirHonestMeteredScore.exactTest` checks this bound against 2^-128
using integers. There is no separate command ceiling. For T ≤ 2^51,
the new charge is at most the earlier reserve of 1 / 2^133.
`WhirHonestReachedTable.preserves` proves that every configuration
accepted by the earlier test still passes.

With F = 8, J = 2^21, E = 1, U = 2^21 + 2^20 and T = 2^26 + 2^22,
the new score passes and the fixed reserve fails. With F = 9, J = 2^52,
E = 1, U = 2^52 + 2^20 and T = 2^52 + 2^30, the new score passes
above the previous ceiling. These are integer examples in `gain`.
They do not establish the costs of a particular PBS layout. Seven
attempts or fewer cannot pass even at the minimum nonce cost.

`WhirHonestReachedTable.ready` accepts either this test or the
267-batch test. `reliable` proves the 2^-128 honest completion bound for
either case. These are proof budgets. Rust's search and verifier
behavior are unchanged.

#### Choosing one budget across digest-dependent recipes

`WhirHonestMeteredDecision.completion` accepts an arbitrary design.
It needs the capacity, routing, seed-row, attempt, difficulty and
layout checks. For each possible digest, at least one of the 128-
or 267-batch scores must pass for that digest's candidate count.
The caller need not supply a finite route table, an upper bound on
the candidate count or one budget known to work for every digest.

The digest space is finite. Choose a digest with the largest
candidate count. Whichever score passes there also passes at
every smaller count (`smaller`). That fixes the budget for the
whole proof before the oracle is sampled. No probability is
conditioned on the returned digest.

For a finite representation, `exactTest` proves equivalence with
`WhirHonestReachedTable.ready`. `invariant` preserves the result when
two representations describe the same design. `projected` does the
same for a byte projection and the image of its routing function.

### Checking the verifier selected by the transcript

#### Which choices are adaptive?

The [original paper](https://eprint.iacr.org/2025/261) describes
interactive PIOPs, PCS compilation and Fiat–Shamir in Section 2.4 and
Appendix B. Protocol C.1 gives an example of the ordering. The prover
sends a sumcheck polynomial, the verifier draws a challenge, and the
next polynomial depends on preceding challenges. In the original Rust
batch blind rotation verifier,
`snarks/src/fhe_batch_op/batch_blind_rotation.rs` appends the proof
commitment and Hadamard statement before drawing the evaluation point.
Later checks use the sumcheck subclaim and further challenges.
The verifier algorithm is fixed while its inputs and query points vary.

The experimental Protocol 13 verifier also follows a fixed algorithm.
`verify_gkr_with_hash` in `snarks/src/packed_pbs/canonical/classical.rs`
checks profile and hash-suite identifiers. `verify_deferred_gkr_inner`
in `canonical.rs` derives stage claims from earlier verification steps.
In the shared multi-root WHIR path, `pcs/src/whir.rs` absorbs the round
root, draws an out-of-domain point, absorbs the evaluation, checks the
nonce and draws query indices from the resulting transcript.

The Lean honest construction additionally packages transcript-dependent
data into a new `Fixed` value. `WhirHonestRequery.spec` rewrites selected
terminal queries, `WhirHonestQueryFixed.fixed` specializes the registry
and wiring, and `WhirHonestReaderFixed.fixed` configures readers from the
recorded observations. A fixed Rust algorithm does not imply that one
Lean `Case` describes all these executions. Conversely, arbitrary case
selection grants choices beyond the documented Rust interface.

The relevant proof obligation is to account for the paths allowed by
the fixed verification rules, including a prover that tries different
messages using the same oracle. The general selector bound below is
one way to study that issue. Its unresolved numerical estimate alone
does not establish a weakness in the original protocol.

#### A fixed algorithm for the Lean experiment

`WhirHonestQueryPhases.exact_schedule` reconstructs the producer's
choice of job and the stage reader tape from four initial digests,
the producer log and the stage log. Replay uses the responses already
recorded. `WhirHonestQueryState.exact_state` adds four pairs of tree
descriptors and commitment digests. The state contains no verifier
function, registry, wiring or response function supplied by a caller.
The fixed inputs still include the recipes and the rule for generating
proof fields.

`WhirHonestQueryRule.verifier` checks the original degree, routing and
size guard before making any request. It retains the original machines,
table inputs, context and limits. On a passing guard, `checked` proves
that the entire ordered observation list and acceptance decision agree
with the earlier selector and verifier. On a failing guard the new
algorithm rejects immediately. `WhirHonestRuleRisk.same` identifies the
two false-acceptance events on every response function, even on failed
producer and sampler paths.

For any state t fixed before oracle sampling, `fixed_state` bounds the
probability of **both** reaching t and accepting an incorrect result by
2⁻⁸⁰. This is a joint probability. It gives no such conditional bound
given t. For a predetermined finite set of states, `shortlist` charges
the number of states times 2⁻⁸⁰. The live algorithm can reach many
states. The direct argument below avoids summing over the possible
states. The experiment includes the modeled producer and sampler.
Its scope excludes arbitrary proofs submitted to the Rust verifier.

#### Choosing the PBS claim after the primary run

There are two different choices. The preparation can choose a verifier
configuration from oracle replies. Once the primary run returns its
parent, the observer can choose **any PBS claim registered in that
parent's circuit**, even after seeing the transcript.

`WhirHonestAdaptiveClaims.simultaneous` bounds the probability that a
completed primary run has even one incorrect registered claim. The
extracted circuit equations hold before the proof introduces the claim.
Applying `WhirPbsRelation.correct` to those equations works for every
registration at once. No factor for the number of claims enters the
bound. Registration still matters. The theorem says nothing about a
claim whose chain and switch computations are absent from that circuit.

Fix the lookup setups, dimensions, proof-of-work flag and input digests.
The selection may change the fuel, attempts, mode and stages. Write
`b` for the primary history limit and `q` for the combined command
budget. The failure event requires completion within `b` and actual
preparation plus primary cost at most `q`. The following results concern
the modeled primary program on one shared random oracle.

* `WhirHonestClaimBudget.cleanLimit` gives a joint bound of 2⁻⁸¹ on
  failure **and** a clean preparation trace when `q = 19 * 2^42` and
  `b * n ≤ 2^140`. Only observed reads and hashes must avoid the
  reserved input domains. The bound does not condition on cleanliness.
  `WhirHonestLocalScope.freeze` replaces restricted replies with those
  from a fixed reference oracle. On a clean run this preserves the
  result and cannot increase cost. Other paths may read restricted inputs.
* `coveredChoice` allows unrestricted preparation on runs where one of
  M fixed guarded programs produces the same selection at no greater
  cost. The bound is M times `WhirHonestWideOpening.price pow18 q b n`
  for `q ≤ 2^128`. The matching program may depend on the run. For an
  unconditional guarantee, also account for any uncovered failures.
* `finiteMenu` bounds the union over M fixed configurations directly.
  The chooser may inspect the entire oracle. Only primary cost matters
  and the price uses `q = b`. For two configurations, `binary` gives
  2⁻⁸⁰ at `b = 19 * 2^42` and `b * n ≤ 2^140`. This loss pays for
  choosing a configuration, regardless of how many claims it registers.

For the original outer verifier, `WhirHonestOuterClaims.acceptedClaims`
bounds the probability of acceptance without a certified parent by
2⁻⁸¹. The hypotheses are `commands l u + budget l + u.base.budget ≤
19 * 2^42` and `u.base.budget * u.base.n ≤ 2^140`. The fixed package
and recipes determine the collector. On acceptance the selected primary
run completes, and outside the exception every PBS claim registered at
its returned parent is correct. Acceptance supplies positive group
counts and the collector already satisfies the domain restrictions.
This argument uses the shared-oracle machine proof and adds no generic
Fiat–Shamir axiom. The earlier fixed-claim result follows below.

#### Adaptive preparation that reads reserved inputs

`WhirHonestBranchRisk` derives a family of guarded programs directly
from a terminating `OracleProgram`. First append the configuration
selection to the preparation. A branch now ends with the selected
configuration, so differences in discarded output fields need not
distinguish branches. At a reserved read or hash, consider the remaining
program for each possible reply of the specified length. The width is
the number of **distinct remaining programs**. Equality here is equality
of Lean programs. Two different programs that happen to output the same
configuration on one run can still count separately.

Multiply the widths at reserved requests along the actual path to get
`count`. Allowed requests have factor one. `WhirHonestBranchCode.factor`
bounds the width by the size of any finite type through which the
continuation factors. For example, using a digest solely to decide
between two programs costs at most one bit. Keeping all 64 bytes can
make the bound vacuous. Repeated requests can be charged more than once.

`WhirHonestBranchReplay.exactReplay` constructs an index strictly below
that product. A guarded program using the index recovers the selection
on the same oracle. Its cost is exactly the number of allowed reads and
hashes. The index supplies reserved replies and starts supply no data.
This is a proof construction. The actual prover does not enumerate
replies or skip any commands.

Write F for completion within the primary history limit b with an
incorrect registered claim, where the allowed preparation reads and
hashes plus primary cost fit q. `includes` proves that F contains the
previous failure event at the same budget. For q ≤ 2^128, `bounded` and
`residual` give

```text
law (F ∩ {count ≤ M}) ≤ M * price pow18 q b n
law F ≤ M * price pow18 q b n + law {count > M}.
```

For q = 19 * 2^42 and b * n ≤ 2^140, `bits` bounds the first expression
by 2^-(81-d) when M = 2^d and d ≤ 81. No independence of the choices
is assumed. The first bound is joint, so using it for all failures
requires accounting for the tail.

There is also a bound with **no tail event or preparation guard**.
`WhirHonestTreeRisk.bound` gives

```text
law F ≤ size pre choose * price pow18 q b n.
```

`WhirHonestBranchTree.tree` computes the family size recursively on the
projected program. A return has size one and a start preserves size.
At an allowed request, take the maximum child size over all replies.
The guarded program observes the reply and can reuse the same indices
in different children. At a reserved request, sum child sizes over
distinct remaining programs. The index selects both the child and its
local index. For example, a chain of r reserved stop-or-continue tests
with a single immediate return on each stop and one terminal return
has size at most r + 1. Multiplying two choices at every visited test
could instead charge 2^r on the longest path.

The tree may include infeasible combinations of replies, so this size
is an upper bound. The result does not promise a useful security level
for every program. It still fixes the setup, dimensions, flag and
digests and requires the primary and combined budgets. It does not
extend the model to arbitrary Rust proof submissions.

#### Removing infeasible paths and counting compatible configurations

Two further bounds use the fact that the preparation and the verifier
read one shared oracle. Both apply to a terminating preparation projected
to its chosen verifier configuration. They preserve the same setup,
dimensions, proof-of-work flag and input digests.

**Pruning during replay.** `WhirHonestFeasible.trim` starts with a set
of worlds S. At each read or hash it keeps worlds selecting the same
remaining program, even if their raw replies differ. It redirects
impossible choices to a feasible one and drops a request if all
remaining continuations coincide. A subtree with a constant selection
can return that selection immediately. For every world in S, `replay`
proves that the selection is unchanged and neither the number of
retained reads nor the observed branch product increases.

`WhirHonestFeasibleRisk.accepted` uses the set of worlds where the
primary run completes within both original budgets. This yields an
unconditional bound on F using the tree of the pruned preparation.
The set includes every failure in F. There is no conditioning on
acceptance and no need to assume that an accepted claim is correct.
For arbitrary S, `bits` bounds a joint event that also requires
membership in S and the specified branch limit.

**Counting possible configurations directly.** Fix all allowed streams
in a world w and vary all reserved streams coherently. Let O(w) be the
set of distinct configurations the preparation can now return.
`WhirHonestViewOptions.possible` proves this characterization exactly.
Define M as the largest size of O(w). A guarded selector sees the same
allowed replies throughout each such set of worlds and can provide only
one configuration there. Conversely, `WhirHonestViewScan.exactView`
recovers O(w) from allowed reads. Enumerating its elements gives a
family of M guarded selectors. `WhirHonestViewRank.necessary` and
`exactSize` prove optimality for families covering the selection on
every world, without a query cap. This does not assert a lower bound
on the security error or on the cost of other proof methods.

An allowed input is essential if changing just that stream can change
O(w). Let E count these inputs. The scan reads a finite prefix of each
essential stream at most once and stops once O(w) is determined. The
prefix length comes from the finite set of possible preparation logs.
Each read counts as one oracle command regardless of byte length.
The construction is noncomputable and serves only in the proof.
`WhirHonestViewOverlap.equivalent` proves that programs returning the
same configuration in every world have identical O and E. In particular,
`noExtra` proves this for replacing a stream read within offsets 0
through 63 by the corresponding slice of an earlier digest at that
input. The shared machine uses the first 64 stream bytes as its digest.

For E + b ≤ 2^128, `WhirHonestViewRisk.automatic` gives

```text
law {primary completes within b with an incorrect registered claim}
  ≤ M * price pow18 (E + b) b n.
```

This bound has no cap on the original preparation's command count.
When E + b ≤ 19 * 2^42, b * n ≤ 2^140 and M ≤ 2^d for d ≤ 81,
`bits` gives 2^-(81-d). If varying reserved streams never changes the
configuration, `independent` gives 2⁻⁸¹ even if those streams are read.
The family size cannot exceed the original tree size, by `treeLimit`.
The scan can still cost more than a single execution path because
different paths can consult different allowed inputs. In that case
the path bound may be tighter. Large M can still make the result
vacuous.

#### Counting only configurations that reach primary completion

A rejected primary run cannot witness an incorrect registered claim
at a returned parent. Let L be the worlds in which the selected primary
program returns a parent within b commands. `WhirHonestLiveCheck.check`
returns the configuration on L and `none` elsewhere. `exactCheck` proves
this using the observed primary length and result. It never tests claim
correctness. The definition of L uses primary completion, which can
precede further rejection by the outer verifier.

For any guarded observation program g with result y, form the set of
configurations selected on worlds in L where g returns y. Let K be its
maximum cardinality over reachable y. For the fixed observation g,
`WhirHonestLiveMenu.exactSize` proves K is the minimum family size needed
to recover every completing selection. Every result in this section
bounds the joint probability of primary completion with an incorrect
registered claim. No probability is conditioned on completion.

There are two useful choices for g.

* Reuse the earlier scan of the preparation p. The read cost stays
  unchanged and K cannot exceed the earlier M.
* Scan the possible outputs of `check` and discard `none`.
  `compatible` identifies the remaining configurations exactly with
  those on completing worlds that agree on all allowed streams.
  `optimal` proves that no family of guarded selectors covering L can
  use fewer members. The scan may need more reads because the
  completion decision can depend on additional streams.

`WhirHonestLiveCheck.comparison` proves the ordering of both family
sizes and M. The optimality statement concerns complete coverage,
without a query cap. For the second scan, `WhirHonestLiveRisk.unique`
gives 2⁻⁸¹ if completing worlds with the same allowed streams always
select the same configuration, the scan's essential input count plus b
is at most 19 * 2^42 and b * n ≤ 2^140. Rejected worlds can select
arbitrary configurations.

#### Trading coverage for exact residual probability

For fixed g, a policy retains up to r configurations for each result y.
Choose a replay limit q ≤ 2^128. The residual consists of worlds in L
where either the selected configuration was omitted or the cost of g
plus the actual primary cost exceeds q. In the shared-oracle model,
`WhirHonestLiveTrace.mass` computes the residual probability from
feasible joint logs of g, preparation and primary verification. Each
log contributes 256^(-c), where c counts distinct shared byte
coordinates. The log includes preparation to determine the event,
while only g and primary verification are charged to the replay limit.

```text
score = r * price pow18 q b n + law residual
```

`WhirHonestLiveOptimum.risk` bounds failure by the minimum score for
any fixed guarded g. `attained` proves the minimum exists. There are
finitely many distinct residual log sets, and retaining more than K
configurations cannot improve the bound. This is a noncomputable proof
construction. It does not enumerate transcripts during verification.

Using the original scan, `automatic` needs no upper bound on its cost.
Over-budget completions are accounted for in the residual. `previous`
proves the minimum is no larger than the earlier bound whenever its
budget applies. A large residual can still make the bound uninformative.

For example, set q = 19 * 2^42 and assume b * n ≤ 2^140. If keeping
one configuration per observed result leaves residual mass at most
2⁻⁸¹, `rare` bounds the score by 2⁻⁸⁰, regardless of the number of
omitted configurations. This example requires a bound on their total
omitted completion mass. It does not assert that any particular
implementation achieves that mass.

#### Adaptive PBS output bound for the outer rule

Let `Q = commands l u + budget l + u.base.budget`. For any layout with
`Q ≤ 2^46` and `Q * u.base.n ≤ 2^140`, `WhirHonestOuterRisk.risk`
proves

```text
law {w | incorrect u ∧ value (verifier u recipes space aux l fields) w ≠ none} ≤ 2^-81.
```

Here `verifier` is the original `WhirHonestQueryRule.verifier`.
The probability is over one shared random oracle. The claim and
recipe family are fixed before sampling. The chosen state may depend
on the oracle. Preflight rejection is included, and acceptance itself
implies positive group counts. The theorem needs no shortlist, pool
coverage, successful sampling, or premise that the output is correct.
`WhirHonestOuterCost.collector` bounds both commitment passes for every
layout. Row contents can depend on the first digest while the cost of
hashing each row stays fixed.

The public result follows from the compiled circuit equations and gate
checks. `WhirHonestAdaptiveOutput.installed` proves registration for
every decoded state. `WhirHonestOuterGate.sound` applies
`WhirPbsRelation.correct` directly to the recovered circuit witness.
The two table measurement conclusions are separate, stronger claims.

`WhirHonestOuterRun.reindex` proves equality of the primary programs
at different analysis budgets. An outer acceptance supplies a completed
primary run within `u.base.budget`. `WhirHonestOuterTransfer.transfer`
includes the collector's commands in the joint run. The additional
digest reads of the outer wrapper remain in the full call count
`commands l u + budget l + 2 * u.base.budget`. They are unnecessary
for this implication from acceptance to a completed primary run.
The combined limit must be checked separately from base preflight.

`WhirHonestOuterSelector.selector` transfers the bound to the earlier
selector. For the standalone layout, the middle term in Q is 262140.
`threshold` proves the corresponding integer inequality on accepting
logs at 81 bits.

#### Soundness of the separately installed package

`WhirHonestInstalledRisk.risk` bounds the probability of accepting an
incorrect PBS output in `WhirHonestQueryRisk.violation` by **2^-81**.
It applies to all layouts when the following two inequalities hold.

    Q_inst ≤ 2^46
    Q_inst × u.base.n ≤ 2^140

Here Q_inst equals Q above when the first group excludes the gate row.
Otherwise it equals Q plus the command cost of hashing the first group
once more. This costs 65,535 tree hashes and at most one bound-root hash.
`WhirHonestInstalledRisk.early` gives the original Q bound even when the
first group includes multiplicity rows, provided it excludes the gate row.

The installed package uses the selected job and the live oracle. The
original `WhirHonestOuterSelector.installed_bound` charged for producer
retries and scalar sampling failures. The direct proof works for every
producer outcome. `WhirHonestInstalledJob.digest` recovers the job key
from the first commitment even on a failed producer attempt.
`WhirHonestInstalledTape.replay` shows that both the live and recorded
samplers select the same payloads, including defaults on failure.
Consequently no candidate pool, positive fuel or successful sampling
premise is needed for this soundness bound.

The gate data depend on a preliminary digest computed with a zero gate
row. When the gate belongs to the first group, that group's final digest
can change. `WhirHonestInstalledRoots.exactRun` accounts for both
computations in the proof. `WhirHonestInstalledState.exactState` proves
that decoding the collected observations gives exactly the installed
package. The additional commands are part of the analysis of this
experiment and do not change the Rust verifier.

#### Using the verifier's own circuit-size check

The public PBS bounds above can drop the separate assumption on the
product of the combined command count and the number of equations.
The stronger results in `WhirHonestWindowOutput` are

| Theorem | Experiment | External numerical condition | Incorrect acceptance |
| --- | --- | --- | --- |
| `outer` | Original outer rule | Q ≤ 2^46 | ≤ 2^-81 |
| `selector` | Earlier selector | Q ≤ 2^46 | ≤ 2^-81 |
| `installed` | Separately installed package | Q_inst ≤ 2^46 | ≤ 2^-81 |

Let B be the original verifier budget and n the equation count. The
linear challenge contributes a term proportional to the number of fresh
attempts times n. Preflight already checks B × n ≤ 2^140. A rejected
preflight cannot contribute to the incorrect acceptance event.

The collector can adapt its length to earlier oracle answers. Its
framing rules exclude the linear challenge key. For any accepted run
the primary verification suffix has at most B commands. At each index
in this suffix, `WhirHonestWindowExposure.adaptive` replays preparation
and the joint computation up to that index. The first read of the key
still samples a fresh value. `WhirHonestWindowTrials.suffix` places the
first read within the B indices. This changes the linear candidate
charge to B × 2^33 × n divided by the quartic field size. The cache
terms and other challenges retain the full combined command count.

`WhirHonestWindowOutput.threshold` gives the finite-log criterion for
the earlier selector. `WhirHonestWindowCalls.same` identifies the wrong
output event of the modeled selection program with that of the
separately installed package. Its `threshold` theorem proves the
corresponding integer inequality for the installed experiment.
The full wrapper costs are bounded by Q + B for the original rule
(`WhirHonestLayoutCost.calls`) and Q_inst + B for the installed program
(`WhirHonestWindowCalls.total`). The table report theorem below also
uses the verifier's own circuit-size check.

#### Applying adaptive Fiat–Shamir results

The useful change of proof is to charge the first challenge that can
rescue a false claim. For example, once a prover has committed to a
sumcheck polynomial whose implied claim is false, count the challenge
points where the discrepancy vanishes. The next polynomial may depend
on that point. There is no need to enumerate all later polynomials.

[Chiesa, Manohar and Spooner, Definitions 8.3–8.4](https://eprint.iacr.org/2019/834)
make the distinction precise. For a false instance, the empty prefix has
bit zero, every prover message preserves zero, and a completed zero
transcript rejects. At each zero prefix before a verifier move, the
chance of a transition to one must be bounded. This bit classifies a
prefix for the analysis. It need not encode the verifier's full state.

[WHIR §§5.1 and 5.2.1](https://eprint.iacr.org/2024/1586) give state
functions for the proximity protocol. [Block et al., Theorem 3.15](https://eprint.iacr.org/2023/1071)
give a classical adaptive bound of Q ε_rbr + 3(Q² + 1)/2^κ for their
BCS transform. Here Q counts oracle queries, κ is the oracle output
length in that transform and ε_rbr bounds escape at a round.
The joint probability in `fixed_state` cannot supply ε_rbr. See also
[Block and Tiwari, Appendix A.2](https://eprint.iacr.org/2024/1161).

The [CslibFrontier Lean theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Crypto/Protocols/BCS/ROM/Soundness.html)
formalizes a two-channel BCS game with its own concrete loss. Using it
would require proving that the shared SHAKE stream, partial reads,
Merkle queries and nonce retries implement that game with an explicit
query budget. The existing `WhirMachinePrefixes.Checks` and
`WhirCandidateLedger.Local` already express local obligations for the
shared oracle. The next protocol-specific step is to give an invariant
for the combined PBS, lookup and WHIR checks, prove that false acceptance
requires leaving it, and count the fresh assignments that permit each
transition. Replaying an earlier read supplies no fresh randomness.
Neither the paper's formula nor the external Lean theorem is assumed
in the current bound.

#### Which choices require an adaptive argument?

Adaptive statement soundness lets the prover choose the statement after
oracle queries. Fixing the PBS statement removes that choice. It still
leaves the prover free to explore several continuations of a transcript.
For example, with grinding enabled, [the WHIR prover](../pcs/src/whir.rs)
appends a successful nonce in `grind_pow` before sampling coset indices.
`verify_pow` checks the submitted nonce against the seed and difficulty.
It does not require the first valid nonce. Two valid nonces therefore
give two candidate prefixes even for the same statement. The honest
prover need not explore both. A soundness proof must allow that choice.

The distinction matters when choosing a proof technique. Repeating an
identical oracle input returns the same answer. A state restoration game
can give fresh verifier randomness at the same prefix.
[Holmgren, Theorem 1.2](https://opencryptology.org/2019/1261) separates
these guarantees for public-coin interactive proofs. This explains how
a generic reduction can impose extra obligations. It does not establish
a separation for HasteBoots.

One alternative way to supply a round bound is
[Block et al., Theorem 1.1](https://opencryptology.org/2023/1256).
For a special-sound IOP it gives error at most
`(k_i - 1) / |C_i|` in round i. Using this route would require proving
that a tree of accepting continuations with the prescribed numbers of
distinct challenges implies a true statement. A bound on a single
completed transcript does not prove that property. Even with this
tree argument, the shared-oracle implementation obligations above
remain. The direct proof below instead counts fresh inputs. Honest
nonce exhaustion is a separate completion event.

#### Nonce search after adaptive state selection

`WhirHonestNonceState.fresh` proves that the entire `collectState` program
leaves every nonce trial input untouched for every 32-byte seed.
`WhirHonestNonceScope` distinguishes the 51-byte trial format from longer
requests and from the field receipt prefix. `WhirHonestNonceSampler`
covers both production branches, lookup retries, GKR and stage sampling.
`WhirHonestNonceRoots` covers leaf hashes, internal nodes and bound roots
in both commitment passes, including rows selected by an earlier digest.

Choose any transcript as a function of the resulting state and draw
the seed on the same oracle. Let K be any predicate of the state and
seed, b be 17 or 18 and q be at most 2⁶⁴. `WhirHonestNonceLaw.state`
proves the exact identity

    Pr[K and all q trials miss] = Pr[K] × (1 − 2⁻ᵇ)^q.

This includes zero-probability selections and the entire nonce cycle.
The proof fixes the bytes seen by the collector and seed request, then
shows that replacing them leaves the miss event unchanged. It does
not require a fresh seed or a bound on the number of possible states.
`WhirHonestNonceMode.mixture` allows the state and seed to choose
between 17 and 18 bits. The failure probability is the sum of the two
miss probabilities weighted by the actual selection probabilities,
with a separate fixed cap for each difficulty.

The exhaustion identity above starts the seed request immediately after
collection. The following coset result also allows intermediate calls.

#### Coset queries after adaptive preparation

`WhirHonestCosetFrame` checks two bytes of the actual encoded inputs.
The initial protocol frame starts with zero, unlike the Merkle inputs
and field receipts. The final byte of the label “WHIR coset queries v1”
is 17 bytes from the end of the request, before two eight-byte integers.
At that offset the scalar, child seed and checkpoint inputs all differ.
`WhirHonestNonceState.domains` checks the complete state collector.

`WhirHonestCosetSteps` then allows the collected state to select a
protocol, a profile and a sequence of framed appends, byte challenges
and checkpoints starting from `NativeTranscript.new`. The sequence can
branch on the responses. Its reads are shorter than the later coset
request. The state, resulting transcript and seed can select both the
difficulty and the search limit. `WhirHonestCosetSearch.history`
includes the seed request and every nonce trial up to the first winner
or exhaustion. None exposes the coset input.

`WhirHonestCosetLaw.uniform` gives the exact uniform distribution with
replacement for t draws of at most 64 bits each, jointly with any
selection on the returned state, transcript, seed and optional nonce.
To analyze successful mining, require a present nonce in that selection.
`agreement` allows the set of agreeing positions to depend on the
entire log before sampling. If its density is at most a on retained
paths, the probability of retaining the path and hitting the set on
every draw is at most the retention probability times aᵗ.

`WhirHonestCosetCollision.collision` discharges the density bound for
two distinct polynomials of degree below k on distinct evaluation
points. The pair and the points can depend on the entire preceding log.
For L positive lanes per coset and a bijective layout, at most
⌊(k − 1)/L⌋ complete cosets agree. With M cosets, the probability of
retention and agreement at every sorted, deduplicated query is at most

    Pr[retention] × (⌊(k − 1)/L⌋ / M)ᵗ.

This covers one coset vector. Applying it to false acceptance still
requires showing which comparisons are fixed before the queries.
An arbitrary received word need not be a low-degree polynomial.
The intervening steps exclude arbitrary hash probes and reads outside
the framed sequence.

#### Bounds for the Lean selector

`WhirHonestQuerySelector.program` runs the producer and stage readers,
installs the selected package and recomputes the four commitments.
For every layout, `WhirHonestLayoutCost.bounded` shows that even a
fallback keeps the original PBS claim and verifier budget. When the first
group excludes the gate row, `WhirHonestStreamEarly.actual` identifies
the result with the writer's installation for every sampling outcome.
Neither step assumes that the claimed output is correct.

`WhirHonestSelectedVerifier.audit` runs a selector and then the statement
verifier on the same response function. For the query selector,
`WhirHonestLayoutCost.total` bounds the combined command count by
`commands l u + budget l + 2 * u.base.budget`. The middle term pays
for recomputing commitments and is 262140 for the standalone layout.
`WhirHonestLayoutCost.calls` proves the same upper bound for the
outer verifier, which can reject immediately on a failed preflight.
Neither command count requires the two passes to produce the same root.

For any selector, `exact_risk` sums the ideal probabilities of accepting
logs with an incorrect PBS result. A log observing d distinct byte
coordinates contributes 256⁻ᵈ, including any coordinates shared between
selection and verification only once. Let M be the largest such d, or
zero for an empty set of logs. `WhirHonestQueryRisk.exact_test` proves
that the ideal risk is at most 2⁻ᵇ exactly when

    2^b * sum over incorrect accepting logs of 256^(M - d) <= 256^M

This finite test may be expensive to enumerate. No 80-bit result for
the adaptive installation follows without a bound on the sum or an
independent estimate of selection bias. `transfer` retains the excess
from selection, and `bytes` isolates the additional response-law loss.
For the writer's installation on all worlds, `WhirHonestQueryRisk.compare`
adds the sampling failure estimate to the selector's false-acceptance
probability. This covers any discrepancy on failed draws.

### Isolating the response distribution for the whole run

`WhirStatementMiner.machine` allows any probability measure μ on shared
response functions. Its comparison uses the accepting traces of one
program covering preparation, the framed seed request, nonce search
and verification. All traces include the earlier failed attempts.
`fixed` uses exactly the specified retry cap. `lifetime` covers arbitrary
stopping rules by comparing a full nonce cycle, since any first winner
must occur in that cycle.

For each accepting trace L, C(L) is the event that the response function
agrees with every distinct observed byte. `WhirAcceptTransfer.stream`
proves that the comparison uses stream coordinates only. Hash requests
use the same bytes, including on repeated or overlapping reads. Write
w(L) for the ideal probability `256^(-number of distinct bytes)`.
`WhirPathFactor.exact` proves that μ(C(L)) equals w(L) times the product
R(L) of the conditional byte probabilities divided by 1/256. A prefix
of zero μ-mass gives a zero product, with no positivity assumption.

For any nonnegative ρ and ideal bound B, Lean proves all three upper
bounds below and takes their minimum. The machine theorem uses
`B = 2^-80`.

* `B + WhirByteTransfer.loss` charges shared byte transitions once
  across the accepting traces.
* `ρ × B + Σ_L max(0, μ(C(L)) − ρ × w(L))` charges only excess mass
  on accepting traces.
* `ρ × B + μ(acceptance and R(L) > ρ)` allows an exceptional set of
  accepting traces. The product accounts for increases and decreases
  on the same trace.

All three comparisons use accepting traces without evaluating which
ones lack witnesses. At the ideal law and ρ equal to one, the minimum
is exactly B. The argument gives no small numerical loss for a concrete
hash. In particular, an information-theoretic comparison can be loose
for a deterministic function.

For the stronger event of missing a joint certificate,
`WhirMinerAudit.exact` proves equality with the failure event for a
retry cap determined by the preparation log and clipped to one cycle.
`mass` gives its exact probability under any response law. This
comparison retains the joint verifier's extra reads.

### From the framed seed to the ordered query vector

`WhirGroundQueries.mine` samples the 32-byte seed from the transcript
and tries successive 64-bit nonces starting at zero. It stops at the
first passing digest or returns no nonce after q attempts. The seed
read and grinding digests use the same random oracle. Lean proves
that each returned nonce passes the configured predicate and is less
than q. The simultaneous guarantee in `complete` applies even when
the starting transcript depends on the tape.

For a fixed starting transcript, `exact_failure` gives the exact
exhaustion probability `(1 - 2^(-b))^q` for q at most `2^64` and
b equal to 17 or 18. This holds for every transcript length.
Even if the framed seed request is 51 bytes long, it differs from
the 51-byte grinding input. At zero-based offset 10 the request has
frame kind 2 and the grinding input has the last byte of
`WHIR-POW-v2`. The proof also checks that appending the nonce and
requesting coset queries uses an input absent from the entire search
log, including the original seed read.

`WhirGroundLaw.joint` proves a distributional identity. Select any
subset of the successful seed and nonce pairs. For every event on
the ordered vector of t coset indices, the probability of retaining
a pair and observing the event equals the probability of retaining
a pair times the event's probability under t uniform draws with
replacement. The identity includes a zero probability of retaining
a pair. It needs no lower bound on grinding success.

`WhirGroundAgreement.far` allows each reachable successful pair to
specify a different agreement set. If each set covers at most a
fraction a of the coordinates, the probability of returning a nonce
and opening only wholly agreeing cosets is bounded by

```
(1 - (1 - 2^(-b))^q) × a^t.
```

Sorting and deduplicating the openings preserves the exponent t.
The rounds audit checks the case of 128 draws where the winning pair
can select any 16 of 32 positions.

The exact query law concerns a fixed starting transcript and this
search program, which does not inspect the coset queries when choosing
a nonce. A selector that probes those bytes first needs the separate
adaptive search bounds. The probability of finding a passing nonce
alone does not imply that subsequent queries are unbiased.

### Adaptive starting transcripts and partially read query words

`WhirSequentialQueries.sequential` removes the fixed starting
transcript restriction for sequential framed operations. Start from
`NativeTranscript.new`, append messages, draw challenge bytes and
take checkpoints. Later actions and messages can depend on earlier
replies. For any finite sequence of these actions, Lean derives both
the exact grinding exhaustion probability and the uniform ordered
query law above. The proof needs no separate freshness promise.

The length argument in `limits` and `safe` uses the input length L
of the resulting transcript. Every earlier response in this sequence
has an input longer than 51 bytes and shorter than L + 41 bytes. A
checkpoint adds only 34 bytes to the current input when it requests
its digest. The next seed request has length L + 41, the grinding
inputs have length 51, and the next coset request is at least L + 41
bytes long. `uniform` and `failure` also apply to other programs for
which these inequalities hold.

For arbitrary prior oracle programs, `WhirPriorQueries.adaptive`
computes the joint probability of returning a nonce and opening only
agreeing cosets. The program chooses its transcript after any number
of reads on a finite path. The agreement set may depend on the whole
log up to and including grinding. Sum over successful paths, multiplying
each path's probability by the product of its per-draw agreement
probabilities. Sorting and deduplication leave this event unchanged.

Each draw uses an eight-byte little-endian word. For each previously
read byte of the selected query input, fill in the observed value.
Digest queries expose the same first 64 bytes. Complete the remaining
bytes uniformly, apply the index mask and count the fraction of
completions landing in the path's agreement set. `WhirPartialQueries.posterior`
proves the product formula. `cost_before` shows that only observations
made before grinding need to be filled in.

Two simpler estimates follow.

* For masks of at most eight bits, a known draw outside the agreement
  set makes success impossible. Otherwise the exact product is
  `a^f` for agreement fraction a and f draws whose first byte remains
  unread. For wider masks, counting only draws with all relevant bytes
  unread gives an upper bound.
* For a mask of d bits, a previously read byte at zero-based word
  offset j contributes `min(8, max(0, d - 8j))` bits. Repeated reads
  count once. With k bits exposed in a word, `WhirQueryBits.capped`
  bounds that word's factor by `min(1, 2^k × a)`. If the total over
  all words is at most K on each successful path and a bounds every
  path's agreement fraction, `adaptive_bits` bounds joint success by
  the grinding return probability times `2^K × a^t`.

For arbitrary prequeries the exact grinding return probability can
change. `WhirPriorQueries.completion` still bounds exhaustion by
`2^-128` at the simultaneous limits for all seeds. These results
use the shared random oracle and the modeled bounded nonce search.

### Multiple rounds on one shared oracle

`WhirRoundSequence` starts from a new transcript and carries it across
a fixed finite schedule. Each round fixes the grinding difficulty
(17 or 18), index width (at most 64 bits) and draw count. Messages
and intervening sequential transcript operations can depend on earlier
results. The proof of `fresh` allows the same grinding seed to occur
again. Each coset request still has a fresh oracle input.

The model budgets `385 × 2^b` attempts per search. For each difficulty,
the probability that *any* 32-byte seed exhausts that budget is at
most `2^-129`. Taking the union over both difficulties gives one
`2^-128` bound for all schedules together, with no factor for the
round count (`WhirRoundCompletion.simultaneous`). This is a proof
budget. It does not change the Rust search.

The stopping program returns no result on exhaustion. An auxiliary
program continues with nonce zero on that branch alone.
`WhirRoundDistribution.exact_history` proves the auxiliary program's
full ordered history has the law of independent uniform vectors
sampled with replacement. For any event E on those histories,
`stopped_history` proves

```
P(success and E) ≤ P(ideal E) ≤ P(success and E) + 2^-128.
```

These probabilities are unconditional. Conditioning on success of
later rounds could change the distribution of earlier draws.

`WhirRoundProduct.stopped_product` bounds the probability of
completion and agreement in every round by the product of
`rate(round)^count`. The agreement set may depend on the earlier
state and the current seed and nonce, and must be fixed before
the current coset request. The rate is the supremum of its
fraction of the index domain over those inputs. A useful numerical
bound still requires controlling that fraction. For example, two
rounds with rates at most one half and 128 draws in total give
an upper bound of `2^-128` on this event. Checking the sorted
unique indices preserves the event, so repeated draws still count
in the exponent. This bound covers the query agreement test alone.

### Four auxiliary fold checks with concrete agreement counts

`WhirRoundGuarantee` applies the shared-oracle proof to
`round7Aux4M15C128Schedule`, after any scheduled prefix. Each round
uses the checked Goldilocks generator at the corresponding domain
shift. The block table, fold challenges and target may depend on
the earlier state and the current seed and nonce. They must be fixed
before that round's coset request. The proof allows arbitrary block
tables and either grinding difficulty in each round.

`wide_guarantee` bounds the probability of exhaustion or a violation
in any of the four rounds by `2^-128`. Outside that event, every
round whose sampled blocks pass has at least the indicated number
of passing blocks across its entire domain. Its target also equals
the fold of **every** source table within the indicated error limit.
A block counts as erroneous if any lane differs from the source's
encoding. A source can be chosen after seeing all queries.

| Round | Blocks | Draws | Error limit | Minimum passing blocks |
| --- | ---: | ---: | ---: | ---: |
| 1 | 32,768 | 106 | 5,722 | 13,914 |
| 2 | 8,192 | 78 | 1,534 | 2,558 |
| 3 | 4,096 | 47 | 466 | 594 |
| 4 | 8,192 | 34 | 503 | 567 |

For a wrong target and a source with at most E erroneous blocks,
`WhirRoundFold.card` bounds passing blocks by `E + 2^d - 1`, where
d is the number of remaining variables after folding. Outside the
errors, each passing block forces a root of a nonzero polynomial.
The proof bounds the probability of sampling only passing blocks
when their count is that small. It charges each round at most
`2^-131` and adds the four probabilities. The regression checks that
increasing any listed E by one exceeds that round's allocation in
this estimate. Using E equal to 1/64 of the blocks in each round,
`narrow_guarantee` gives a combined bound of `2^-183`.

Both bounds include grinding exhaustion. `WhirRoundTail.sharp`
tightens the shared bound at the existing `385 × 2^b` budget to
`2^-298` using `exp(-1) ≤ 1000/2718`. For exhaustion alone,
`shorter` gives `2^-128` at `267 × 2^b` attempts.

These results concern the modeled fold checks. The minimum passing
counts hold even if there is no nearby source. To recover a specific
source, one still needs a proximity argument and a link between the
opened blocks and the table fixed before sampling. The bounds do
not cover a prover choosing among extra transcript branches outside
the modeled schedule.

### Authenticated fold checks after adaptive prequeries

`WhirRoundMachine` applies to a machine with at most `2^46`
commands on the shared oracle. It includes both cache binding and
sampling risk. The machine may read the same input repeatedly, read
only part of the stream, or use a hash request on that input.

A reader takes a complete query input and the cache just before its
first exposure. It specifies the commitments, mixing parameter for
base rows, fold challenges and target coefficients. The first exposure
may precede the verifier's request. If the input was never exposed,
the reader uses the final cache. The proof decodes the reference
table from this cache snapshot. It does not supply the table to the
reader as an extra argument.

`WhirRoundBinding` checks the four base groups and mask through
`WhirOpeningRows.Accepted`, or an extension multiproof through
`WhirMultiProof.Verified`. It computes the fold responses from the
submitted rows. Outside the exceptional event, the decoded table
agrees at every position with the table decoded from the final cache.
If the proof and the sampled fold equations pass, the minimum passing
count and the conclusion for every nearby source apply to that final
table.

| Error limits by round | Reader choices | Combined upper bound |
| --- | ---: | ---: |
| 512, 128, 64, 128 | 1 | `2^-137` |
| 512, 128, 64, 128 | 512 | `2^-128` |
| 2,107, 676, 174, 158 | 1 | `2^-128` |

The 1/64 limits in the first two rows give minimum passing counts of
8,704, 1,152, 192 and 192. The larger limits allocate `2^-177` per
sampling attempt. Each row covers all four rounds. The proof counts
at most `q + 1` opportunities per round, including a final input
selected from the final machine history and cache. For each opportunity
it adds a cache failure bound of `q × max(q, 5 × 2^16) / 2^512`.
The estimates use no probability discount for finding a valid nonce.

`selected` covers every exposed key and a designated final key per
round and policy. `returned` covers the designated seed and nonce
even without a prior read. Selection among 512 fixed readers may
use all answers and differ for each round. To apply this result to
a verifier, its intended claims must be recoverable by those readers
and its submitted rows must pass the modeled checks. The result does
not establish existence of a nearby source, honest completion or a
bound for unrelated verifier checks.

### Recovering a source from authenticated passing blocks

The preceding bounds apply to every nearby source if one exists.
`WhirRoundProximity.recover` also proves existence when enough blocks
pass and the fold challenges have recorded executions. It uses the
four checked auxiliary line certificates and the concrete domain
generator. Outside the challenge exception, the reconstructed source
folds to the target and agrees in every lane of every passing block.
Any two sources matching all those blocks have identical coefficients
on the active range. This permits other codewords that agree on
different sets of positions. It does not identify the intended
application witness.

| Round | Required coordinates | Required passing blocks | Current draws | Candidate draws |
| --- | ---: | ---: | ---: | ---: |
| 1 | 62,259 | 15,565 | 106 | 164 |
| 2 | 21,626 | 2,704 | 78 | 110 |
| 3 | 5,570 | 697 | 47 | 69 |
| 4 | 1,489 | 745 | 34 | 51 |

`WhirRoundRecovery` combines challenge, authentication and sampling
risk for all four rounds at up to `2^46` machine commands. For each
round let B be the required block count, N the number of blocks and
t the draw count. The proof charges

```
q / 2^189 + (q + 1) × (cache failure bound + ((B - 1) / N)^t).
```

This counts every possible first exposure and one designated final
request per round. It gives no discount for grinding success. The
current 265 draws give an upper bound of `2^-67` for this stronger
recovery claim. The candidate 394 draws give `2^-128`.
`WhirRoundAllocation.optimal` proves that every allocation meeting
this particular summed bound at `q = 2^46` needs at least 394 draws.
It compares the marginal decrease in each round's sampling term
against one common price per additional draw. The optimization fixes
the certificates, domain sizes and command budget. It says nothing
about minimum runtime or the tightness of other security reductions.
The Rust schedule is unchanged.

The bounds use a fixed claim reader and fold replay plan per round.
A reader may depend on the query input and the cache at first
exposure. The recorded challenges must correspond to the authenticated
word. `WhirRoundProximity.of_block` derives this replay condition
from a public fold block with matching generator and initial size.
The proof covers each round independently of whether other rounds
pass. Linking the recovered sources across rounds remains separate.

`WhirRoundTerminal` specializes the last round. Its 34-draw program
equals `WhirProofRounds.finish` at the checked generator. A successful
execution supplies the positive query read, verified extension
multiproof and fold comparisons. The query input determines the
seed transcript and the final polynomial without an external nonce
width or polynomial reader. The remaining reader supplies the context
digest, tree root and fold challenge. Under the replay condition the
terminal bound alone is `2^-71` at 34 draws and `2^-130` at 51.
Neither terminal estimate is an end-to-end HasteBoots bound.

### Final-round recovery from verifier execution

`WhirRoundFinal.continuation` removes the caller-supplied terminal
reader and replay condition for the current 34-draw continuation.
Fix the machine, starting state, auxiliary configuration and context
digest. The last domain generator must equal `WhirRoundFold.root 3`.
`WhirRoundFinal.concrete_root` proves this for the setup built with
the checked generator. The theorem covers every successful Lean
continuation whose observations occur in order in the machine log,
including proofs selected after seeing the log.

The proof recovers the third exchange's root from the prefix of
the final fold request. It then recovers the fold challenge from
the receipt digest in the terminal query transcript. The receipt
covers rejected field samples too. Both steps allow variable nonce
lengths. The proof protects the committed word at the first fold
stream read and the receipt at the first terminal query read.
Together these checks add at most `2 × WhirCacheAgreement.risk q`
to the terminal estimate before rounding.

For `q ≤ 2^46`, the probability of a successful continuation without
the stated source recovery is at most `2^-71`. The `2^-130` result
in `WhirRoundFinal.strengthened` uses a 51-draw terminal program
after the existing 47-draw third exchange. It does not change the
deployed schedule. Both proofs use the shared random-oracle model.

### Recovering all four sources from executed folds

`WhirRoundExecuted.simultaneous` covers a successful
`WhirForkVerifier.verify` followed by `WhirContinuation.program`
in the same machine log. Fix the machine, starting state, profile,
public parameters and auxiliary configuration. The parent, proof
and successful trace may vary with the oracle world.

The accepted group table fixes the length of the first instance
frame. Its contents determine the commitments. The mask frame
supplies the mask root, and the protected receipt supplies the
mixing challenge. Each later source uses the preceding exchange's
root. At every fold, `WhirRoundCascade` reconstructs earlier draws
from the cache at the first exposure of that fold's oracle input.
This allows the machine to expose keys out of verifier order.

For up to `2^46` commands the probability of any recovery failure
**above the passing-block thresholds** is at most `2^-139`.
This covers all nine fold challenges and all target polynomials,
including targets selected after the folds. It does not bound the
chance of reaching a threshold.

`WhirRoundLinked.current` adds sampling for the current
106/78/47/34 schedule and uses the checked final generator. It
derives the source words, challenge histories and authentication
checks from the two successful programs. Its combined exception
bound is `2^-67`. Outside that exception the final source is
recovered, and each earlier source is recovered if the corresponding
opened responses agree with its target at every queried position.
The three target selection functions must be fixed in advance.
Each receives the query input and the cache at first exposure.

For this generic log theorem, target selection and agreement are
premises. A polynomial chosen after learning the query answers need
not satisfy the sampling theorem's selection condition. The 51-draw
terminal variant and the four-round candidate budget above do not
change the schedule covered by `WhirRoundLinked.current`.

#### Counting distinct coset requests in the machine log

`WhirRoundLinked.ranked` refines this same exception for the four
auxiliary openings. The received words come from the Merkle cache.
They can be arbitrary. The proof uses the authenticated folded values
in `WhirRoundBinding.checked`, then recovers the source from sufficiently
many passing blocks. It does not assume that one passing fold implies
equality of every lane in the block.

For each t in 106, 78, 47 and 34, count the distinct exposed inputs
ending in the complete framed coset request for 8t bytes. Any nonempty
read or hash counts, including a probe outside the requested interval.
Starts and repeated accesses cost no additional entry. The suffix test
can count unrelated inputs, which is conservative.

`WhirHonestQueryRank.locate` orders those inputs by first exposure.
Immediately before each such exposure the machine has a replayable
history. `WhirHonestStoppedQuery.charge` adds the probabilities of
disjoint histories at that rank. `WhirHonestStoppedRecovery.sampled`
also pays for cache collisions and changes that could affect the
committed word. The four-round proof therefore charges the sampling
and cache term once per distinct matching input. The scalar and
source reconstruction terms retain the full command budget.

With the checked final generator and at most 2⁴⁶ commands,
`WhirHonestRankedBudget` proves the following joint probabilities.

| Maximum distinct inputs per request count | Probability of meeting the maximum and failing linked recovery |
| --- | --- |
| 1 | ≤ 2⁻¹¹³ |
| 2³³ | ≤ 2⁻⁸⁰ |

These bounds include prequeries and arbitrary ordering. Conditioning on
the count event would require accounting for its probability. For at
most 2³³ commands, `limited` derives the second bound outright because
each distinct input costs at least one command. No restriction on
distinct inputs is imposed by the implementation. For larger machines
the earlier unrestricted bound still applies. The three intermediate
target rules and the agreement conditions above remain part of this
generic theorem.

### Cross-round consistency on the accepting machine

`WhirRoundChain.accepted` derives target selection and agreement
for the modeled verifier machine on the current schedule. It uses
the causal sampling proof, including the grinding checks. It
requires no external target functions, replay plan or agreement
witness. For at most `2^46` commands, the probability of acceptance
without a consistent chain is at most `2^-84` for grinding parameter
17 and `2^-85` for parameter 18.

The proof works backwards from the final polynomial. For each
round, `WhirRoundWitness.Certified` gives a source polynomial that
matches every lane of every passing block, satisfies the initial
sumcheck state and folds to the target on its active coefficient
range. Any other polynomial matching **the same passing blocks**
has the same active coefficients. The statement allows other
polynomials close to the committed word on different positions.

At each of the three transitions, the next commitment supplies a
list of nearby polynomials. The out-of-domain point and claimed
value select a list entry. `WhirRoundWitness.Joined` proves that
the selected target and the next recovered source have identical
active coefficients and that every authenticated response at a
queried position equals the evaluation of that source. The two
rounds share the same list entry in the chain. The proof charges
the existing sampling and sumcheck exceptions once.

These bounds concern the auxiliary WHIR chain under the shared
random-oracle law. The extraction report also accounts for the
other verifier checks. Neither result supplies concrete hash or RNG
security, or further Lean-to-Rust correspondence.

### Distinct probes on the accepting machine

`WhirRoundChain.accepted_ranked` bounds the joint event that the
machine accepts without a consistent chain and stays within a
chosen probe cap. Fix the cap before the run. For each request
length (106, 78, 47 or 34 cosets), count distinct inputs of either
of the following forms, using every 32-byte seed and nonce pair.

* The PoW input for the pair counts against all four caps.
* The coset input for the pair counts against its request length.

Each of the four counts must fit the same cap. Hash calls and
nonempty partial reads count even when the attempt is abandoned.
Repeated reads of one input count once. A pair can therefore
contribute two distinct inputs to a count.

For at most `2^46` commands and grinding parameter 17 or 18,
`WhirRoundChain.ranked_prices` gives the following upper bounds
when the cap is at most the command budget.

| Cap per request length | Joint probability |
| ---: | ---: |
| 4 | `2^-128` |
| `2^17` | `2^-113` |
| `2^33` | `2^-97` |

`WhirHonestRankedTrial.rank` identifies the first probe of either
stream by the number of distinct relevant inputs already exposed.
`replayable` proves that earlier observations determine this
stopping point. The machine can still choose the next command
using earlier replies. Other checks retain the full command budget.

These figures give neither a conditional probability given a low
count nor a bound on how often the cap is exceeded. In particular,
grinding can involve many distinct PoW inputs. Taking the command
budget itself as the cap recovers the unrestricted chain result
above via `WhirCausalQueries.within_all`.

### Four-round sampling after adaptive state selection

`WhirHonestAdaptiveBudget.state` runs `collectState` on the same
oracle as the subsequent verifier. Any function of the returned state
may choose a plan. A plan specifies the profile, public data, geometry,
command budget, fuel and initialization program. The dimensions and
grinding parameter are fixed across plans. Distinct states can select
the same plan.

Fix a set of at most `2^76` plans before sampling, each with a budget
of at most `2^46` commands after collection. The joint event that the
selected plan belongs to this set and some reached trace fails the
sampling conclusions has probability at most `2^-84` for 17 grinding
bits or `2^-85` for 18. The first three conclusions say that a valid
trial has enough passing blocks. The final trial must be valid and
have enough passing blocks. This bound covers every selected plan
when the set contains the selector's range. No bound on the number
of collector states is needed.

The proof separates two sources of loss.

* `WhirHonestAdaptivePrefix` replays the collector and the selected
  machine up to the first probe. `WhirHonestTrialFrame.machine`
  traces all four seed requests back to the initial child frame.
  The collector therefore left both challenge streams untouched.
  `WhirHonestAdaptiveTrial.threshold` charges a single joint trial
  bound per distinct probe rank across all states.
* `WhirHonestAdaptiveRounds.risk` leaves a separate event for cache
  instability, collisions and failed seed reconstruction. Each fixed
  plan pays at most `2^-369 + 2^-163` for this event. Only this term
  is multiplied by the number of plans in
  `WhirHonestAdaptiveBudget.range_bound`.

The result does not establish that the live selector fits this set.
It uses the verifier's own cache and gives the verifier its full
budget after collection.

### Sampling with a shared command budget

`WhirHonestJointState.state` removes the limit on the number of
setups for an experiment with a **single history and cache**.
Fix the profile, context, dimensions, grinding parameter and total
command budget before sampling. The full state returned by
`collectState` can choose the public circuit and vectors, geometry,
fuel and proof initialization program. The chance of acceptance
within the budget without the four sampling conclusions is at most
`2^-84` for 17 grinding bits or `2^-85` for 18, with a total budget
of at most `2^46` commands.

`WhirHonestJointPlan.execution` shows that the reference execution
used for each selected setup reproduces the single program's result
and ordered log. `WhirHonestLogRecovery` transfers seed prediction,
digest collisions and frozen-cache agreement across equal logs.
The offsets used to read commitments are independent of the selected
circuit and vectors. This lets the proof charge reconstruction once
for the whole execution.

`WhirHonestJointState.split` counts collection once and adds the
actual cost of the selected verifier. For first-only layouts,
`suffix` also gives a sufficient budget using the existing upper
bound on collector calls. The sampled words use the combined cache,
which may contain entries from collection alone. The theorem does
not identify these words with words reconstructed using only the
verifier's reads.

With the evaluation geometry also fixed,
`WhirHonestJointOod.machine` bounds failure of the three
out-of-domain checks by `2^-132` on the combined history.
The evaluation point and the claimed value identify the nearby
polynomial whenever it exists and agrees at that point.
`WhirHonestJointOod.together` includes this event and all four
sampling checks in the same `WhirCausalQueries.cost` budget.

`WhirHonestJointFold.machine` bounds failure of the four fold
recovery checks by `2^-140` for fixed evaluation geometry. The
checks use the actual logged challenges and the combined cache.
`WhirHonestJointChecks.machine` includes them alongside sampling
and the out-of-domain checks within `WhirCausalQueries.cost`, with
no restriction on the number of selected circuits.

### Adaptive chain recovery at the accepted parent

`WhirHonestParentBudget.state` also recovers the full four-round
chain for accepted runs covered by a fixed family of references.
Each reference pairs public data with a verifier fuel value. The
public data include functions assigning a circuit and two vectors
to each parent. Choose the family before sampling the oracle.

An accepted run is covered when some reference has the selected
fuel and context and produces the same stage data at the accepted
parent and proof wire for every batch and pair of scalar challenges.
It suffices for the circuit and both vectors to coincide at that
parent, by `WhirHonestParentAgreement.local_data`. No agreement at
other parents is required. Each reference uses the same adaptive
initialization program, so the proof wire can depend on collection.

The probability that a run is accepted, is covered and lacks a
consistent chain is bounded by

    WhirCausalQueries.cost(q, g) + number of references × 2^-163.

Only the sumcheck term is repeated. The reference proof reproduces
the accepted execution and transfers its sumcheck conclusions using
`WhirHonestParentSafety.transfer`. For at most `2^76` references and
at most `2^46` total commands, the bound is `2^-84` for 17 grinding
bits and `2^-85` for 18.

This reference-family result bounds a joint probability and leaves
uncovered runs open. The collector-specific proof below removes
that condition.

### Adaptive scalar checks without a reference family

Theorem 3.15 of [Block et al.](https://eprint.iacr.org/2023/1071)
gives adaptive security for the BCS transformation. Theorems 31.2.1
and 25.2.1 of [Chiesa and Yogev](https://snargsbook.org/) separate
the round-by-round argument from the compiler analysis. The useful
idea here is to count opportunities to sample a fresh challenge.
Applying the full compiler theorem would require matching its
statement encoding, oracle queries and commitment scheme.

`WhirHonestAdaptiveScalar.charge` proves a local version directly in
the shared-oracle model. Preparation can select the number of prior
scalars, their requests and the predicate on the next scalar. The
proof stops preparation before its first read of the target key. On
paths where preparation finishes within the budget and leaves that
key unread, the stopped result equals the actual selection. The
fallback on other paths only makes the observation total.

For one tag and at most E bad values per observation, the bound is
`WhirPriorScalars.rate q E` across all selections. The command budget
q covers the joint history. `WhirHonestAdaptiveScalar.decoded`
transfers this bound to a selected program with the same realized
log, assuming decoded cache stability and ready prior scalar reads.

`WhirHonestNonceState.scalarFresh` proves that the full collector
leaves the WHIR alpha and gamma keys unread. The same argument covers
linear, fold, beta, eta and the two gate challenges R and Z. It
uses the leading protocol byte, the encoded count and two bytes in the
label. In particular, the deferred batch gamma label and the WHIR
shift gamma label share the suffix `gamma v1`. The test now reads
reverse indices 47 and 32 of the encoded input. Lean checks the encoding
against each scalar label used in the collector.

`WhirHonestAdaptiveSumcheck.phase` carries the leading byte and
the reconstructed state into the next round. The alpha bound uses
at most two bad values per slot and the gamma bound uses at most
107. `WhirHonestAdaptiveSafety.machine` combines four alpha phases
and three gamma phases on the selected branch.

### Adaptive WHIR chain and extraction evidence

`WhirHonestAdaptiveChain.state` recovers the chain for every accepted
execution outside one exceptional event. The selector may choose the
public circuit and vectors, fuel and initialization program from the
collected state. The profile, context, dimensions and evaluation
geometry stay fixed. The total budget includes collection and the
selected verifier. There is no bound on the number of selector outputs.

`WhirHonestAdaptiveExtraction.state` also supplies
`WhirForkPath.Evidence` on the joint program. It uses the cache
frozen before the first read of the eta key for the source word
and the final joint cache for the grouped opening. The existing
cache recovery event supplies both guarantees at the same cost.

`WhirHonestAdaptiveVerifier.state` specializes this proof to
`collectState` followed by `WhirCausalVerifier.program`. The selection
can vary the prelude, stage function, fuel and retry count. For each
accepted result the theorem provides both `WhirForkPath.Evidence` and
`WhirCausalVerifier.RoundReport` on that combined program. This
specialization fixes the two lookup setups, index, dimensions,
profile, context and choice of grinding schedule.

The bound is `WhirRoundChain.price q g`, at most `2^-84` for
17 grinding bits and `2^-85` for 18 when `q ≤ 2^46`. This bounds
the joint event of acceptance and missing evidence or chain. It
does not bound failure conditioned on acceptance.

### Adaptive PBS report

`WhirHonestAdaptiveOpening.machine` recovers the gate and round
evidence on the same execution. The gate proof reuses the source
word and grouped opening from the WHIR chain.
`WhirHonestAdaptiveReport.simultaneous` covers all stage selections
with a logged prelude. Its GKR and lift bounds use fixed lookup
setups and two fixed lift sources. A reference circuit supplies
dimensions for the readers. The selected circuit may differ.

`WhirHonestAdaptivePBS.joint` combines these results into both
`WhirCausalVerifier.Report` and `RoundReport`. For a general prelude
the original program pays the joint probability of accepting while
failing `WhirPreludeTrace.Good`. The local version checks the existing
prelude log and can reject additional runs without issuing new queries.

`WhirHonestAdaptiveState.state` applies the local result to
`collectState` at lift parameters 19 and 1. For `q ≤ 2^46`,
`q * n ≤ 2^140` and each group count at most `2^64`, the exception
probability plus a reserve of `q / 2^133` for stage checks is at most
`2^-81`. The limit q applies to the entire joint execution.

`WhirHonestAdaptiveWire.state` selects the compiled case from the
collector's decoded state. For positive table group counts,
`exact_program` identifies the inner program with `WhirWireAudit.prog`.
Its existing `WhirLocalMachine.enforce` check supplies the logged
prelude guarantee, eliminating the alignment term without adding
another check. The bound uses the base case budget for collection
and verification together.

### Lift sources from the decoded registry

`WhirHonestAdaptiveEntry.decoded` shows that the public schemas and
row layouts of both decoded entries agree with the initial recipe.
Changing query positions, rebuilding readers and writing the sampled
package preserve these data. The proof also covers fallback selection.

When the first group contains only the auxiliary row (`FirstOnly`),
`WhirHonestAdaptiveRoot.selected` identifies the accepted parent's
first commitment with the root that selected the recipe. The
standalone layout satisfies this condition. The two registries can
differ at other roots. `WhirHonestAdaptiveSource.transfer` uses
the root equality inside each lift witness to transfer both results.

`WhirHonestAdaptiveRegistry.state` therefore uses the decoded registry's
own lift sources with the original table groups, at the same probability
bound. The recipe family is fixed before collection. Its selected
member can depend on the first root.

`WhirHonestAdaptiveReceipts.state` recovers the two stage draws, the
mu anchors and both main opening checks from the accepted joint log.
That log has at least `21 * (gl + gr) + 40` commands. If the count
exceeds the budget, acceptance is impossible. Otherwise the preflight
limit on the budget implies both group bounds.
`WhirHonestAdaptiveReceipts.bounded` thus needs only positive group
counts, `FirstOnly` and a passing base preflight to obtain the
`2^-81` bound including the stage reserve.

### Stage gamma and beta after lookup sampling

The collector itself draws stage challenges. The relevant prefix
ends just after the lookup producer, before either stage sampler.
`WhirHonestStagePrefix.projected` recovers that prefix's result and
bounds its cost using the full collector. `fresh` verifies that the
prefix leaves the stage gamma, beta, multi-root fold and both DEEP
challenge keys unread for transcripts starting with byte zero.
The child header supplies that byte for gamma and beta.

`WhirHonestAdaptiveScalar.readerTrials` runs the selector only up
to its first request for the protected key. On a fresh execution
within budget this gives exactly the selected reader. The existing
GKR trial bound then counts tests against the joint query limit
without a factor for the number of possible readers.

`WhirHonestStageSelection.pair` applies this argument to both decoded
stages. Retargeting changes the queries while preserving the degrees
and the routes checked by preflight. If a stage has no active row,
it requires no gamma or beta cancellation bound. Otherwise the two
degrees sum to at most `2^48`. The exceptional probability plus
`q / 2^183` per side is at most `2q / 2^135` for the two sides together.

`WhirHonestStageBudget.selected` combines this event with PBS
extraction on the same accepted joint program. It uses the selected
evaluation configuration because the extraction frame depends on
its generator, which all branches share. Acceptance bounds the
collector length and both group counts. The total exceptional
probability plus `q / 2^134 + 2q / 2^183` is at most `2^-81` under
the same preflight, positive group and first-group conditions.

#### Selecting the row fold and DEEP tests

The two stage scalars are available by the start of the row fold.
`WhirHonestFoldStage.prior` locates their requests from the two
frame lengths and recovers both answers from the sampling receipts.
`WhirHonestFoldReader.known` shows that extending the prefix preserves
the selected job and those two answers. The reader stops before
exposing the challenge under test.

`WhirHonestFoldRows.bound` applies row propagation on extensions of
that prefix. `WhirHonestFoldDeep.two` first rules out cancellation
by the second DEEP challenge, then by the first. Together these give
`WhirHonestFoldJoint.main_sound` with the existing adaptive memory
cost, independent of the number of possible jobs.

The stage interface asks for safety at every prefix. For the proof,
`WhirHonestFoldGuard` supplies zero rows where the selected inputs
or extracted memory are unavailable. The zero polynomial satisfies
every measurement there. At the sampled prefix,
`WhirHonestFoldStage.bound` proves agreement with the decoded reader
given the scalar receipts and available extraction.
`WhirHonestFoldRecovery.recover` uses this agreement to obtain the
stage recovery implication. This construction changes no verifier bytes.

`WhirHonestFoldBudget.selected` combines the events for both folds
and their DEEP tests with the preceding extraction and cancellation
events. Under the same conditions, the exceptional probability plus
`q / 2^135` is at most `2^-81`. This bounds the cost of the listed
events. The public output proof above uses the gate part directly.

`WhirHonestFoldRelease.selected` adds scalar uniqueness and cache
agreement to these events. For a decoded state, `atState` derives both
address identities with the same extracted memory, given the accepted
log, extraction and stage guarantees, cache binding and main opening
soundness. `WhirHonestMainPrice.price` charges the VEIL, point
uniqueness, collision and timing events uniformly for packages with
the same tail offsets.

#### Main opening queries after state selection

`WhirHonestMainTrial.uniform` replays the collector and the observed
machine prefix on one oracle. It counts a trial at the first access
to its challenge. A seed must come from a transcript whose input
starts with byte zero. This distinguishes the coset request from
field receipts in the collector. Cache dependence must be determined
by roots recoverable before the probe.

`WhirHonestMainSelection.left` and `right` prove that changing the job
preserves the tail offsets. Thus the four rounds in
`WhirHonestMainSchedule.all` can use the same root locations for every
job. `WhirHonestMainSelection.both` instantiates the separation proof
for `collectState` and bounds both framed schedules together by
`WhirProbeSchedule.price q + WhirProbeSchedule.price q`. The reader
pair and machine are fixed in this theorem. The selected queries can
depend on the collector output. The bound has no factor for the
number of possible jobs.

`WhirHonestMainHeads.prepared` derives both initial transcript bytes
from the recovered table locations, the mu anchors and scalar
uniqueness. `WhirHonestMainObserved.stage` carries that byte through
the stage draws. Its `chain` theorem retains the transcript that
produced each seed through the three transitions and the final
polynomial commitment. `WhirHonestMainBack.price` then applies the
framed query tests to the same tickets used in backward transport.

`WhirHonestMainProtection.selected` uses the actual stage readers,
including the gamma and beta functions configured from the sampled
state. It covers all final root assignments for the selected job.
`WhirHonestMainRelease.atState` uses this protection and both sets
of round checks to obtain the wire report, stage draws and round
report from the joint extraction, stage, cache and binding guarantees.
There is no separate main opening or seed framing premise.

Under `FirstOnly`, positive group counts and base preflight,
`WhirHonestMainRelease.selected` bounds the joint exceptional event
plus twice `WhirProbeRound.total q` by `2^-80`, where q is the base
budget. This reserves space for the adaptive alpha and gamma checks.

#### Transferring the table checks across the collector

The raw verifier checks words and masks in the primary log. The joint
log also contains the collector's earlier queries. Those queries can
add internal Merkle nodes, even though their inputs are disjoint from
the LiftWHIR column and binding inputs. A path that used to stop at
a missing child might therefore continue in the larger cache.

`WhirHonestWireForest` proves that such a path still returns the
fallback value. Both children of each added node belong to the
collector forest or are zero. With distinct digest outputs and no
output equal to zero, the path cannot leave this set and reach a
column value. `WhirHonestWireCollector.clean` checks the collector
trace, including failed attempts, given the two initial header bytes.
`WhirHonestWireReady.framed` recovers these bytes from the installed
packets when stage sampling succeeds and the selected root matches.

`WhirHonestWireRelease.atState` derives wire binding from raw acceptance
and a completed joint history with the same result and the collector
prefix followed by the primary log. `WhirHonestWireBudget.selected`
adds positive sampling fuel to the layout, group and preflight
conditions above. The collision and zero-output loss fits inside
the existing reserve. Including stage exhaustion gives a bound of
`2^-80 + commands l u * WhirHonestScalarLoss.loss u.base.fuel`
with both round allowances still reserved.

#### Accounting for the collector in an accepted run

Let `q` be the original verifier budget and let
`Q = commands l u + budget l + q`. The primary history can finish
within q commands even when a history that starts with collection
needs more. `WhirHonestWireIndex.accepted` extends a finished replay
to Q. The reader indices are capped at q, and `sameWire` proves the
wire program stays identical. The completed log determines the
cache, so extending the replay preserves the binding checks.

`WhirHonestWirePrefix.samePrefix` proves equality of the collector
programs, including the adaptive recipe choice, sampling and both
commitment passes. `WhirHonestWireLift.decodedAt` shows that compiling
the recorded state gives exactly the original compiled case with
the enlarged history index. `WhirHonestWireRun.transfer` then uses
the original q-command completion and the collector cost bound.
For every accepting outer verifier run it obtains the same parent,
wire and output in the extended raw check and the joint history at Q.
The verifier and proof format are unchanged.

Under `FirstOnly`, `Q ≤ 2^46` and `Q * n ≤ 2^140`,
`WhirHonestWireRisk.selected` bounds the exceptional event plus
twice `WhirProbeRound.total Q` by
`2^-80 + commands l u * WhirHonestScalarLoss.loss u.base.fuel`.
Acceptance supplies positive group counts and the original preflight
check. It also implies positive sampling fuel. As shown by
`WhirHonestWireFuel.accepted`, with zero fuel the first linear
challenge suspends and the verifier cannot accept.
This intermediate result reserves the cost of the two scalar schedules.

#### Discharging the adaptive scalar checks

`WhirHonestScalarRelease.selected` spends both reserves. Under the
same layout and size conditions, the probability of acceptance without
the matching wire report, stage draws and round report is at most
`2^-80 + commands l u * WhirHonestScalarLoss.loss u.base.fuel`.
The second term accounts for finite sampling fuel. The reports refer
to the same parent, wire and output in the joint history at Q. There
is no premise about the selected readers passing their alpha or gamma
tests. For standalone rows, `WhirHonestScalarRelease.standalone` proves
the event bound directly. The first commitment contains only the
auxiliary row, so the layout supplies `FirstOnly`.

With at least eight candidate words per quartic challenge,
`WhirHonestScalarRelease.eight` bounds the same event by **2^-80**
including sampling exhaustion. `standaloneEight` specializes the result
to standalone rows. Both use the same limits on Q and Q times n.

The sampler needs four accepted coefficients from a shared budget.
Each candidate is rejected with probability at most 2^-32. Failure
with eight words requires at least five rejections. The recursion in
`WhirHonestScalarTail.tail` bounds the loss by
`2^8 * (2^-32)^5 = 2^-152`. Monotonicity extends this to larger
budgets. The collector uses at most Q commands, so its contribution
is at most 2^-106. `WhirHonestScalarAllowance.price` adds this term
before rounding the other costs to the final bound. Eight words
are sufficient for this analysis. The proof does not impose a retry
limit on the native sampler.

The choice of job can depend on earlier oracle answers. At the first
read of a fresh challenge key, `WhirHonestScalarCut.recovered` recovers
that choice by replaying the collector on the preceding observations.
`WhirHonestScalarFreeze.fixed` then fixes the Merkle cache targets for
that job and transcript prefix. This lets `WhirHonestScalarReader.charge`
count fresh opportunities across one history without multiplying by
the number of possible jobs.

Each table has four groups of alpha tests and three gamma tests.
`WhirHonestScalarSegment` retains the initial transcript byte and the
actual reader state as each fold is replayed. The byte distinguishes
the challenge keys from collector reads. `WhirHonestMainBack` uses
these receipts to carry correctness backward from the final polynomial
through the three shifts and all four folds. The proof only needs
tests for framed keys used in these steps.

This argument concerns the modeled producer and verifier in the
shared random oracle model. The public output bound above remains
independent of the table reports and applies to arbitrary layouts.

#### When the first commitment group contains other rows

The two passes use the same auxiliary memory. They both use zero
for the gate row when computing the first digest. The initial pass
uses zero for both multiplicity rows, while the second pass has the
selected multiplicity memories. `WhirHonestAdaptiveRoot.Stable` allows
row 0 and row 3 in the first group. `consistentStable` proves equality
of the two digests by inspecting just the inputs to that group. It
does not require the later three commitments to be equal.

Under this weaker layout condition, `WhirHonestScalarRelease.stableEight`
proves the same 2^-80 report bound with the same command, size and
fuel limits. This is a soundness result for accepted runs. It gives
no guarantee that grouping the gate row with row 0 permits an honest
proof to pass the later checks.

For any layout, `WhirHonestWireReady.anyLayout` recovers the selected
stage samples outside the exhaustion event. The registry transfer
still uses the equality of the two digests. Under the same command,
size and fuel limits, `WhirHonestScalarRelease.anyLayoutEight` proves

```text
Pr[digests agree ∧ verifier accepts ∧ matching reports are missing] ≤ 2^-80.
```

This joint bound leaves runs with different digests unrestricted.
It gives no conditional probability bound given agreement.

#### Charging accepted fallback packets

`WhirHonestWindowRelease.anyLayout` strengthens
`WhirHonestFallbackRelease.anyLayout` by dropping the external
Q × n ≤ 2^140 hypothesis. Both allow digest disagreement and impose
no minimum fuel requirement.
For any layout and any sampler fuel, let Q be the sum of the producer
command bound, the commitment pass budget and the verifier budget.
Under Q ≤ 2^46 alone, the stronger theorem proves

```text
Pr[verifier accepts ∧ matching reports are missing] ≤ 2^-80.
```

Let B be the original verifier budget. On acceptance, preflight gives
B × n ≤ 2^140 and validates both stage routes. Replaying the accepted
run inside the longer history preserves the bound of B commands after
collection (`WhirHonestWindowMatched.transfer`). Only these commands
can contribute fresh trials to the circuit-size term. The registry,
stage, fold and fallback arguments still account for the full history
of length at most Q. The failure event uses the same
`WhirHonestScalarRelease.Accepted` predicate as before.

The initial digest selects a recipe. A registry lookup at a different
digest returns a default packet. Sampling failure also keeps the default
payload. In both cases the left table's second DEEP scalar is already
fixed by the selected recipe. Acceptance requires a completed draw that
equals this scalar.

The choice of recipe can depend on previous oracle answers. All inputs
used to select it have at most 220 bytes. The first DEEP receipt makes
the next draw's input longer than 220 bytes. At the first read of that
input the proof can therefore recover the prediction without reading
the value being predicted. `WhirHonestFallbackGuess.charge` bounds the
probability of a match anywhere in the history by Q divided by the
quartic field size. Both fallback cases share this charge.

Outside that event, acceptance implies registry alignment and successful
sampling. Replaying the recorded observations recovers the live sampler
run. The same reports then follow from the existing scalar tests.
The result concerns soundness of accepted runs in the shared random
oracle model. It gives no lower bound on the probability of acceptance.

#### Charging the observed verifier transcript

The fixed outer verifier can finish well below its configured worst
case. Let C(w) be the length of its full oracle transcript on world w.
This includes collection, the primary verifier and the extra observations
used to finish digest checks. Each start, read or hash counts as one
command. A read may return many bytes.

`WhirHonestMeasuredRun.included` proves that on acceptance the primary
log fits in the inner verifier transcript. Screening and monitoring
preserve the log, and finishing the digests appends observations.
Adding the actual collection length therefore suffices to replay the
joint history. The original verifier budget B still bounds the
circuit-size term. The four initial roots cost at most 4 × 2^16
commands for every layout.

The following joint probabilities hold without a bound on the
configured sum Q. They use the original outer verifier and arbitrary
sampler fuel.

| Event | Upper bound | Lean theorem |
| --- | --- | --- |
| Accept, C(w) ≤ 2^46 and incorrect PBS output | 2^-81 | `WhirHonestMeasuredOutput.output` |
| Accept, C(w) ≤ 2^46 and missing table reports | 2^-80 | `WhirHonestMeasuredRelease.anyLayout` |

The report uses the same `WhirHonestScalarRelease.Report` at a fixed
history index of 2^46. These bounds do not condition on acceptance or
on finishing within the cap. For the original verifier,
`WhirHonestMeasuredOutput.residual` adds the probability of accepting
with C(w) > 2^46 to the incorrect-output bound. The earlier static
theorem remains useful when Q ≤ 2^46 because it only needs room for
collection and the primary run.

`WhirHonestStoppedVerifier.run` gives a separate Lean program that
rejects before issuing command 2^46 + 1. It preserves the exact first
min(C(w), 2^46) observations and accepts precisely the original
successes with C(w) ≤ 2^46, including equality. Its `output` and
`reports` theorems give the bounds above for all its accepted runs.
`threshold` gives the corresponding integer inequality for the
incorrect-output logs. The cap can reject an otherwise valid long run.

`WhirHonestStoppedSelection.installed` and `selector` give the same
2^-81 incorrect-output bound for the separately installed package
and the earlier selection program under the cutoff. Each counts its
own collector and audit transcript, including any extra root hash.
The `same` theorem identifies each stopped error event with the
original error event intersected with the observed command bound.
The missing-report result above concerns the outer rule only.
These are Lean programs. No cutoff was added to Rust.

#### Counting only the history needed for replay

For an accepted outer verifier run, let A be the observed collector
length, P the length of the selected primary replay log, and B the
configured verifier budget. The final digest checks remain part of
acceptance. Their extra commands can be omitted from the history used
to prove the adaptive bound.

For any cap at least B, `WhirHonestPrimaryRun.exactReplay` proves
that A + P fits the cap exactly when the joint replay finishes with
the matching result. All reads use the same oracle. The proof keeps
the original B for the linear challenge window even when the joint
history has more room.

At the cap 2^46, `WhirHonestPrimaryRelease.output` bounds the joint
event of acceptance, A + P ≤ 2^46 and an incorrect output by 2^-81.
The corresponding missing-report bound is 2^-80 by `anyLayout`.
Neither result conditions the oracle distribution on the log length.

For the original unrestricted verifier, `residual` adds the probability
of accepting with A + P above the cap. By `smaller`, this residual
event requires **both** C(w) and A + B to exceed the cap. Thus the
proof covers the earlier measured and static cases with one exceptional
event. No extra probability is charged for choosing between the two
length bounds after seeing the run. This accounting does not limit
the physical cost of finishing the verifier.

#### Bounding overruns without changing sampler fuel

`WhirHonestShortRelease` gives a sufficient size check for the original
outer verifier. Let R be the command budget for one pass over the four
roots, B the configured verifier budget, F the configured scalar fuel
and N the maximum number of scalar requests in collection. For each
lookup setup, count twice the number of key groups and add j + 3 for
each layer j starting at zero. Sum both setups, add the left and right
stage dimensions and add 14 to get N.

```text
M(k) = 2R + 14 + N × (k + 3)
M(min(F, 8)) + B ≤ 2^46
```

The two root passes cost 2R and the two child transcripts cost 14.
The remaining term allows k candidate words plus three commands per
scalar request. The test uses only public sizes. For any F, checking
M(8) + B ≤ 2^46 suffices. The earlier worst-case formula used M(F).

For any positive k, `WhirHonestShortHistory.overrun` bounds the
probability of collection exceeding M(k) by M(k) times the probability
of failing to obtain four coefficients in k trials. The proof tracks
the first scalar request that exceeds its allowance. Its stream is
already exposed within the first M(k) commands. The shared-oracle
search bound charges that stream at its first observation, including
when the same input was used earlier. No independence between requests
or upper bound on the length of the remaining run is needed.

The exact sampler count gives an exhaustion probability at most
2^-154 for k = 8. Under the size check, the accepted replay overrun
probability is at most 2^-108. If F ≤ 8 the deterministic bound
already rules out overruns. The `output` and `reports` theorems
absorb the overrun probability before rounding and retain 2^-81 for
accepting an incorrect output and 2^-80 for accepting without the
specified reports. Neither event requires a runtime cutoff.

Eight trials here are an accounting choice for soundness. For the
separate 2^-128 honest completion certificate, the 267-batch score
requires at least nine trials. The 128-batch score can pass with
eight if the other costs are small enough. The sampler and verifier
execute with their original configured limits.

#### One replay read per collector stream

For the original outer verifier, `WhirHonestStreamClaims.registered`
bounds the probability of acceptance without a certificate for every
PBS claim registered at the returned parent by **2^-81**. The public
output is one of those claims (`included` and `output`). The probability
is over the shared random oracle for fixed input, recipes, registry
placement, auxiliary configuration, layout and header function.
The verifier's own checks suffice for the size bounds. This improves
the earlier 5 / 2^83 bound for the public output by 20%. Neither a
smaller dimension product nor a shorter observed log is required.

The collector may choose its next input using earlier replies.
`WhirHonestStreamCache.exactReplay` proves that a guarded preparation
returns the same answer in every oracle world when replay reads one
prefix per distinct stream on demand. The prefix length covers the
largest endpoint in any realizable log, including 64 bytes for a digest.
Later reads use slices of the cached bytes. The replay respects the
reserved inputs. Its own query log can differ from the original log.
The prefix may be very large, so the saving concerns oracle commands
in the proof and implies no reduction in bytes or Rust running time.

A scalar uses at most two stream keys, one for all candidate reads and
one for the receipt. This holds for every fuel setting. With R the
four-root budget and N the scalar request bound, the collector costs
at most 2R + 14 + 2N commands (`WhirHonestStreamHistory`). On acceptance
the existing checks give

    R ≤ 2^18,    N ≤ rL + rR + 16,144,
    7rL ≤ P,     7rR ≤ P,     P ≤ B ≤ 2^46,     B × n ≤ 2^140,

where P counts primary observations and B is the primary budget.
Consequently 2R + 14 + 2N + B ≤ 110,580,000,000,000. The single configuration
selected from the replayed state covers every primary completion
(`WhirHonestStreamReplay.empty`). The omitted completion event is empty
even for a long rejection-sampling run. The remaining error comes from
the primary soundness bound.

Three estimates give the 2^-81 bound.

1. `WhirHonestTightPairs.size` retains the integer bound from the
   first auxiliary interpolation certificate. Projecting the finite
   family of jointly admissible polynomial pairs by a separating
   scalar bounds its size by 3,295,721,216. The earlier rounding to
   2^33 is unnecessary for the linear challenge. Its contribution is
   at most 3,295,721,216 × B × n divided by the extension field size.
2. `WhirHonestStreamPrice.query` sums the four coset sampling prices
   before rounding. For either grinding difficulty the sum is at most
   601 / (1000 × 2^130) per command.
3. The replay bound above follows directly from the accepted stage
   lengths. Even including the installed package's extra 2^16 commands,
   (11/7) × 2^46 + 2^19 + 14 + 2 × 16,144 + 2^16 fits the stated cap.
   This number limits the proof's replay. It adds no runtime check.

`WhirHonestStreamPrice.full` combines the terms with the other
soundness costs. `WhirHonestStreamGate.joint` and `output` carry the
result through the capacity check. The older restricted statements
`smaller`, `configured`, `short` and `window` remain available.
The result bounds joint acceptance and failure over the shared random
oracle. It does not condition on acceptance or establish a bound for
a concrete hash.

The joint table report retains its own replay accounting. The installed
package has a separate stream replay proof below.

#### Incorrect outputs without a caller-supplied size bound

`WhirHonestWideOutput.output` bounds the probability that the original
outer verifier accepts an incorrect PBS output by **2^-79**. This
theorem applies to every fixed input, recipe family with the required
registry placement, auxiliary configuration, layout and header function
in the Lean model. It requires no additional hypothesis on dimensions,
sampler fuel or observed log length. The probability is over the shared
random oracle. It includes acceptance in the event.

The proof uses three facts about an accepting run.

1. Preflight checks B ≤ 2^46 and B × n ≤ 2^140, where n is the circuit
   dimension used by the linear challenge test.
2. Each lookup setup has 32,264 usable memory cells. Deduplication
   cannot increase the number of repetitions. The mask and slot
   allocations then bound the lookup contribution to N by 8,065
   per setup. In all, N ≤ rL + rR + 16,144.
3. Each successful stage coefficient needs a field start, at least
   four candidate reads and a receipt. The receipt query in
   `NativeTranscript.finishField` emits two observations, a start
   and an output. A suspended request omits this receipt but cannot
   supply an accepted coefficient. Each stage replay is a sublist
   of the accepted primary log. Hence 7rL ≤ B and 7rR ≤ B. The two
   sublists can overlap, so the proof bounds them separately.

Together these give M(min(F, 8)) + B ≤ 17 × 2^44 for every layout.
The overrun term at this cap is at most 2^-105. The proof includes it
before rounding the combined error. This cap is used for analysis only.
`WhirHonestWideOutput.precise` retains **3 × 2^-81** before rounding
to 2^-79. This is 25% below the rounded bound. The observation count
belongs to the Lean replay model and counts the two receipt events
separately even though they arise from one hash query.

For a tighter result, `WhirHonestWideDimensions.output` retains the
**2^-81** bound when M(min(F, 8)) + B ≤ 19 × 2^42 on passing preflight.
This gives collection room even at B = 2^46.
`WhirHonestWideLookup.output` proves the same result whenever
rL + rR ≤ 1,199,467,166,493, for all permitted lookup setups and
layouts. The exact event equality in `WhirHonestRuleRisk.same` gives
the **2^-79** guarantee for the transcript-selected assignment as well
(`WhirHonestWideReports.selector`).

#### Checked placement and the report window

`WhirHonestWideGate.outer` checks table capacity before the first
oracle read. Either `fixedWires` or `dynamicWires` constructs the
checked input. A failed check returns `none`. On success the registry
and recipes use the same seeds, so their placement inequalities follow
by reflexivity. The program then equals the original query verifier,
including its full collection phase. `WhirHonestWideGate.output`
bounds incorrect acceptance by **2^-79** for both kinds of wiring.
This says nothing about how often the capacity test passes.

For the separate event of accepting without a report at 2^46 calls,
`WhirHonestWideReports.reports` and `WhirHonestWideGate.reports`
give **2^-80** whenever **B ≤ 16,985,558,770,015**. To see why one
budget check suffices, substitute the accepted stage inequalities
above and the layout bound R ≤ 2^18 into the collection cost. This gives

    M(min(F, 8)) + B ≤ 2^19 + 14 + 11 × 16,144 + 29B/7.

The stated budget makes this at most 2^46.
`WhirHonestReceiptWindow.joint` and `checkedJoint` give **2^-80**
for acceptance with either an incorrect output or a missing report
in that window. The claim is fixed before drawing the oracle. For
an incorrect claim, every acceptance already falls under the output
bound. For a correct claim, only the missing report matters.
`WhirHonestReceiptWindow.output` gives **2^-81** for incorrect
acceptance whenever B ≤ 20,170,351,071,159 by using the 19 × 2^42
window. Neither budget test needs an additional stage size premise.

For larger budgets the
original layout-specific test in `WhirHonestShortRelease` can still
succeed. The larger analysis window for incorrect outputs alone
does not imply completion of a report within 2^46 calls.

#### Short windows from the observed primary log

Let A count the actual collection observations and P count the
selected primary log on the same oracle. The configured budget B can
be much larger than P. `WhirHonestPrimarySize` proves that changing
the replay index preserves P. On acceptance the joint length is
exactly A + P, and the receipt bounds apply to the primary log itself.

    7rL ≤ P,    7rR ≤ P,    P ≤ B

The two stages can overlap. Both inequalities hold separately.
The final digest checks remain part of acceptance.

Write M for M(min(F, 8)). `WhirHonestPrimaryAllowance` charges

    D = min(A, M) + P.

For any window q the probability of accepting with D ≤ q but
A + P > q is at most q × loss(8). If M > q, the two inequalities
are incompatible. Otherwise the event requires A > M and the
collection tail bound applies. This argument covers choosing the
smaller collection count after seeing the run. No independence
between collection and verification is required.

`WhirHonestPrimaryWindow` includes that tail in both bounds below.
The right column gives a sufficient test using P alone from
`WhirHonestPrimaryObserved`.

| Joint event on the original verifier | Upper bound | Sufficient primary length for the window test |
| --- | --- | --- |
| Accept, D ≤ 19 × 2^42 and incorrect output | 2^-81 | P ≤ 20,170,351,071,163 |
| Accept, D ≤ 2^46 and either incorrect output or no report at 2^46 | 2^-80 | P ≤ 16,985,558,770,018 |

These integer cutoffs use rL + rR ≤ 2⌊P/7⌋ and the layout and lookup
bounds above. The second primary-length result also holds for the
capacity-checked verifier. The probabilities include the window
test in the event. They do not condition on acceptance or observed
length. For example, an accepted run with B = 2^46 and P = 2^43
meets both primary-length tests regardless of A.

For unrestricted acceptance, `WhirHonestPrimaryObserved.residual`
adds only the probability of accepted runs on which P exceeds
16,985,558,770,018 and both A + P and M + P exceed 2^46. The next
result uses a longer window to cover all sizes without that term.

#### Joint report and output guarantee for every supported size

`WhirHonestWideJoint.joint` proves the following bound for the original
outer verifier over the shared random oracle.

    Pr[accept ∧ (incorrect PBS output ∨ no report at 17 × 2^44)] ≤ 2^-78.

`WhirHonestWideJoint.checkedJoint` proves the same bound for the
capacity-checked program above. Neither theorem requires an extra
size check, a bound on retry fuel or a measurement of the run.
These are joint probabilities. Conditioning on acceptance would
require information about how often the verifier accepts.

The window is for replay in the proof. The verifier still checks its
original budget B. The report has the same `WhirHonestScalarRelease.Report`
fields as the shorter replay. It requires the selected raw result and
the completed joint replay to agree on the parent, wire and output,
with the table, stage and round evidence for that result.

The proof counts failures as follows.

1. `WhirHonestWideRegistry.aligned` recovers the registered tables
   using the longer history. It charges the linear challenge only for
   the original B primary calls.
2. `WhirHonestWideStages.protectedRun` combines the two stage checks,
   both folds and the cache checks. `WhirHonestWideEvidence.certified`
   derives the output equation and the report from the same extraction.
3. `WhirHonestWideJoint.evidence` reserves 2^-105 for long collections.
   The accepted stage bounds and the retry estimate cover this term
   even when collection and verification use the same oracle.

For output alone, stream replay gives **2^-81**. For a
report specifically within 2^46 calls, use the shorter-window bounds
above.

#### Full statement for the transcript-selected verifier

Let C(w) be the compiled assignment returned by
`WhirHonestQuerySelector.program` on oracle w. The selector and verifier
read the same oracle. `WhirHonestStreamSemantic.statement` proves

    Pr[w ∈ WhirStatement.violation(C(w))] ≤ 2^-78.

This covers the terminal check, all circuit equations, the gate and GKR
checks, and both lookup measurements using a single extracted memory.
The case can depend on the transcript. The public input, recipe family,
registry placement, auxiliary configuration, layout and header function
are fixed for the experiment.

`WhirHonestStreamSemantic.joint` bounds acceptance without the joint
report or without a valid returned result by the same **2^-78**.
For the parent actually returned, every registered claim satisfies
both the output equation and `CanonicalPBS.Relation` with its canonical
trace. A claim may be chosen after seeing the result. The proof uses
one exceptional event for all these claims. The `checked` theorem
includes readiness, placement and the public output check.

The transfer is pointwise. `WhirHonestStreamTruth.statement` recovers
`WhirStatement.holds` directly from the two table proofs and the
circuit evidence. `WhirHonestStreamReport.original` restores the
original budget. The collector state is unchanged by extending the
analysis window and the original accepting result also succeeds in
that window. Uniqueness of the returned tuple fixes the parent, wire
and output. This avoids assuming a certificate for each selected case
or multiplying a fixed-case error by the number of possible transcripts.

The **2^-78** bound retains the long-collection allowance above because
the joint report includes the original history. The separate installed
package below has a different collector.

#### Full statement for the separately installed package

For the same fixed inputs and shared random oracle, let I(w) be the
compiled assignment installed from the selected job. The installed
collector recomputes the first group when it includes the gate row.
`WhirHonestStreamInstalledLaw.installed` proves

    Pr[w ∈ WhirStatement.violation(I(w))] ≤ 2^-78.

This bound includes both table measurements. The `joint` theorem covers
acceptance without the correct public output, the complete report or
a valid result certifying every registered PBS claim at the returned
parent. Each claim satisfies its output equation and the canonical
trace relation. `WhirHonestStreamInstalledGate.checked` gives the same
bound for the assignment returned by the capacity-checked audit.

The proof works for every layout without assuming that I(w) equals
C(w). Both collectors record the same job and stage tape before their
last commitment passes. The extra root pass only increases the length,
so the stage and fold checks for the shared job fit whenever the
installed history fits. The proof accounts for the installed fallback,
both measurements and cache checks on that history. As in the selector
proof, a 2^-105 allowance covers long collections in the report window
of 17 × 2^44 commands. The original verifier keeps its own budget.

`WhirHonestStreamInstalledLaw.either` bounds the probability of at least
one full statement violation across the two experiments by **2^-77**.
They can use the same oracle. No independence assumption is needed.

If the first group excludes the gate row (`Early`), the two collectors
are identical. This permits multiplicity rows in that group.
`WhirHonestStreamEarly.actual` proves equality of the selected and
installed assignments for every oracle, including failed sampling.
Then `either` gives **2^-78** for the union of full statement violations
and `outputs` gives **2^-81** for the union of incorrect acceptances.

#### Choosing the auxiliary configuration after oracle queries

`WhirHonestStreamAdvice` lets the verifier path and any valid
`WhirOodBinding.Auxiliary` configuration be chosen after seeing the
shared oracle. Each event asks whether **any** such choice fails on
that oracle. The public input, recipes, registry placement, layout and
header function stay fixed. For the capacity-checked output experiment,
the checked design fixes the inputs and placement.

| Choice of first generator | Incorrect checked output on either path | Full statement violation on either path |
| --- | --- | --- |
| Fixed before queries | 2^-80 (`outputAt`) | 2^-77 (`statementAt`) |
| Chosen after queries | 2^-64 (`output`) | 2^-61 (`statement`) |

The `programs` theorem proves that two configurations with equal
`first.w` produce identical selection programs on each path. This
holds even across different machine types, query budgets and grinding
parameters. Thus a fixed generator preserves the previous two-path
bounds without fixing the rest of the configuration.

Every eligible generator x satisfies x^(2^16) = −1 by `first.half`.
The polynomial X^(2^16) + 1 has at most 2^16 distinct roots in the
field. Taking a union over these roots costs at most 16 bits in the
bound. This accounts for choosing the generator after queries even
when the choices are correlated with the oracle. The original
fixed-generator guarantees remain available.

#### Choosing the layout after oracle queries

`WhirHonestLayoutRisk` also permits the row grouping and order to
depend on the shared oracle. Each bound covers both verifier paths,
every valid layout and all auxiliary choices in the indicated class
simultaneously. The public input, recipe family, registry placement
and header function remain fixed as above.

| First generator | Incorrect checked output | Full statement violation |
| --- | --- | --- |
| Fixed before queries | 115 / 2^81 (`outputAt`) | 115 / 2^78 (`statementAt`) |
| Chosen after queries | 115 / 2^65 (`output`) | 115 / 2^62 (`statement`) |

The layout contains an ordering function defined even outside each
group. Counting all such functions would charge for choices that
never affect a commitment. `WhirHonestLayoutCodes` instead records
each row’s predecessor, with the first row pointing to itself.
Following three links reaches the head of any group of four rows.
Equal predecessor maps determine equal slots, widths and all in-range
order entries. `WhirHonestLayoutPrograms` proves that these determine
both selection programs, including the decision to recompute roots.

Lean checks a list of 73 predecessor maps covering every layout.
Only 42 have a common head for row zero and the gate row. On the
other maps the two paths agree for every oracle. The union therefore
charges 73 + 42 = 115 single-path bounds, without an independence
assumption. The fixed-layout bounds above still apply when the
protocol fixes the grouping and order before queries.

#### Selecting a checked design through earlier oracle queries

`WhirHonestStreamRouting.routed` bounds incorrect output by **2^-81**
when a preparation program queries the shared oracle and chooses one
checked audit. The response may determine the public PBS claim, wiring,
registry, recipe family, header function, layout, generator and verifier
path. The capacity check still runs for the chosen design. The choice
rule is fixed before querying. It cannot inspect both final audit
outcomes and then choose which one to report under this bound.

The common profile consists of the two lookup setups, transcript index,
dimensions n, m and k, grinding mode, profile digest and context digest.
The verifier budget can vary. For each accepted case the preflight
check implies that its budget fits floor(2^140 / max(1,n)). The proof
uses this common analysis window for the linear challenge and retains
the actual case budget for counting commands.

The extra preparation may touch at most 2^29 distinct input streams
and must respect the existing nonce, coset and scalar query separation
rules. `WhirHonestStreamDesign.fits` derives the remaining cost from
the selected verifier’s acceptance, including the extra installed
root pass where applicable. The total stays within 110,580,000,000,000.
`WhirHonestStreamRouting.registered` bounds the event that an eligible
run accepts with any incorrect registered PBS claim at its returned
parent. Eligibility only examines the actual preparation path.
The probability is unconditional over the original oracle.

`WhirHonestStreamPrelude.output` discharges both preparation conditions
for up to 2,048 four-root passes. Each pass can use all earlier replies
to choose its grouping, context and rows, and the first root can select
the remaining row data. Early stopping is allowed. Each pass costs
at most 2^18 commands. This is a proof allowance for adaptive selection,
with no extra passes required by the existing verifier.

The result covers PBS outputs. The joint table measurements and full
statement still use the separate bounds above.

#### Unrestricted public preparation with adaptive request sets

`WhirHonestStreamSearch.unrestricted` bounds incorrect accepted
PBS output for the original unencoded routing program. The caller
can use any finite preparation program, including queries to the
nonce, coset and scalar inputs. The proof does not require a fixed
profile, a stream limit on that program, or a runtime filter.

The proof uses an auxiliary observation of the same oracle. The
observation uses only streams permitted by the separation rules.
For each possible observation result, form the set of distinct
requests still possible. For each profile r, take the maximum number
of those requests having profile r over all observation results.
Call this number **M(r)**. The bound is the sum over profiles of
**M(r) × rate(r,n)**, where n is the maximum number of distinct
stream keys in an observation log.

| Auxiliary stream keys n | Rate per request |
| --- | --- |
| n ≤ 2^29 | 2^-81 |
| 2^29 < n ≤ 2^47 | 3 × 2^-81 |
| Larger n with q ≤ 2^128 | Profile-specific `WhirHonestWideOpening.price` at q |
| q > 2^128 | 1 |

Here q = n + 110,580,000,000,000 − 2^29. The last two rows use
the remaining allowance for collection and the verifier.
`WhirHonestStreamRouting.budgeted` proves the underlying inequality
for any total allowance from q through 2^128.

The automatic observation in `unrestricted` determines the possible
preparation outputs with permitted streams fixed and all other
streams free. Mapping these outputs through the route deduplicates
requests. `observed` also permits a different guarded observation.
For instance, `WhirHonestStreamFeedback.standard` uses up to 2,048
adaptive four-root passes. `extended` permits up to 2^29 passes at
the second rate. Both use the requests compatible with the returned
observation on some shared oracle. The observation is a proof device.
Neither its execution nor enumeration of alternatives is required
by the verifier. A large width or observation cost can still make
the bound vacuous.

For a concrete case, let up to 2,048 adaptive root passes determine
two requests, each with its own fixed profile. Other fields can vary
with the root replies. A further arbitrary finite oracle program can
inspect both alternatives and choose either. `binary` bounds incorrect
accepted output by **2^-80**. More generally, `search` charges one
**2^-81** term per index. These results concern PBS output. They do
not extend the full-statement guarantee to the same rates.

#### One witness for the terminal checks, gates and both GKR chains

`WhirHonestStreamFoundation.foundation` is the first four conjuncts
of `WhirStatement.holds` with a single existentially quantified
memory assignment. It includes the terminal binding, all equation
checks, cubic gate correctness and GKR verification for both the blind
rotation and key switch. The parent and batch are the ones returned by
the accepted verifier. The two table measurements in the full statement
are separate obligations.

For each fixed profile, `WhirHonestStreamCircuit.simultaneous` uses
the same extraction for the gates and both GKR chains. It binds the
two delta checks to the joint execution before selecting the stage
registration. Their combined additional probability is at most
**q × 2^-174**. `WhirHonestStreamPrice.withDelta` verifies that this
still fits the original **2^-81** budget at the standard stream limit.
`WhirHonestStreamDesign.capacity` obtains the required space from
acceptance even if the PBS output happens to be correct.

`WhirHonestStreamJoint.unrestricted` charges the same profile widths
M(r) as the public preparation proof above. The first two rates stay
**2^-81** and **3 × 2^-81**. Above 2^47 observation streams the
profile-specific rate includes the additional delta term, with the
trivial bound when q exceeds 2^128. The same proof applies to the
adaptive passes (`passes`, `wide`) and to public feedback between two
root-dependent alternatives (`binary`, **2^-80**).

#### Remaining lookup measurement probability

For adaptive four-root passes with fixed table, advice and layout,
[the shared-history proof](#adaptive-headers-and-collector-choice-after-four-root-passes)
covers both measurements directly. The discussion below also applies
to broader preparation programs.

`WhirHonestStreamMeasurements.meaning` isolates the remaining event.
An accepted assignment has a witness for all four checks above, yet
no single witness satisfies those checks and both table measurements.
It is insufficient to check the two measurements on unrelated memory
assignments.

For the original shared-oracle program, use the notation P(q,t)
and B(q) in the public access section below. Retain only the accepting
audit logs that exhibit this remaining event. These logs are determined
by replay, with no additional verifier queries. On each retained log,
multiply the positive part of **P(q,t) − k × B(q)** by the fresh-oracle
probability of that log for audit q. Write **L(k)** for the sum.

- `exactGap` proves that **L(0)** equals the remaining event probability.
- `measurements` bounds that probability by **k × 2^-78 + L(k)**.
- `statement` adds this term to the adaptive circuit witness bound
  above to cover the entire statement.
- `reduced` proves **L(k) ≤ D(k)** for the all-log excess D defined below.
  The combined bound also pays for the circuit witness, so either
  bound can be tighter.

This decomposition is for analysis. Computing L can require enumerating
logs and testing semantic conditions. A small uniform bound on L for
arbitrary adaptive designs has yet to be proved.

#### Adaptive full-statement soundness across verifier profiles

A preparation program can select any checked design and either audit
on the same random oracle. The route from preparation answers to
requests is fixed before the run. For this result the designs may
differ in profile, dimensions and verifier budget. The preparation
has no 2^29 stream limit. Its overlap with the selected audit matters.

`WhirHonestStreamVerdict.loss` means that the audit returns an assignment
and its compiled verifier violates the full statement. The `determined`
theorem proves this event depends only on the actual audit log, including
the collector. The `certified` theorem recovers the accepted parent,
wire and output outside this event. This covers both lookup measurements,
the circuit checks and every registered PBS claim with its canonical trace.
The semantic test in the proof adds no verifier operation.

Count distinct byte coordinates shared by preparation and the chosen
audit. Hash replies use the first 64 bytes of the corresponding stream.
Repeated reads count once. `WhirHonestStreamScreen.bounded` proves

    Pr[full statement failure and at most k shared bytes] ≤ 256^k / 2^78.

With zero shared bytes throughout, `fresh` gives **2^-78**. For the
original program with unrestricted overlap, `original` adds the
probability of acceptance with more than k shared bytes. These are
joint bounds over the shared oracle. Conditioning on a particular
preparation outcome can change the failure probability.

`WhirHonestStreamExposure.weighted` also allows the preparation to
return a finite set of candidates. It bounds the probability that
**any** candidate fails within the overlap limit by the same expression
times the expected number of distinct candidates. Even choosing the
candidate after inspecting all their results is covered. The proof
partitions by preparation log, then by the actual log of each audit,
and applies the shared-byte bound only on compatible pairs.

Two Lean variants remove the need to assume a bound on overlap.

- `WhirHonestStreamScreen.checked` rejects when the observed overlap
  exceeds k. It retains the original log and all decisions within the
  limit. It may reject additional honest runs. Monitoring and counting
  coordinates could cost memory and time.
- `WhirHonestStreamDomain.isolated` tags preparation inputs on the
  same oracle and leaves audit inputs unchanged. It proves **2^-78**
  for any preparation and route. The `separated` theorem works for
  any tag whose input domain is unused by all reachable audits.
  The existence proof uses a tag longer than every reachable audit
  input carrying an observed byte. Enumerating those logs and using
  that tag can be impractical. Tagging preserves the preparation
  command count on the relabeled oracle and can change its replies.

These variants are formal experiments. The Rust verifier and its
transcript format are unchanged.

#### Short random preparation tags

`WhirHonestStreamSalt.bound` dispenses with the exhaustive search
for a disjoint input domain. Fix the preparation program and its
routing function. Sample an independent uniform n-byte tag once
for this experiment. Prefix every preparation input with the same
tag, including both hash and stream queries. The selected audit
uses ordinary untagged inputs on the same oracle. The tag itself
is unavailable to the programs and the routing function. They can
use the preparation’s replies.

    Pr[full statement failure] ≤ 2^-78 + 2^48 / 256^n.

| Tag size | Additional probability bound | Lean theorem |
| --- | --- | --- |
| 16 bytes | 2^-80 | `WhirHonestStreamSalt.short` |
| 22 bytes | 2^-128 | `WhirHonestStreamSalt.standard` |

The second term covers possible overlap. The overall bound still
includes the 2^-78 term. For an independent tag distribution with
maximum point probability ρ, `distribution` gives the additional
term ρ × 2^48. The uniform bounds average over the tag and oracle.
`existsTag` proves that some fixed tag attains the bound for the
given preparation and route. It supplies no guarantee for a particular
public constant or for a route chosen after learning the tag.

To see why adaptive routing is covered, fix a preparation log and
its resulting audit. If the audit can ever violate the full statement,
one such acceptance bounds its static dimensions. Consequently
`WhirHonestStreamReach.streams` bounds the number of distinct input
streams on **every** run of that audit by 2^48, including rejections.
When an audit log touches no input with the chosen tag, its probability
is unchanged by conditioning on the preparation log. For the other
logs, `WhirHonestStreamCollision.localBound` charges the original
probability of touching that tag. Each stream can match at most one
n-byte tag. Summing first over tags, then over preparation logs, gives
the stated bound without a factor for the number of designs.

This Lean experiment changes preparation inputs and preserves the
number of oracle commands on the relabeled oracle. It requires no
overlap monitor or enumeration of audit logs at runtime. The proof
does not verify tag sampling, native hashing cost or Rust integration.

#### Deterministic separation with one extra byte

`WhirHonestStreamSeparated` removes the sampled tag and collision
allowance in a variant with two fixed encodings on the same oracle.
The preparation is an arbitrary finite oracle program. Its result
selects one checked audit, including the profile, public claim,
recipes, header function, layout, auxiliary data and verifier path.

| Query input | External oracle input |
| --- | --- |
| Any preparation input x | FF followed by x |
| Audit input x starting with FE or FF | FE followed by x |
| Any other audit input, including the empty input | x |

FE and FF are hexadecimal bytes. Apply the encoding to the input
of every hash and stream operation, including stream starts. Leave
offsets and lengths alone. The logical transcript still uses the
original names. Both encodings are injective and their images are
disjoint. The `execution` and `commands` theorems preserve the result,
log up to relabeling and command count on the corresponding oracle.
Each input grows by at most one byte. This says nothing about the
wall-clock cost of hashing at a block boundary.

`WhirHonestStreamSplit.independent` factors the joint probability
of a preparation log and an audit log into their individual masses.
The `adaptive` theorem sums over possible preparation logs and applies
the bound for the audit selected by each log. There is no factor for
the number of designs and no common profile or preparation query cap.

- `WhirHonestStreamSeparated.output` bounds incorrect accepted PBS
  output by **2^-81**.
- `WhirHonestStreamSeparated.statement` bounds returning an assignment
  without a full certificate by **2^-78**. The certificate uses the
  encoded statement verifier and its actual returned parent, wire
  and output. It includes both lookup measurements, the circuit
  equations and canonical traces for all registered claims.

The routing function is fixed before preparation. Its only input is
the preparation result. The proof does not cover extra access to the
audit domain by the caller before selection. Domain labels alone
cannot enforce this restriction on a public hash function.

`compatible` compares two executions with the **same encoded
preparation**. If the ordinary selected audit never uses either
reserved leading byte, adding the audit encoding preserves the
entire result and log on that oracle. Preparation replies may change
relative to an untagged run. No Rust protocol change is included.

#### Public access before choosing an unencoded audit

`WhirHonestStreamPublic` applies to the original
`WhirHonestStreamRouting.program`. Preparation can read the same
random oracle as the audit, including the exact bytes that the
selected audit will use. The routing function maps the preparation
result to a checked request. No new encoding, fresh tag, query
disjointness test or independence premise is required.

The bounds depend on how strongly seeing the oracle can affect
selection. For each distinct reachable audit program **q** and
accepting transcript **t** of **q**, fix the bytes observed in **t**
and sample all other oracle bytes as usual. Let **P(q,t)** be the
probability that preparation then selects **q**.
`WhirHonestStreamInfluence.joint` proves the conditioning identity.
`formula` computes P by summing over compatible preparation logs,
charging a factor of 1/256 for each distinct byte still unspecified.

Let **F** be the sum over **q** of the maximum **P(q,t)** over
accepting logs, taking zero for an empty set. The two bounds are

- **F × 2^-81** for incorrect accepted PBS output (`output`).
- **F × 2^-78** for full statement violation (`statement`).

`WhirHonestStreamOptions.expectation` bounds F by an average count.
Start with one sampled oracle. Count each audit once if fixing some
accepting transcript of that audit makes preparation select it.
Average this count over the starting oracle. In particular, if all
such selections belong to a set of at most **m** audits for each
starting oracle, `menu` gives **F ≤ m**. The set may vary with the
starting oracle. If fixing a transcript can only select the audit
already chosen, the singleton set suffices.

For a concrete example, preparation may probe both collectors and
return a Boolean choosing between two fixed requests. The theorem
`binary` gives **2^-80** and **2^-77** respectively, regardless of
the number of shared reads in the finite preparation program.
A Boolean collector flag alone does not establish this bound if
other request fields also depend on preparation. For unrestricted
selection among many designs the factor can make the bound vacuous.
These are random-oracle results. They make no change to Rust.

#### Charging only the excess probability on accepting logs

For each reachable audit **q**, let **B(q)** be the probability that
preparation selects it. This is **P(q,[])** by
`WhirHonestStreamDensity.prior`. Choose a nonnegative threshold **k**.
For each accepting log **t** of **q**, multiply the following two terms.

- The positive part of **P(q,t) − k × B(q)**.
- The probability of **t** when running **q** on a fresh oracle.

Let **D(k)** be the sum over all such pairs.
`WhirHonestStreamFilter.original` proves the following for the
unchanged program with arbitrary finite public oracle preparation.

| Event | Probability bound |
| --- | --- |
| Incorrect accepted PBS output | k × 2^-81 + D(k) |
| Full statement violation | k × 2^-78 + D(k) |

This can help when a few rare logs have large selection bias.
The earlier F bound can be tighter when many accepting logs have
small positive bias. Both bounds apply to the same experiment.

A separate Lean variant, `checked`, keeps the result only when
**P(q,t) ≤ k × B(q)** on its observed audit log. It makes the same
oracle queries with identical replies (`sameLog`, `decision`).
At **k = 1**, `unit` proves **2^-81** and **2^-78** for arbitrary
preparation and routing. `selected` also bounds the joint probability
of selecting a particular audit and failing by its selection
probability times the corresponding rate. Thus for a positive-mass
audit the rates hold conditional on selecting it, before conditioning
on acceptance. The proof groups requests that run the same audit.

The test uses the preparation program and routing rule. The finite
sum in `WhirHonestStreamInfluence.formula` may require enumerating
all preparation logs and comparing audit programs for equality.
This is a mathematical test with no efficiency guarantee. It can
reject honest runs, and it is absent from the Rust verifier.

#### Full statement after adaptive header selection

`WhirHonestStreamHeaderRisk.statement` covers the original routing
program after arbitrary finite preparation on the same public oracle.
It covers both lookup measurements on the same memory assignment,
including when the selected header depends on replies outside the
permitted observation streams. The bound depends on how many header
values remain possible at each tuple of initial roots.

Group requests by their checked table, first auxiliary generator,
layout predecessor map and effective collector choice. Where the
gate row is outside the first group, both collectors return the same
assignment. The effective choice then counts once.
`WhirHonestStreamKeys.normalize` proves that each group can use one
representative with its header function replaced.

For a group j, fix a tuple R of the four initial roots of its
representative. Across all oracle worlds producing R, retain only
runs where preparation selects this group and the audit accepts.
Count the distinct values of the selected header function at R,
including all fields used to write the proof. Let **m(j)** be the
maximum count over R and **M** the sum of m(j) over groups.

| Event | Bound |
| --- | --- |
| Incorrect accepted PBS output | M × 2^-81 |
| Full statement violation | M × 2^-78 |

`WhirHonestStreamHeaders.localize` proves that two header functions
agreeing at R return the same assignment on this run. The proof ranks
the possible values separately at each R. Rank i defines a single
header function across all R, using a default where rank i is absent.
`WhirHonestStreamAlternatives.cover` shows that the resulting fixed
requests reproduce every accepted assignment. The theorem `total`
bounds M by the number of distinct reachable requests. The gap can
be large. For example, if the selected header is unique at each R
in one group, that group costs at most one term even when preparation
chooses among many different functions.

`WhirHonestStreamHeaderMenu` gives explicit rates without enumerating
accepting logs. Fix a checked table and a menu of N header values for
each generator, predecessor map, effective collector and root tuple.
The preparation result and R can select any index. Preparation may
also choose the layout, collector and auxiliary data.

| First generator | Full statement bound |
| --- | --- |
| Fixed | 115 N × 2^-78 |
| Selected from a pool of G generators | 115 G N × 2^-78 |
| Unrestricted | 115 N × 2^-62 |

The factor 115 counts 73 layout codes and 42 additional collector
choices. These are analysis bounds. The verifier executes only the
selected request. Large numbers of possible tables or header values
can still make the general bound vacuous. No Rust changes or extra
oracle calls are required.

#### Adaptive choice of the seed and wiring

Fix the case, claim, auxiliary memory and two encoded reader banks.
A ready table supplies a seed and wiring at each digest, together
with the existing capacity check. `WhirHonestStreamEntries.recover`
reconstructs any ready table from these components.

Only one entry is used. Row zero gives digest d before the table
determines the other rows. Two tables agreeing at d produce the
same four initial roots and producer task on that oracle world.
`WhirHonestStreamSnapshot.same` covers a successful draw, a failed
draw and a draw with invalid positions. The latter two use the
original query plan. `WhirHonestStreamEntryReplay.localize` proves
that both collectors return the same audit result. This equality
concerns the assignment returned on that world. It makes no claim
that two programs have identical query traces.

For each d, offer E possible entries. For each entry index, first
generator, layout code, effective collector and root tuple, offer H
possible headers. An arbitrary finite public oracle program can
choose different entry indices at different digests. Its output can
also select the layout, advice, collector and header index.
`WhirHonestStreamEntryMenu.replay` proves that at least one of E
fixed tables reproduces each run. Table j uses entry j at every d.
The header still uses the realized four roots. The verifier runs
once on the original shared oracle.

| First generator | Full statement bound |
| --- | --- |
| Fixed | 115 E H × 2^-78 |
| Unrestricted | 115 E H × 2^-62 |

For fixed advice, layout and collector, `WhirHonestStreamEntryWidth`
allows arbitrary entry and header functions selected by preparation.
It derives the following count from accepting runs alone.

1. At each first digest d, keep the distinct entries selected on
   accepting runs with that digest.
2. For each such entry, count distinct selected headers at each
   realized root tuple starting with d. Take the maximum over tuples.
3. Sum these maxima over the entries at d. Let W be the maximum
   of these sums over d.

The resulting bounds are **W × 2^-78** for full statement failure
and **W × 2^-81** for an incorrect accepted PBS output. The proof
assigns ranks separately at each digest to pairs of an entry and
a header rank. Each rank defines one fixed request across all
digests. The header function can recover d from the four roots.
For example, if each digest determines a single accepting entry
and each tuple determines a single accepting header, W is at
most one regardless of the number of distinct selected tables.
These bounds can still be loose if many alternatives survive at
the same digest and tuple. Computing W is a proof device and adds
no verifier work.

#### Joint count for unrestricted request selection

`WhirHonestStreamSchemaRisk.statement` and `output` apply to the
original routing program with any finite public preparation and any
function from its result to a request. Preparation can change the
claim, case, encoded banks, auxiliary memory, layout, advice and
collector on the same oracle. There is no fixed menu or bound on the
number of shared bytes in these two theorems.

Consider only requests selected on at least one accepting run.
Group them by case, claim, auxiliary memory, encoded reader banks,
first generator, layout predecessor map and effective collector.
A rejected table cannot contribute because acceptance implies
that its capacity check passed.

For each group, use the advice, layout and collector of one of its
members. Keep each request's own seed and wiring function and its
header function. `WhirHonestStreamSchemaKeys.normalize` proves that
this replacement preserves the audit result on every oracle world
for requests in the group. The roots used for counting are those
of the normalized request. The proof requires equality of results
without requiring equality of the query traces.

Compute W from the preceding section separately in each group.
Include a run in a group's count only if its original preparation
selects that group and its audit accepts. Let **S** be the sum of
the resulting widths, with S = 0 if no request can accept.

| Event | Bound |
| --- | --- |
| Incorrect accepted PBS output | S × 2^-81 |
| Full statement violation | S × 2^-78 |

`WhirHonestStreamSchemaRisk.certificate` gives one exceptional set
for the full statement. Outside it, each accepted assignment gives
the terminal, gate, GKR and lookup guarantees on one memory witness.
`WhirHonestStreamSchemaCount.total` bounds S by the number of distinct
requests that can accept. At any first digest, each group's payloads
split by the selected entry. The maximum header count for an entry
cannot exceed the number of payloads in its part. The groups in
turn partition the accepting requests.

This bound can improve on counting whole tables when selected
requests differ at unused digests. It can still be vacuous if many
groups or many alternatives at one digest are possible. In particular,
it does not give a uniform small constant for arbitrary public
preparation.

#### Adaptive headers and collector choice after four-root passes

Fix the checked table, advice and layout before preparation.
`WhirHonestStreamFrontPrelude.statement` bounds the full statement
loss of the routed verifier by **2⁻⁷⁸**. Preparation may run up to
2²⁴ four-root passes on the same oracle. Each pass can depend on the
earlier roots. The result can select both the header function and
whether to use the installed collector. The header function itself
receives the final four roots. There is no factor for the number of
possible headers or for choosing between the two collectors.

`WhirHonestStreamFrontPrelude.certificate` gives one exceptional set
of that mass or less. Outside it, each accepted assignment has a
certificate covering the terminal, gate, GKR and both lookup checks
on a single memory witness. The proof records the preparation result
alongside the collector state and transfers the certificate back to
the original routed program.

For other preparation programs, `WhirHonestStreamFrontRouting.bounded`
requires the early query restrictions, clean tree histories and at
most 2⁴² preparation commands per run. Each four-root pass costs at
most 2¹⁸ commands and satisfies both history conditions by construction.
The long collector tail is included in the bound. If preparation
also chooses the table, advice or layout, the earlier counting bound
still applies and can be vacuous.

#### Full 80-bit bound with checked physical row counts

`WhirHonestStreamEighty.statement` sharpens the preceding full-statement
bound to **2⁻⁸⁰** when rL + rR ≤ 1,199,467,160,535. Each of rL and rR
counts the coefficients in a deferred batch, one per physical row.
The new Rust layout check caps each batch at 2³⁹, so two admitted
batches fit this limit. `LiftCall.soundness_size` proves this implication
from two extracted admissions when the modeled dimensions agree with
their respective row sums.

The joint history fits 20 × 2⁴² commands outside the collector tail.
It reserves 2⁴² for preparation, up to 2⁴⁶ for the primary verifier
and the balance for collection, including the optional preliminary
root. `WhirHonestStreamEightyPrice` bounds the opening charge by
27 / 2⁸⁶ and the combined registration, opening, stage, fold and cache
charge by 28 / 2⁸⁶. Keeping the two probe costs separate until the
final addition leaves room for the 2⁻¹⁰⁵ collector tail.

`WhirHonestStreamEighty.certificate` covers all four-root preparation
plans up to 2²⁴ passes with the same fixed settings as above. Outside
one exceptional set, every returned assignment satisfies the full
statement and its public PBS output equals the canonical computation.

`WhirHonestStreamEightyMachine.randomized` permits a finite private tape
to select a causal preparation machine, its initial state and both
decision rules. The machine may stop adaptively. The event counts
submissions within 2⁴² commands on paths that respect the early query
domains and clean tree conditions. Pruning other paths preserves the
complete observation log and answer on counted paths. The probability
is over the original oracle and independent tape, with no conditioning
on whether a path qualifies.

`WhirHonestStreamEightyPublic.binding` proves that the chosen assignment
has exactly the public claim in the table, for both collector paths.
With the per-batch row check in place, `falseAcceptance` gives a direct
bound of 2⁻⁸⁰ on acceptance of a false public claim for the four-root
plans. The `randomized` theorem in the same module bounds acceptance of
a false public claim at any eligible stopping time in the machine
experiment described above.

These results fix the checked table, advice and layout before oracle
access. The public row check is enforceable. The private query history
conditions are proof restrictions. An unrestricted prover can query
reserved inputs, select other proof components or try multiple
continuations. Extending the bound to those choices remains open.

#### Shared prequeries and selection of a false claim

The following results use the same per-batch row check. They leave the
wire format and verifier unchanged. All probabilities refer to the
original shared classical oracle. A separate random tape appears only
in the proof.

**Fixed table, advice and layout.** Split preparation queries by input.
Keep the replies for one class of inputs shared with the verifier.
For the comparison experiment, answer all other preparation queries
from an independent tape. The retained log must have at most 2⁴²
reads and hashes, respect the early domains and satisfy the clean
tree condition for every world. Stream starts reveal no bytes.
The choice `WhirHonestStreamSplitProgram.ordinary` excludes reserved
domains and tree nodes, so only the length check remains.

Let k count distinct byte positions that preparation read in the other
class and the selected audit read again. A hash and a stream read at
the same input share positions 0 through 63. Repeated reads of one
position count once. `WhirHonestStreamSplitAudit.falseAcceptance`
bounds the probability that the retained log qualifies, the count is
at most k and the verifier accepts a false public claim by
**256ᵏ × 2⁻⁸⁰**. This is a joint probability. It gives no conditional
guarantee after filtering the runs. For k = 0 the bound is 2⁻⁸⁰,
even if preparation made many other queries to reserved inputs.
For k = 1 the bound weakens to 2⁻⁷².

`WhirHonestStreamSplitMachine.randomized` gives the k = 0 result for
ordinary inputs and a finite independent private tape. It counts the
machine's submission at any finite stopping time. Once the machine
returns, additional fuel preserves its result and trace. Taking the
increasing union over fuel limits adds no factor for stopping time.

**Adaptive choice of the entire request.** A finite oracle program
can select the checked table including the claim, advice, layout,
header function and collector. `WhirHonestStreamSplitRequest.fresh`
bounds false acceptance together with zero shared byte positions by
2⁻⁸⁰. Here all preparation inputs are on the independent side of the
comparison. There is no restriction on preparation length.

For overlapping histories, `WhirHonestStreamSplitRequest.exactRisk`
computes the probability of false acceptance for that program.
For each possible failing audit log r, let P(r) be the probability
that a fresh oracle agrees with its recorded bytes. Let A(r) be the
probability that preparation selects any request that can accept a
false claim along r when the bytes of r are imposed on preparation.
Let B(r) be the selection probability without imposing those bytes.
Pool the requests before comparing the two probabilities.

* The exact probability is Σᵣ P(r) A(r).
* `residual` bounds it by **2⁻⁸⁰ + Σᵣ P(r) max(0, A(r) − B(r))**.
* `unbiased` proves the 2⁻⁸⁰ bound if imposing r can never cause
  preparation to start selecting a request that fails along r.
  The selected request itself may change.

For the fixed settings above, `WhirHonestStreamSplitSelection`
compares imposing all of r with imposing just its retained bytes.
It counts eligible paths and uses the full statement loss to cover
false acceptance.

The remaining term concerns selection using oracle replies. A prover
that tests several candidates and submits one after seeing its audit
can change A(r). Neither the row cap nor the query count alone proves
the required bound on this change. The verifier cannot inspect the
prover's private queries. The 2⁻⁸⁰ result for fresh or unbiased
selection therefore leaves general malicious selection open.

#### How much can a prover gain by switching requests?

For **public PBS false acceptance**, the fixed-request bound sharpens
to 2⁻⁸¹. `WhirHonestStreamContactBase.canonical` proves that equality
with the computed output implies the canonical trace relation.
`fixedRisk` then transfers the existing wrong-output bound through the
claim binding and row guard. This leaves 2⁻⁸¹ for adaptive selection
under an overall target of 2⁻⁸⁰. The improvement applies to the public
claim. The full internal witness statement has its own bound.

There are three ways to account for that remaining budget.

1. **First changed reply.** For each preparation tape, impose each
   possible failing audit log in turn. Keep logs that become failing
   choices on replay and were absent from the original choice's
   failure set. `WhirHonestStreamContactCharge.partition` assigns each
   such log to the first preparation command whose observed bytes
   change. The log contributes its original oracle probability once.
   An expected total contribution of at most 2⁻⁸¹ suffices. This
   calculation can overestimate the advantage because some formerly
   failing choices disappear.
2. **One more reply.** `WhirHonestStreamChoiceTree.compress` works
   backwards through a finite preparation tree. At each prefix it
   compares choosing a request after the next reply with choosing
   one of the same requests before that reply. Both choices use the
   same oracle for the audit. For 2⁴² preparation commands, a uniform
   bound of 2⁻¹²³ on this conditional advantage suffices.
   `WhirHonestStreamChoiceBudget.witness` proves that a violation of
   the target would require a prefix and a response-dependent choice
   that exceeds this margin against every fixed alternative in that
   choice. The existence of such a prefix alone would say nothing
   about how likely the prover is to reach it.
3. **Average over actual prefixes.** Fix a preparation program and
   the function mapping its outputs to requests. At a prefix of
   length i, choose the request with the largest conditional
   false-acceptance probability among all requests reachable by that
   program. Include completed runs unchanged. Write V(i) for the
   resulting probability averaged over prefixes. The maximizer is a
   mathematical choice over a finite menu and may be expensive to
   compute. `WhirHonestStreamChoiceBest` proves that this selection
   is causal in the oracle model, uses at most i commands and covers
   every submission made by that program within i commands.

`WhirHonestStreamChoiceMass.exactRisk` computes the conditional
probabilities in these comparisons. For a compatible failing log
requiring d distinct bytes still unknown at the prefix, add 256⁻ᵈ.
An incompatible log contributes zero. Hash and stream reads share
positions. Repeated answers cost nothing, and a partially overlapping
read can increase a log's score only through newly learned bytes.

`WhirHonestStreamChoiceChange.ledger` gives the exact increment
V(i+1) − V(i). At each new prefix, compare the new maximizing choice
and the previous maximizing choice **on that same new prefix**.
Multiply the difference by the prefix probability and sum over all
new prefixes. A change of request between tied choices costs zero.

`WhirHonestStreamChoiceValue.criterion` proves that for all finite
preparation programs and request mappings, the q-command public
false-acceptance bound b is equivalent to the following inequality
for every such program and mapping.

```text
V(0) + Σ_{0 ≤ i < q} (V(i+1) − V(i)) ≤ b
```

Here V(0) ≤ 2⁻⁸¹. A bound on the sum of at most 2⁻⁸¹ for q = 2⁴²
would suffice. **The uniform numerical bound on this sum remains
open.** This experiment counts one selected submission and measures
preparation commands separately from the verifier work. These
calculations add no checks or oracle calls to the Rust protocol.

#### Soundness with public data derived from the parent

**`WhirHonestParentChecked.sound` proves a false-acceptance probability
of at most 2⁻⁸⁰** for one adaptive submission to the modified Lean PBS
verifier in the classical random-oracle model. The failure event is
acceptance with a wrong public output or a failure of the canonical
PBS trace relation. The prover may read and reuse any oracle reply,
including scalar, nonce and coset replies, before selecting the entire
checked request. The prover and verifier share the oracle.

The verifier fixes the profile, scalar sampling fuel and a deterministic
public decoder before the prover starts. The decoder takes the exact
parent seed input bytes, including the prior transcript frames and
the auxiliary finish frame. It returns a public PBS request or rejects.
The verifier checks its profile and compares its public claim to the
submitted claim. It compiles the circuit and both lookup vectors from
the decoded request. These values may depend on the parent. Two
submissions with the same parent cannot change them by supplying
different advice outside that transcript.

| Quantity | Bound in the checked game |
| --- | ---: |
| Prover oracle commands before the submission | 2⁴² |
| Verifier oracle commands including the selected collector | 110,580,000,000,000 |
| Combined allowance used in the proof | 115,000,000,000,000 |
| Physical rows per lookup batch | 2³⁹ |
| Circuit equation count n | 2⁹⁴ |

The verifier rejects on budget exhaustion. The profile fixes both
lookup setups, index, dimensions, grinding mode, profile digest and
context. Both 17- and 18-bit grinding are covered. The bit count
describes a probability at these command limits. It does not establish
an expected attack cost, a 128-bit bound, zero knowledge or quantum
security.

**Why scalar reuse is covered.** Each fixed decoder defines one function
from parents to public circuit data. The proof places the entire prover
and lookup prelude in the wire-producing program. The gate and WHIR
arguments can therefore charge a scalar challenge to its first exposure
in that program or in the verifier. There is no restriction on how the
producer chooses its parent or proof. The one function used in the proof
only needs to agree at the returned parent. A malformed input cannot
reach acceptance. `WhirPbsCase.registered` supplies registration for the
compiled claim, and `WhirPbsRelation.correct` yields the PBS output.

The Lean files in `FormalProof4FHE/HasteBoots` divide the argument as follows.

* `WhirHonestParentKernel.machine` covers any producer of a parent
  and wire. `WhirHonestParentPrice.full` verifies the numerical bound.
* `WhirHonestParentSubmission.sound` takes a direct submission of
  a public claim, parent and wire. Its separate limits are 2⁴⁵ prover
  commands and 2⁴⁶ verifier commands.
* `WhirHonestParentChecked.verify` runs the row check, either collector
  and the lookup prelude with both stage replays. Its `finish` uses the
  decoded public rows for the scalar and opening checks. Its `sound`
  theorem uses the limits in the table.
* `WhirHonestParentPublic.sound` applies to the earlier checked verifier
  on runs satisfying `admissible`. These require the profile and fuel
  checks and agreement with the public rule at the accepted parent.
  The earlier unrestricted request model allows the circuit to vary
  independently of the parent. Its scalar-selection issue remains open.
* `WhirHonestParentReuse.replay` compares a successful collection and
  staged lookup prelude with the same collection followed by the staged
  compiled verifier core. When the returned parent gives the same
  circuit and lookup vectors and the claim and fuel match, the verifier
  result and ordered oracle log are identical. This permits caching the
  public rows. The equality does not measure local CPU or memory costs.

**Concrete Lean decoder.** `WhirHonestDecoderSound.sound` specializes
the checked theorem to `WhirHonestDecoderPublic.parse`. Its `direct`
counterpart uses the separate direct-submission limits above. The
`binding` theorem traces every accepted checked claim to the actual
parent returned by the prelude. This includes both input ciphertexts
and the output, with the public key and NAND parameters taken from the
fixed plan.

* `WhirHonestDecoderParent.exact` recovers the prior frames and finish
  tuple from the full child seed query. Re-encoding checks the fork
  label, context, request size and the absence of extra bytes.
* `WhirHonestDecoderPrefix` frames the profile digest, typed prime,
  schedule, trusted descriptor and hash suite. `WhirHonestDecoderWire`
  checks the Virtual-NTT marker and the version 13 binding at a fixed
  position. It checks the setup, 17 contexts and four source lengths.
  Later frames remain part of the parent. The decoder leaves their
  protocol checks to the verifier.
* `WhirHonestDecoderClaim.exact` enforces the mask lengths and canonical
  Goldilocks representatives. Field words occupy eight little-endian
  bytes. Vector lengths use standard bincode integers.
* The decoder selects the package and layout at the auxiliary root
  and checks row capacity and gate availability. It returns a request
  specialized to the actual parent. `WhirHonestDecoderPublic.origin`
  characterizes successful decoding. Its `admission` theorem proves that
  a parent carrying the specified binding for a well-allocated request
  passes the decoder and profile check. `WhirHonestDecoderRows.matchRows`
  supplies the public-row agreement needed for replay when the original
  request and both nonempty lookup groups are used.

**Deployment boundary.** The verifier fixes a public plan before the
prover starts. It supplies the serialized descriptor, trusted setup,
contexts, digit count, level counts, typed evaluation key, registry
and layout rules. The registry includes the parent-dependent lookup
messages. The proof does not derive these rules from Rust or establish
that the typed key matches the serialized setup commitments. Proving
that an honest Rust run produces the prescribed binding, allocation and
public rows remains separate from the decoder round trip. In particular,
admission alone does not imply that an honest proof passes every check.

Run `scripts/check-whir-parent-bytes` in FormalProof4FHE to compare the
byte parser with a Rust auxiliary fork query. The example uses Rust
Goldilocks serialization, commitments and the transcript audit hook,
with synthetic setup and statement tuples. It checks framing and field
order for one fixture. The deployed verifier, resource translation and
concrete hash security remain separate obligations.

#### Completeness of the checked PBS verifier

`WhirHonestCompleteCanonical.completeness` proves an upper bound of
**2⁻¹²⁸ on honest rejection** in the shared random oracle model.
Fix two input ciphertexts, the public plan, the honest arithmetic data,
the finite seed table, the observation programs and the submission
function before sampling the oracle. The output is computed by
`WhirPbsRelation.result`. Success means the bounded prover returns a
wire and `WhirHonestParentChecked.verify` returns a result within
110,580,000,000,000 commands using `WhirHonestDecoderPublic.parse`.
The failure event includes failure to produce the wire. The separate
false-acceptance bound above remains 2⁻⁸⁰ under its own resource limits.

**What the proof checks.** The producer samples the lookup branches
and stages, mines four auxiliary nonces and four more for each main
opening, and builds the proof from the committed rows. The proof
accounts for scalar exhaustion, reciprocal failures, the VEIL batch
point hitting the evaluation domain, and nonce exhaustion. The nonce
estimate covers all seeds together, including seeds chosen after earlier
draws. The two main histories can overlap each other and the auxiliary
history. The proof uses no independence assumption between phases.

The Lean verifier now replays both registered stages **inside the
lookup log**. Previously the collector could record the draws in its
own log while the lookup audit required them in a different log.
`WhirHonestParentChecked.receipts` supplies the two replays, with their
full cost included. This change affects the Lean verifier only.

**Sufficient sizing checks.** For the standalone layout, the following
conditions suffice for the numerical part of the theorem.

| Parameter | Condition |
| --- | --- |
| Scalar trials | 9 through 32 |
| Grinding difficulty | 17 or 18 bits, up to 267 × 2ᵍ trials per search |
| Lookup attempts | At least one |
| Physical rows | At most 2³⁹ per side |
| Total main groups | At most 2³², with both sides nonempty |
| Gate dimension k | At most 2³² |
| Lookup producer budget | At most 2⁴³ |
| Joint sampling budget × finite candidate capacity | At most 2¹²⁷ |

Let F denote scalar trials, R the combined row count, G the combined
group count, J the joint sampling budget, and B the lookup producer
budget at the configured retry limit. The four roots cost 262140
commands. `WhirHonestCompleteBudget.closed` gives the following verifier
upper bound, charging repeated physical groups separately.

```text
J + 262140 + B + (R + 2k + 66)(F + 3) + 2121G + 21028
```

The first sampling pass uses one lookup attempt. Bounding that pass
by the configured retry budget gives J ≤ 262140 + B + (R + 8)(F + 3).
At the maxima in the table the resulting upper bound is
103,968,273,882,170 commands.
`WhirHonestCompleteSize` checks the cap and the finite candidate bound.
The two 2⁴⁶-command histories in the rejection proof cover honest
sampling and mining. They do not certify a 2⁴²-command Rust prover.

For the rejection calculation, write M = (2⁶⁴ − 2³² + 1)⁴,
L = 2⁻¹⁸³, Q = 2⁴⁷ and H = 2⁴⁶. Using the maxima for the candidate
product and the four continuation profiles, the inequality proved in
`WhirHonestCompletePrice.numeric` reduces to

```text
2H × (L + 2²⁰/M) + (2¹²⁷ + Q)/M + 6Q × L + 15/2¹³³ ≤ 2⁻¹²⁸.
```

The first term pays for both main histories. The last term pays once
for failure of the shared nonce search guarantee.

**Honest input obligations.** The theorem is conditional on the
following construction properties. It does not assume a successful
verifier run, successful mining, or independent oracle draws.

* `Space` and `Envelope` require room for the compiled circuit and
  well-sized public binding frames. `WhirHonestCompleteInputs.Inputs`
  requires a valid template and the two arithmetic messages, including
  the nonzero conditions and the encoded claims, on sampled inputs.
* `WhirHonestCompleteAssembly.Submitted` requires the ordinary collector
  path, the same branch producer, the fixed profile, fuel and claim,
  and agreement on multiplicities. The generated parent and body must
  be the ones written into the request. Both stage headers must contain
  the corresponding GKR challenge prefix. The route and seed rows must
  pass the static checks.
* `WhirHonestCompleteConstruct.Generated` specifies the selected table
  metadata, commitments, mask and polynomial encoding. The compact
  payload must come from `WhirHonestCompletePayload.produce`.
  `WhirHonestCompleteTables` proves that sharing paths preserves every
  opening. `WhirHonestCompleteHistory.adaptive` supplies log inclusion
  for a bounded selection, stage and mining schedule.

These are obligations for an instantiation. The theorem does not
construct every table, mask and request from two ciphertexts alone.
Applying it to deployed parameters still requires establishing these
conditions for the chosen prover and connecting the Rust execution
to the Lean model. The random oracle abstraction and concrete hash
and randomness assumptions remain separate.

#### Concrete direct PBS instance in Lean

`WhirHonestNativeTheorem.guarantees` gives three bounds for **one fixed
public plan per input pair** in the classical random oracle model.
The public key, public digests, two ciphertexts, bounded source rows
and mask memories are inputs. The construction computes the final
blind rotation and the canonical key switch. It builds the arithmetic
data and the direct proof without assuming that a proof passes.

| Experiment | Resource restriction | Probability upper bound |
| --- | --- | --- |
| Direct prover fails to return an accepted proof | Nine scalar trials, one lookup attempt, 17 or 18 grinding bits | 2⁻¹²⁸ |
| Direct submission accepts a false PBS claim | Prover oracle log cost at most 2⁴⁵ | 2⁻⁸⁰ |
| Checked submission accepts an incorrect table claim | Prover oracle log cost at most 2⁴² and verifier cap 110,580,000,000,000 | 2⁻⁸⁰ |

These are single-submission bounds. In particular, the last row
provides no guarantee that an honest checked submission succeeds.
The two soundness events include the cost restriction. The theorem
does not condition the probability on meeting the restriction.

**Setup and submission use separate experiments.**
`WhirHonestNativeTheorem.preprocessing` bounds failure to sample a
usable arithmetic package by 2⁻¹²⁸. Given a successful sample,
`WhirHonestNativeRun.generate` fixes the registry and wiring before
submission. `WhirHonestNativeResult` applies to every such fixed
output. The combined theorem uses `prepare`, which picks one good
sample by classical choice. It is an existence construction. The
submission bound uses a fresh oracle and excludes setup failure.
Do not apply it to a setup chosen from the submission oracle's
history. The checked completeness theorem above handles shared
histories under its separate construction obligations.

**Parameters and scope.** The ring size is 1,024 and the LWE dimension
is 728. Blind rotation uses 8-bit digits at 8 levels and key switching
uses 5-bit digits at 13 levels. The circuit has 2²² equation slots,
1,745 auxiliary gates and gate dimension 11. Public digit values
account for 2,983,641 linear rows. The two width-four banks have
18 and 13 lookup requests with domains of size 2²¹ and 2¹¹.
`WhirHonestNativeInstance` fills each table with consecutive integers
at its measured height. Every source cell may take any value from 0
through 30, inclusive, since the shortest table has 31 entries.
These auxiliary range checks are independent of the PBS digits.
The direct instance uses one registered stage per bank with 186
and 25 physical rows. The initial checked reader and payload fields
are templates only.

Run `scripts/check-whir-native-geometry --source ../HasteBoots`
from FormalProof4FHE to check the measurements against a temporary
instrumented archive of the Rust HEAD. At HasteBoots revision
`3ee5d90`, the default, 17-bit and ZK benchmark runs agree on lookup
heights, source counts and the 41-table, 186-row, six-stage lift.
The 1,745-gate measurement comes from v14. The direct Lean instance
uses a public accumulator and combines choices from different runs.
The measurements establish neither transcript equivalence nor zero
knowledge for either Rust version.

#### Concrete lookup and registry reconstruction in Lean

`WhirHonestNativePreparation.fixed` instantiates the lookup rows from
the PBS trace. The 18 blind-rotation requests use the packed digits and
flags, and the 13 key-switch requests use radix-32 digits with borrow
comparisons. The construction also computes grouped source and key
roots. For fixed inputs, the probability that the source-root
consistency certificate fails is at most 2⁻⁴⁶⁰. This bound covers the
43 source descriptors. It does not certify every opening in a complete
proof. The fixed-plan bounds inside the certificate still use separate
oracle experiments for preprocessing and submission.

The checked construction has an additional issue. The initial circuit
template contains zero multiplicity claims. The prover writes the claims
from the sampled chains and auxiliary memory. Decoding a proof against
the initial template would therefore require an unjustified equality.

The Lean construction adds a canonical suffix to the parent after the
public PBS frame. `WhirHonestNativeRecord.issue` emits the four initial
roots followed by the replies consumed by the branch producer and
stage sampler. The program determines each reply length. The decoder
rejects truncated and trailing data. The suffix uses frames of at most
65,536 message bytes with the label `HasteBoots v13 lookup replay`.
The initial Merkle tree hash histories are omitted. The replay theorem
preserves the oracle-call count. It gives no CPU or proof-size estimate.

`WhirHonestNativeDecoder.origin` recovers the public statement from the
ciphertext frame independently of registry reconstruction. The decoder
uses the reconstructed wiring to compile that statement and checks
placement at the decoded parent. `WhirHonestNativeReady.sampledReady`
proves the arithmetic prerequisites for nonce search on the same
oracle given a successful sample and the static request checks.

**Stage selection.** A successful guarded producer supplies both GKR
challenge prefixes. `WhirHonestNativeAnchor.both` derives them from
the combined branch log. `WhirHonestNativeHeaders.prepare` writes the
prefixes into the two stage plans with the original oracle history.
The decoder reads the branch replies first to reconstruct the plans,
then strictly replays the complete record. The two prefixes do not
require separate copies in the proof.

`WhirHonestNativeRoute.checked` bounds the probability of a checked
submission accepting an incorrect table claim with adversary cost
at most 2⁴² by 2⁻⁸⁰. The same public decoder is fixed for every header
choice. `WhirHonestNativeRoute.decoded` proves that this decoder reads
the sampled circuit when the producer emits the selected recipe, the
collector succeeds and the parent has the emitted prior transcript.

**Adaptive stage sampling.** `WhirHonestNativeInitial.roots` and
`WhirHonestNativeInitial.same` prove that installing the two stage
headers preserves the initial root program and checked branch producer.
The selector charges at most 262,140 queries for the roots and 193,646
for the two branches. The selected replay costs at most 2⁴⁵ queries.
`WhirHonestNativeExposure.included` places the stage observations in
the shared 2⁴⁶-query history, including the cost of selection.

`WhirHonestNativeShared.raw` charges sampling failure for the fixed
initial recipe and a single failure event for this shared history.
`WhirHonestNativeRecovery.fixed` bounds failure of request recovery and
arithmetic readiness by 2⁻¹²⁸ for all subsequent root bindings, cursors
and bodies. Recovery requires a parent with the emitted prior transcript.
The same theorem gives the 2⁻⁸⁰ checked soundness bound for the same
fixed decoder at the 2⁴² adversary budget.

**Installed headers.** `WhirHonestNativeParents.roots` preserves the
first three commitments through retargeting, reader installation and
registry placement. The fourth commitment may change. Both branch
parents depend only on the first three. On the same success event,
`WhirHonestNativePrefixes.written` proves the header conditions for
both installed stage packets, for every later header and proof body.
`WhirHonestNativeReceipts.bound` constructs the parent from the
installed assignment. It bounds the probability of losing either the
prelude frame certificate or decoder recovery at that parent by 2⁻¹²⁸.
This result uses the same sampling event and adds no failure term.

**VEIL openings.** `WhirHonestNativeBlinding.install` replaces the
empty suffix of the initial stage template. It takes the mask and
row tails before header selection, then writes the folded tail and
the masked right hand side after the row draws. The pad for each
row comes from its decoded claim terms and the auxiliary memory.
`WhirHonestNativeUnmask.unmasked` proves equality of the domain word,
weighted evaluation and both DEEP evaluations with the source row.

`WhirHonestNativeVeilRun.bound` gives a joint 2⁻¹²⁸ failure bound for
the frame certificate, decoder recovery and the two configured opening
inputs. The mask reader uses the selected packet's weights and points.
`WhirHonestNativeVeilReader.wire` proves that this reader preserves
stage replay. The result holds for fixed blinding inputs and makes no
claim about their distribution or hiding properties.

**Grouped blind rotation commitments.** For fixed trusted inputs,
ciphertexts and context, `WhirHonestNativeGroupLayout.numeric` bounds
failure of the 41-table slot check by 2⁻⁴⁶⁸. The three groups contain
23 witness tables, 16 evaluation-key tables and two flag tables. Their
first leaves encode 84, 96 and six rows respectively. Equal roots at
depth 19 would force a collision along the leftmost paths. The proof
charges all three trees to one log of at most 2²² oracle queries.

**Blind rotation openings.** `WhirHonestNativeGroupAddress.positions`
recovers the three group sizes and the offsets of every slot.
`WhirHonestNativeGroupSlice.bytes` proves that the verifier concatenates
the tables into the exact column bytes at every block, even for
arbitrary row tails. The current registry commits to zero row tails.
`WhirHonestNativeGroupBinding.commitments` proves descriptor equality
for that choice. The mask and its own tail remain arbitrary.

`WhirHonestNativeGroupPacket.checked` verifies the compact payload
with the initialized mask reader. It uses the selected packet's
assignment, registry validity, a positive fuel bound of at most 64,
successful scalar sampling and successful nonce search. The prover
shares authentication paths between slots of the same tree.

**Adaptive opening cost.** `WhirHonestNativeGroupSchedule.equal`
shows that mining depends only on the stored polynomial symbols for
a fixed packet. This allows the mining program to use a fixed layout
while the final verifier reads the real commitments. A selector with
at most 2⁴⁶ queries followed by at most 2²⁹ mining queries fits in a
single 2⁴⁷-query log. This is an honest-prover bound. The adversary
budget remains 2⁴².

`WhirHonestNativeMineBound.bound` bounds the joint event that the
selector stays within budget, returns an assigned BR packet and the
compact check fails by 2⁻¹²⁹. The estimate includes registry failure,
scalar retries, forbidden evaluation points and the uniform nonce
search bound at difficulty 17 or 18. Failure to produce an assigned
packet is outside this event.

**Concrete selection.** `WhirHonestNativeMineSelect.pick` runs the
header selector, observes the actual prelude replay and reconstructs
the left packet from its selected job and recorded oracle answers.
`WhirHonestNativeMineCapture.both` recovers the two assignments on
that tape. For a stage whose left source equals the native 186 rows
and whose left row tails are zero, `WhirHonestNativeMinePrelude.bound`
bounds failure of either prelude sampling or the grouped BR opening
by 2⁻¹²⁸ + 2⁻¹²⁹. This uses the same profile, grinding difficulty,
first reader and left context.

**Concrete comparison stages.** `WhirHonestNativeStagePair` registers
the 186 physical blind-rotation rows and the 25 padded key-switch
rows with their lookup membership proofs. The key-switch rows agree
pointwise with the first 13 coefficient rows and all 12 borrow rows.
The native depth-11 commitments and the depth-19 lifted opening
commitments have different encodings. The lifted verifier checks
25 singleton tables from those same rows.

**Joint online bound.** `WhirHonestNativeSwitchSelect.paired` shows
that both selected packets come from one prelude job and observation
tape. `WhirHonestNativePairedRun.bound` charges the shared nonce event
once, along with two adaptive mining histories, the prelude and the
blind-rotation table check. The total failure bound is 2⁻¹²⁸.

`WhirHonestNativePairedWire` installs the two mask readers in a
registration built from the selected package. It preserves the
registered arithmetic and both stage replays.
`WhirHonestNativePairedJob.checked` runs both compact payloads
through `WhirWireAudit.checks` for that registration and every
parent. The combined check uses at most 150,780 observations.

`WhirHonestNativePairedSetup.setup` bounds setup failure by 2⁻⁴⁶⁰.
For each successful setup, the online bound covers the two compact
opening checks and decoder recovery. The fixed decoder also has the
2⁻⁸⁰ checked forgery bound for at most 2⁴² adversary queries. Setup
and online runs use separately quantified oracle worlds.

**Populating the checked request.** `WhirHonestNativeMaskStage.put`
sets the mask reader before header attachment. The update commutes
with the encoded bank, challenge sampling and query retargeting.
`WhirHonestNativeMaskInputs.request` places the readers and both
payloads in the request for any final header and proof body.
`WhirHonestNativeMaskInputs.deliver` checks admission, static limits,
the public claim and the profile. The combined check reads the sides
from this request and uses the initialized registration derived from
the original selected job.

`WhirHonestNativeMaskProducer.roots` proves that installing the
readers and payloads preserves the four initial commitments.
`WhirHonestNativeMaskProducer.submitted` proves that the checked
branch producer is unchanged for every final header, proof body
and oracle world.

`WhirHonestNativeMaskReady.built` preserves stage readiness for every
branch output, including fallback selection. Given the original
successful sample, `WhirHonestNativeMaskReuse.submitted` proves that
the populated request samples successfully and satisfies the arithmetic
conditions for nonce search. `WhirHonestNativeMaskInputs.Prepared`
includes both properties in the online guarantee for every header
and body. This step adds no failure event.

`WhirHonestNativeMaskTape.same` gives equality of the full observation
lists and identifies both messages after the mask reader update.
`WhirHonestNativeMaskView.replay` connects the messages to the recorded
oracle tape. `WhirHonestNativeMaskCheck.actual` factors the wire check
through these two reader specifications and messages.

**Running the populated collector.** `WhirHonestNativeMaskCase.collected`
identifies the compiled registry's messages at the honest parent.
`WhirHonestNativeMaskCompare.rerun` and
`WhirHonestNativeMaskMatch.registered` relate both messages and their
reader specifications to the original sample after installing the
mask inputs and filling the header and body. The equality concerns the
parts of the registry read by the wire audit at the selected root.
Other roots can still use the original template.

`WhirHonestNativeMaskWire.Collected` requires the actual collector to
return the chosen assignment within its price bound and the compiled
case to pass both opening checks at the honest parent within 150,780
observations. `WhirHonestNativeMaskDelivery.sent` includes this result
for the generated sides in the same online event.

`WhirHonestNativeMaskWritten.registered` proves equality of the full
package after replacing both mask inputs in a successful stage recipe.
`compiled` preserves the resulting stage after PBS placement.
`response` transfers the public response rule when the decoder and
verifier stages at the parent are those two compiled stages.

**Running the checked prelude.** `WhirHonestNativeMaskStart.run`
proves that `initial` returns the honest parent and the submitted
wire with its multiplicity claims set from the compiled registry.
The cost of this run plus the full response budget fits within
the verifier cap. `WhirHonestNativeMaskComplete.certify` also proves
that the parent's prior transcript matches the supplied header.
The delivery theorem gives these results for every header and body
on the same successful online event. The response still has to be
generated and checked for the chosen header and body.

**Matching the public decoder.** `WhirHonestNativeMaskArithmetic.atRoot`
computes the PBS stage at the selected root.
`WhirHonestNativeMaskReplay.same` preserves this stage through the
recorded reader update, and `WhirHonestNativeMaskStages.rerun` covers
both the sampled chains and fallback selection.
`WhirHonestNativeMaskAligned.aligned` proves that the original
assignment and the populated verifier have equal arithmetic stages at
the honest parent. The two registries may differ elsewhere.

`WhirHonestNativeMaskBound.Linked` groups the nonce search readiness,
the checked prelude and a successful read from the fixed decoder.
The decoded entry has the submitted claim and its response rule agrees
with the populated stage at that parent. For every recorded header,
cursor and body, `WhirHonestNativeMaskOnline.linked` obtains this result
on the same online event in `WhirHonestNativePairedSetup.fixed`.
The decoder is the one used in the 80-bit fixed-budget forgery bound.

**Generating and submitting the response.**
`WhirHonestNativeMaskMint.proof` runs the auxiliary nonce search and
proof generator on the selected assignment. Its `mult` theorem shows
that the generated wire already contains the registered multiplicities.
`WhirHonestNativeMaskIssue.issued` transports the bounded response to
the job with that body installed. `WhirHonestNativeMaskSubmit.submit`
then proves checked acceptance for every wire the generator returns.
The arithmetic readiness premise follows from the same online event
by `WhirHonestNativeMaskAvailable.prepared`.

`WhirHonestNativeMaskProtocol.send` returns an optional request for
the fixed verifier. For each registered setup, `fixed` bounds the
probability of returning a request that this verifier rejects by
2⁻¹²⁸, even when the root bindings, cursor and mask are chosen after
the online observations. This is a joint probability of returning
and being rejected. The same theorem gives the 2⁻⁸⁰ fixed-budget
forgery bound for this profile and decoder.

**Bounding the last generation step.** For fixed root bindings, cursor and
mask, the bound on failure to obtain an accepted request is 2⁻¹²⁸
plus the probability of `unfinished`. This event means that the online
checks succeeded and the sender returned no request.

`WhirHonestNativeMaskMined.returns` proves that sufficient scalar
draws and coverage of the nonce search make the generator return a
wire. `WhirHonestNativeMaskTrace` identifies the two oracle programs
for these histories and bounds each cost by 2²⁹ observations.
`WhirHonestNativeMaskBudget.bound` allows 2⁴⁸ observations for each
history including selection. It charges the shared nonce failure once.

`WhirHonestNativeMaskSelector.selects` discharges the `Selects`
condition of `WhirHonestNativeMaskSelection.completeness`. The
selector takes at most 455,786 observations to choose the heads,
then at most 2⁴⁵ each to replay the original job, read the header
record and replay the job with the mask readers installed. The total
is below 2⁴⁷. The recorded tape reconstructs the exact pair of
programs for every valid slot proof. Replacing the main openings
with the original sides leaves both programs unchanged, including
on the fallback branch.

**End-to-end v13 theorem.** `WhirHonestNativeMaskTheorem.fixed` gives
both bounds at one registered setup, decoder, profile and fuel 9.
For each fixed choice of root bindings, cursor and mask, the probability
that the sender fails to return an accepted request is at most 2⁻¹²⁸.
This includes returning no request. For every oracle program and
request construction, the probability that the program uses at most
2⁴² observations and the verifier accepts an incorrect table claim
is at most 2⁻⁸⁰. The selector budget belongs to the completeness
proof and does not increase the adversary budget.

`WhirHonestNativeMaskTheorem.setup` bounds the probability of failing
to obtain a registered setup with both guarantees by 2⁻⁴⁶⁰.
Setup and online probabilities use separately quantified oracle worlds.

This suffix is a Lean protocol extension. The public decoder uses a
fixed initial recipe including memory inputs. No privacy guarantee or
Rust wire compatibility has been established.
`WhirHonestNativeSide.generated` supplies compact main openings given
the row and pad equations and log coverage. The Rust implementation,
concrete hash, extraction and RNG guarantees remain outside these bounds.

#### How far does the v13 proof establish 128-bit work security?

For one submission in the shared random-oracle model,
`WhirHonestWorkNative.fixed` gives two work bounds for the registered
v13 decoder. Both concern acceptance of an incorrect PBS result.

* **Oracle commands alone.** For every Q ≥ 1 the probability of a
  forgery within Q adversary commands is at most **Q / 2¹²⁸**.
  At the original Q = 2⁴² the proof gives **2⁻⁸⁸**, which meets the
  work target of 2⁻⁸⁶. No verifier or transmission cost enters this
  bound. For a submission with zero adversary commands,
  `WhirHonestWorkOutput.commands` gives an upper bound of 2⁻¹²⁸
  by inclusion in the one-command event.
* **Explicit proof transmission.** For every W ≥ 0 the probability
  of a forgery within W work units is at most **W / 2¹²⁸** when each
  oracle command costs one unit and the sender also pays one unit
  per 64-bit word of the final auxiliary polynomial. Its 64 quartic
  coefficients contain 256 such words. No other communication, local
  arithmetic or verifier work is charged. This model presumes the
  sender transmits the explicit polynomial. It does not establish
  that a program supplying a succinct recipe incurs this cost.
  `WhirHonestWorkOutput.same` proves exact equality of the events
  at W = Q + 256, including submissions with zero oracle commands.

The proof uses the direct OOD binding argument once and bounds the
chance of a first seed failure on histories that survived earlier
queries. `WhirHonestWorkLimit.limited` proves that each auxiliary
round sees at most **71 distinct matching verifier keys**. The two
main checks contribute at most 20 each and the response contributes
at most 31. Preparation, lookup layers, stage receipts and opening
authentication are excluded by the input framing proofs.

For 1 ≤ Q ≤ 71, `WhirHonestWorkEarly.counted` proves that every
accepted run has a successful proof-of-work block among its first
Q + 5 matching keys. Each of the next 66 trial positions can matter
only if its preceding history already contains such a block. Even
counting a partial read as exposure of the entire block, the chance
of that event is at most 142 / 2¹⁷ per position. The proof conditions
on the observed history before bounding the fresh trial. The total
charge is at most (Q + 5) · 81 / 80 times the single-trial bound.
`WhirHonestWorkLow.tiny` applies this estimate to the forgery event.

For 72 ≤ Q ≤ 2⁴⁵, `WhirHonestWorkLow.bound` uses Q + 71 trial keys.
`WhirHonestWorkRange.work` covers larger Q. Other terms still use
q = Q + 110,580,000,000,000 total commands. The mixed polynomial
section argument in `WhirHonestWorkEta` bounds the exceptional eta
challenges by 2⁷¹. This lets `WhirHonestWorkPrice.residual` bound
the remaining costs outside the seed and trial terms by 3q / 2¹⁸⁰
throughout the nontrivial range Q ≤ 2¹²⁸.

The same registered decoder retains the 2⁻¹²⁸ honest failure bound.
`WhirHonestWorkNative.setup` keeps the separate 2⁻⁴⁶⁰ setup bound.
These statements do not certify the Rust implementation or a concrete
hash, prove privacy, or bound arbitrary repeated submissions.

#### Adaptive submissions under reusable public parameters

`WhirMultiSecurity.sender` proves the following lifetime guarantee for
the domain-separated Lean v13 game. For each positive budget W, the
probability of **setup failure or an accepted incorrect claim** within
the two limits below is at most **W / 2¹²⁸**. Setup failure is included
even when the adversary makes no submissions.

* The adversary uses q oracle commands and makes n submissions through
  the first accepted incorrect claim, with q + 256n ≤ W.
* At most 2³⁸ submissions contribute to that prefix of the interaction.

The verifier's own commands are free in this result. The fee of 256
per submission is an explicit work convention, including for rejected
and malformed requests. It is motivated by the 256 words of the final
polynomial in the single-proof transmission model. The Lean game does
not prove a minimum communication cost for every malformed request.
At W = 2⁴² this accounting already forces n ≤ 2³⁴.
`WhirMultiSecurity.original` gives **2⁻⁸⁶** for that entire interaction
without a separate limit on n.

Two further theorems distinguish larger workloads.

| Theorem | Lifetime work limit | Additional condition |
| --- | --- | --- |
| `WhirMultiSecurity.volume` | q + 256n ≤ W | v + C ≤ V for an envelope V satisfying `WhirMultiPrice.Room W V` |
| `WhirMultiSecurity.total` | q + v + 256n ≤ W | No separate limit on the number of submissions |

Here v counts the actual commands needed to return public verification
decisions, including the winning call. C = 110,580,000,000,000 is the
verifier timeout and allows one replay in the reduction. The volume
theorem requires V ≤ 2⁴⁰ W, V ≤ 2¹¹⁴ and V² ≤ 2¹²⁵ W. These are sufficient
bounds from the analysis. They do not estimate an attack cost. The
proof does not establish a bound of q / 2¹²⁸ with unlimited free
submissions and verification.

**Game and setup.** One raw random oracle supplies both domains.
`WhirMultiDomains.key` prefixes every registration input with byte 0
and every online input with byte 1. Hash and stream reads within a
domain retain the shared SHAKE semantics. `WhirMultiDomains.shared`
proves the joint distribution of the two views. The tags are a protocol
choice for this extension. The theorem does not cover input collisions
between untagged setup and online queries.

The trusted key template, initial recipe inputs x and y, context,
memories and masks are fixed. Registration derives the public key
digests and source commitments once. The strategy sees all four arrays.
The same registered profile and decoder serve every submission. Each
submission chooses the entire request, including the claimed ciphertexts.
The decoder still checks its public frame and registration constraints.
This is a soundness guarantee for adversarial requests. It does not
establish that the honest generator supports every new ciphertext pair
under a fixed initial recipe.

`WhirMultiInteraction.Strategy` permits queries to either domain between
submissions. Each continuation sees the actual Boolean verdict, including
rejection on timeout, and can retain the complete previous history.
`WhirMultiGame.replay` stops at the first accepted incorrect claim and
recovers it from the path through the strategy. This avoids a multiplicative
loss from guessing the winning index. The proof separately counts
matching WHIR inputs, at most 71 per verifier call, and the full command
history. `WhirMultiCompose.joint` integrates over setup and includes its
2⁻⁴⁶⁰ failure probability within the work bound.

This result concerns classical adaptive soundness in the random-oracle
model. It does not certify the concrete hash, Rust implementation,
or privacy. The joint completeness result is given below.

#### Stronger lifetime work bounds

`WhirMultiLifetime` strengthens the bounds above for the same registered
decoder. The event includes registration failure or an accepted incorrect
claim. All four rows bound its probability by **W / 2¹²⁸**. As above,
q counts adversary commands to either domain, v counts public verification
commands, and n counts submissions through the first forgery.

| Theorem | Work limit | Submission limit | Minimum W |
| --- | --- | ---: | ---: |
| `discount` | q + 13n ≤ W | 2³⁴ | 1 |
| `capacity` | q + 256n ≤ W | 2⁴¹ | 1 |
| `service` | q + v + n ≤ W | none | 1 |
| `commands` | q + v ≤ W | none | 2 |

Each row is a separate probability bound. Choose the work model before
the experiment. The 13-unit fee is an accounting convention for every
submission, including rejections. It makes no claim about a minimum
serialized length. At 256 units the submission allowance increases
eightfold. With both parties' commands charged, the last row eliminates
the fee entirely.

The reduction replays the winning verification. `WhirMultiReplay.suffix`
proves that this exact log already ends the interaction, and
`WhirMultiReplay.keys` proves that repeating it adds no distinct trial
keys. This removes the extra 71 keys from the trial estimate. The full
history allowance still includes room for the replay.

#### Adaptive honest completeness

Fix one trusted key template and context, and register N jobs on the
same setup tape. A job specifies a ciphertext pair, initial memories
and masking parameters. `WhirMultiComplete.sameKey` proves that the
installed public key and key digests are identical for every job.
Source commitments and the matching decoder can vary by job. The
soundness bounds above concern one registered decoder at a time.

For R rounds, `WhirMultiSchedule.adaptive` bounds the probability of
any registration failure, missing honest request, or rejection of an
honest request by

**N / 2⁴⁶⁰ + RN / 2¹²⁸**.

The scheduler can choose among the registered ciphertext pairs after
observing prior outcomes. The estimate holds simultaneously for every
schedule, even one selected using the entire realized oracle. For each
round and job, the honest selection program can use the full public
registry and up to 2⁴⁶ online commands to choose roots, cursor and mask.
The bound applies to each program's execution including any history it
replays. The proof composes this cost with the prover's internal
selector and draw costs. It does not assume independent rounds.
`WhirMultiSchedule.lifetime` gives an upper bound of 2⁻⁸⁷ for up to
2¹⁶ registered jobs and 2²⁴ rounds.

With R fixed choices per job determined from the registry,
`WhirMultiReuse.unlimited` gives the same probability bound for
arbitrarily many adaptive selections and repetitions of those choices.
Here R counts distinct catalog positions independently of the number of calls. Neither theorem
covers an unbounded stream of newly registered ciphertext pairs or
unrestricted fresh prover choices at each step.

#### Dynamic registration, decoder switching and shared work

`WhirDynamicLifetime.security` proves a joint guarantee for a **salted
registration extension** of the Lean v13 protocol. Fix one trusted public
key, one context, a finite number of initially empty slots and a work
limit Lᵢ for each slot. Let **W ≥ ∑ᵢ (Lᵢ + 3)**. For every adaptive
strategy the probability of either failure below during the paid prefix
is at most **W / 2¹²⁸**.

* A registered verifier accepts a request whose claim violates the
  selected key and input pair, the PBS result equation or canonicality.
* For a newly registered job, the native honest sender fails to produce
  a matching request accepted by that decoder on its persistent tape.
  The honest selector must use at most 2⁴⁶ online commands. This includes
  any history the selector itself replays.

For example, a total reservation of 2⁴⁸ gives a lifetime error bound of
2⁻⁸⁰. The 128 bits describe the work-normalized bound. A fixed lifetime
error of 2⁻¹²⁸ at this workload would be a stronger guarantee.

**Protocol and history.** A registration chooses the ciphertext pair,
memories, masking parameters and honest selection policy from the history
so far. The server reveals a uniform 256-bit salt and the public source
commitments, including the 23 main commitments. A policy can use
these values and run an adaptive online
program to choose the roots, cursor and mask. The key and its two arrays
of key roots stay fixed (`WhirDynamicLocal.reuse`). Slots are write-once.
The strategy can revisit any occupied slot, submit a new request and
branch on the actual Boolean answer. Duplicate registrations and
submissions to empty slots return an invalid response. An explicit
key-and-pair check rejects mismatched claims before verification.
`WhirDynamicBinding.honest` proves that the native sender satisfies it.

The same registered honest choice can be reused after any number of
switches because its sender and verifier read the same tape each time.
A fresh honest policy can be selected by registering another slot, even
for the same pair. This guarantee does not quantify over arbitrary new
honest policies chosen after seeing that slot's online history. Honest
delivery is a property checked at registration. The game returns the
public registration and verification answers to the strategy and does
not give it a free honest-proof oracle.

**Domain separation.** Each public oracle input starts with a fixed-width
slot encoding, 32 salt bytes and the setup or online byte. The encodings
are injective. `WhirDynamicSecurity.shared` proves the product law of the
views of one ideal byte oracle. Strategies can query any slot and salt,
including before registration. For a fixed slot, the proof holds the
other histories fixed and simulates all switches. Before activation the
strategy can test at most Lᵢ candidate salts on its paid prefix. The
chance of touching the selected salt early is at most Lᵢ / 2²⁵⁶.
Otherwise, varying its tape cannot change the prior choice of job.
The proof integrates over that tape and counts early hits as failures
in the upper bound. It never assumes that returning to a decoder resets
the oracle or erases previous verification outcomes.

**Accounting.** Every action costs one unit plus the oracle commands of
the query program or public verifier. Each slot keeps its spent work
across switches. Setup preprocessing and honest generation are outside
this adversarial ledger. The three extra units per slot cover the
single-decoder setup allowance, honest delivery and premature salt
queries. The guarantee stops before the first command exceeding its
slot's remaining limit. `WhirDynamicTrace.total` proves that adding a
charge increases the sum by exactly the cost of the command.
`WhirDynamicSecurity.pooled` separately permits an arbitrary distribution
of W units across n slots and gives **n(W + 3) / 2¹²⁸**. The tighter
reservation bound requires the limits to be fixed before the game.

These results require independent server salt coins and the ideal
random oracle. The proof is conditional on the trusted key and context.
The registered Rust kernel implements salted framing, registry
transitions and pair checks. See the implementation scope below. The claims concern PBS verification soundness
and honest delivery, without a claim about FHE confidentiality.

#### Concrete Protocol 13 and a freely pooled work budget

`WhirConcreteV13Pooled.full` covers one reusable generated key, up to
2⁶⁴ slots and any adaptive client that sees the public key. For **W ≤ 2¹²⁸**,
the probability of any paid failure is at most **W / 2¹²⁸**. This is
strictly below one for W < 2¹²⁸. The corollary `WhirConcreteV13Pooled.work`
also handles larger budgets using the trivial probability bound.
Through W = 2⁴⁸, `WhirConcreteV13Pooled.sharp` gives the tighter
**3W / (4 · 2¹²⁸)**.

| Pooled work W | Combined failure probability, at most |
| --- | --- |
| 2⁴⁸ | (3/4) · 2⁻⁸⁰ |
| 2⁶⁴ | 2⁻⁶⁴ |
| 2⁸⁰ | 2⁻⁴⁸ |
| 2⁹⁶ | 2⁻³² |

A failure means that a newly registered pair lacks an honest proof
accepted on its tape, or that a paid submission is accepted with a claim
different from the registered statement and its canonical PBS output.
The bound covers both events together. A fixed failure probability of
2⁻¹²⁸ for a whole 2⁴⁸-unit interaction would be a stronger guarantee.

**Construction.** `WhirConcreteV13Key.generate` takes the realized binary
LWE and ternary ring secrets, nonces and noise polynomials. It builds the
blind-rotation and key-switch rows. `WhirConcreteV13Rows` proves their
equations. Setup computes the 16 and 13 reusable roots on the key domain
of the same ideal oracle. The other domain contains all sessions, each
framed by an eight-byte little-endian slot, a 32-byte little-endian salt
and the setup or online tag. `WhirConcreteV13Setup.integrate` allows the
strategy to depend on the resulting public key.

`WhirConcreteV13Protocol` takes nine realized masking streams per slot.
The client chooses pairs and requests and may query before registration.
The sender uses the 23 commitments returned at registration, starts at
cursor zero and makes no oracle calls to select this plan.
`WhirDynamicLocal.origin` identifies those roots with the native registry
binding. The registered sender and verifier use the same online tape.
`WhirConcreteV13Security.security` also retains the reserved-limit result.

The profile uses Goldilocks with degree-four extension, SHAKE256,
width four, blowup four, 106 queries and 18 proof-of-work bits.
From FormalProof4FHE, run `scripts/check-whir-concrete-v13` to compare
the descriptor and eight digests with the Rust constructor in
`vfhe/examples/export_whir_profile.rs`.

**Accounting.** Each first registration costs two units. All other
actions cost one plus the executed oracle commands of the query program
or verifier, as above. There are no per-slot reservations. The client
can spend the balance wherever it chooses after each answer.
`WhirPooledLedger.conserved` charges at most the remaining balance even
for the last unfinished action. The guarantee covers fully paid actions.
Key preprocessing and honest proof generation remain outside this
adversarial work measure.

**Full-range proof.** `WhirPooledVolume` sums the probabilities of
reaching each command. This lets the scalar, fold and gate checks use
the expected work of the selected decoder. For seed predictions and
collisions, `WhirPooledSeed.paid` keeps track of histories that are still
running and have survived every prior check. The polynomial inequalities
in `WhirPooledPotential` bound the cumulative first-failure probability
by 0.847 · 2⁻¹²⁸ times the expected number of commands.

The reduction replays a verifier only when it has selected a forgery.
`WhirPooledReplay.bounded` therefore charges the replay cap times the
probability of that event. `WhirPooledRange.absorb` moves this term to
the left of the inequality. After paying for registration, summing over
n slots and including premature salt guesses, `WhirPooledFull.fits` checks

    n · (W / 2²⁰¹ + W / 2²⁵⁶) + 0.9975 · W / 2¹²⁸ ≤ W / 2¹²⁸.

The eight-byte slot encoding gives n ≤ 2⁶⁴. Only the two small residual
terms use that limit. The client may spend all W units on any slot or
switch adaptively. The regression tests in `HasteBootsConcreteV13.lean`
include W = 2⁹⁶ and the last nontrivial budget W = 2¹²⁸ − 1 at n = 2⁶⁴.

**Sharper estimate through 2⁴⁸.** The earlier proof also integrates
the number of oracle commands actually reached.
`WhirPooledAverage.online` uses a replay allowance of twice the charged
work. In units of 2⁻¹³³ the online bound costs 23 per unit of work plus
13 per activation. Honest delivery costs at most 32 and setup less
than one, so two registration units cover these fixed costs.
`WhirPooledSlot.touched` charges premature salt guesses only for a slot
that the interaction reaches. This adds at most one per unit of work.
Summing the expected bills gives 24W · 2⁻¹³³ without multiplying W by
the number of slots.

For the **original one-unit registration** rule, let B = W + min(n,W).
`WhirPooledLegacy.bounded` gives 3B / (4 · 2¹²⁸) for the dynamic failure
trace when B ≤ 2⁴⁸. In particular `WhirPooledJoint.original` gives
W / 2¹²⁸ if 3n ≤ W and W + n ≤ 2⁴⁸. The previous general pooled bound
remains available outside this range.

**Scope.** The probability is over independent uniform server salts and
the ideal oracle, uniformly for fixed key and mask coins. The Lean model
does not establish concrete RNG or hash security, Rust correspondence,
FHE privacy, decryption accuracy, or zero knowledge. The work unit is a
protocol charge, with no translation to CPU time.

#### Classical adversaries and the concrete game

`WhirConcreteV13ClassicalRandom.security` bounds the probability of a
failure on **any** prefix with paid work at most W by W / 2¹²⁸.
`lifetime` gives at most 2⁻⁸⁰ for W = 2⁴⁸. This covers one shared
random oracle, independent uniform server salts and up to 2⁶⁴ slots.
An adversary can choose when to stop, switch slots and use past replies.
Failure means either that a fresh registration lacks an honest proof
accepted on the same tapes, or that a registered submission is accepted
with a claim different from the canonical PBS statement for that pair.

**Simulation.** `WhirConcreteV13ClassicalMachine.run` executes any
classical state transition function. It can take private steps, request
the reusable key, read arbitrary byte ranges of any oracle input, register
ciphertext pairs and submit typed requests. It sees the public replies.
The analysis records verifier effort privately. The interface excludes
timing leakage and an oracle returning honest proofs.

`WhirConcreteV13ClassicalDomain.route` recognizes inputs of the form

    1 || slot_LE8 || salt_LE32 || setup_or_online_tag || message

`WhirConcreteV13ClassicalPartition.split` proves that the exterior and
session tapes have the required independent ideal laws. Repeated and
overlapping reads share the same bytes. All other inputs, including
malformed frames and the key domain, stay on the exterior tape.
`WhirConcreteV13ClassicalCompiler.exactTrace` proves equality of the
projected command and reply transcript. The simulator handles local
steps, exterior reads and key requests itself.
`WhirConcreteV13ClassicalIdeal.reduction` transfers a failure at any
paid prefix to the pooled proof's exceptional event.

**Preprocessing and advice.** A countably supported draw may select
code, private coins, initial state, key coins and masks jointly. This
includes arbitrary finite random tapes and nonuniform advice independent
of the ideal oracle and salts. `WhirConcreteV13ClassicalAdvice.phases`
proves that splitting execution preserves memory, registry, tapes,
failures and the sum of both phases' costs. The adversary can query the
oracle before requesting the key. `preprocessing` gives (P + Q) / 2¹²⁸
for work budgets P and Q, even with a data-dependent split.
For additional uncharged advice correlated with the oracle or salts,
`leakage` gives K · W / 2¹²⁸ when that advice selects among K strategies.
For b bits of such advice take K = 2ᵇ.

**Accounting.** `WhirConcreteV13ClassicalResources.decomposition` gives

    W = 2 · raw reads + 2 · registration attempts
        + submissions + verifier commands actually reached.

This includes unsuccessful attempts. The alternative `time` bound counts
one per executed non-halt instruction, one extra per read or registration,
the input and output bytes of raw reads and the verifier commands. The
general proof permits unrestricted private computation per transition.
Honest setup and proof generation are outside the adversarial budget.

`WhirConcreteV13ClassicalProgram.metered` specializes this result to
every finite program in a bit machine with NAND, branches, two bit
banks, advice and random tapes, and fixed typed I/O ports. Each local
instruction or port call uses one tick. The program has k instructions,
two b-bit banks, `a` advice bits and `r` random bits. A separate submission
counter stops further submissions once exhausted. `quota` proves the
limit for arbitrary branches and replies. For P preprocessing ticks,
Q subsequent ticks and A allowed submissions a sufficient work budget is

    W = 2 · (P + Q) + 110580000000000 · A.

This is a worst-case allowance. Use the actual command count for a tighter
bound. Typed codecs and service calls are abstract operations. The model
does not price the implementation of a codec or convert ticks to CPU cycles.

**Concrete instantiation.** `WhirConcreteV13ClassicalHybrid.endToEnd`
gives the following bound for a fixed hash byte function H, a sampler law
ν and a clocked machine whose work is bounded by W on every seed.
`WhirConcreteV13ClassicalProgram.concrete` supplies the work proof for
the bit machine automatically.

    Prν[violation with H] ≤ W / 2¹²⁸ + δH + δR.

* `HashBound` bounds the increase in the pooled transcript alarm
  probability when H replaces the ideal oracle with ideal sampling.
  The alarm examines the exceptional set under every completion of unused
  exterior coordinates. This is a protocol-specific assumption on a
  semantic event that may be expensive to decide. A public deterministic
  hash can also be computed locally. No generic hash indistinguishability
  or numerical bound for SHAKE follows from the theorem.
* `SamplerBound` bounds the increase for the fixed-H execution test when
  ν replaces the ideal seed distribution. `coupling` proves a sufficient
  condition using any joint sampling with mismatch probability at most δR.

Both losses must be justified for the intended adversary class, including
its preprocessing and advice. The ideal result uses neither assumption.
The formal game covers soundness and honest delivery. Rust correspondence,
side channels, FHE privacy, decryption accuracy and zero knowledge remain
outside this claim.

#### Rust implementation of the registered Lean format

The experimental `pcs::v13` service uses the registered protocol. The
single-shot prover and verifier remain separate and use a different
transcript. Their proofs cannot be submitted to this service.

* `Service` owns the prepaid balance and a fixed number of slots. A
  successful first registration samples a fresh, private 32-byte salt
  and publishes it with the packet. Setup and online messages share
  the slot and salt and have distinct tags. Key commitments use their
  own domain. A raw read can request any prefix of the shared oracle.
* `rows::PublicKey` takes coefficient-domain keys, checks dimensions
  and the 1024-point transform order, and caches the transformed key.
  `register` constructs two reusable trees. Each installation constructs
  four more trees. Sixteen rotation entries reuse plan commitments.
  The native key path pins the two inner profile digests. Only the
  service operator may choose the verifier and key.
* `native::Registered` runs a command machine with an online SHAKE256
  reader. The reader can continue forward on the same input. It restarts
  for backward seeks or a different input. No reader crosses sessions.

Run `scripts/check-whir-v13-service` in FormalProof4FHE with both
repositories side by side and the Aeneas tools installed. It runs the
Rust tests, translates the current `pcs/src/v13/kernel.rs` and checks
the Lean proofs and their axiom dependencies. On shared build volumes
choose a common CPU target in `RUSTFLAGS` or a host-specific Cargo target
directory. Run the full-size test separately from HasteBoots with
`cargo test --release --locked --offline -p pcs --lib v13::rows::tests::full_registration -- --ignored`.
The test hashes all 95 published entries in packet order. Regenerate the
expected digest with `python3 scripts/v13-registration-vector.py` in
FormalProof4FHE. It uses closed-form polynomial evaluations for a zero
key and one nonzero mask rotation.

The extraction covers dispatch, payment, pair handling, domain and group
framing, arithmetic helpers, the 728-control loop and the bounded verifier
command loop. Lean models the tree reduction using extracted headers and
ideal digests.

`nativePBSExact` connects the extracted rotation and digit functions,
native NTT models, pointwise products and output extraction to
`CanonicalPBS.evaluate`. The proof constructs the 1024-point table.
`planForwardExact` and `planInverseExact` justify independent choices
of scalar, AVX2 or AVX-512 models for key transforms, digit transforms
and inverse transforms. `scalarPBSExact` specializes all three to scalar.
`nativeSound` identifies the claim of an accepted valid submission with
that evaluator. `runPBSExact` proves the extracted control loop returns
the canonical result after 728 calls under the modeled callbacks.
Direct Rust evaluation updates one accumulator
in place. Only registration keeps the 728 witness records.
For the modeled registration callback, `capturedExact` proves that the
extracted loop ends with the same accumulator as the Lean protocol and
retains exactly 728 records. At each index the saved input accumulator,
rotation difference and external product agree with the corresponding
Lean witness values. The proof models the Rust vector as a list.

`rotationTreesExact` connects that same buffer to the 84 witness rows and
six flag rows before WHIR encoding. It covers every column below 262,144,
including the zero padding after the last rotation. The proof uses the
extracted `row_position`, `row_source`, `gadget_digit` and `top_flag` functions.
Lean interprets the vector reads and field operations in `Trace::witness`.

`blindKeyExact` and `switchKeyExact` check indexing and padding for the
96 blind key rows and 13 switching key rows with the selected key transform.
`coefficientExact` and `borrowCellExact` connect the extracted computations
for all 15 coefficient and 12 borrow rows to the final accumulator.
The buffer accessors return canonical words in the model.

`allTreesExact` proves equality of all six roots for every oracle world.
`bufferedPacketExact` uses a separate world for setup and registration and
proves the assembled packet agrees with Lean, including reuse of the first
16 plan digests. It assumes the trusted key comes from the Lean setup.

The row encoders use the Möbius stages and radix-2 decimation-in-frequency
FFT model shared with `check-hasteboots-lift-budget`. `mobiusBlock` proves
that each aligned block contains its monomial coefficients after the
corresponding strides. `fftCellExact` connects zero extension, repeated
squaring of the domain root and bit-reversed FFT output to the WHIR
evaluation. The proof covers both layouts, with two words per row per
lifted leaf and four per plain leaf. `runRowExact` connects this specification
to the extracted Möbius stage loop, root squaring, slice copy, sparse
split and plan selection. Each row may start with any valid cache.
The model permits cache refreshes from reachable states at each level
and independent scalar or SIMD choices for each odd transform.
Source checks pin the outer driver and cache dispatch. Lean models
their control flow and the dense fallback.

The cached-key model in `transformBudget` counts 23,322 forward transforms
for the reusable key. Each PBS uses 11,661 digit transforms, 1,458 inverse
transforms and 23,881,728 pointwise multiply-adds. These counts refer to
the 1024-point products and exclude the separate WHIR encodings.

`rowVolume` models the raw field elements read by the six commitment
trees using the extracted tree dimensions. The two key trees read
25,192,448 elements once. Each successful installation adds 23,648,256
elements across four trees. Encoding supplies four leaf words per raw
element, including padding. For prepaid work `W`, `rowBudget` bounds the
number of installations by the smaller of the initial vacancy count and
`floor(W / 2)`. These are counts for the modeled traversal. Measuring
processor cycles or peak memory requires separate benchmarks.

`differenceBudget` applies the same installation bound to the Möbius
subtractions. The serial stage model counts 226,638,848 field subtractions
for the key trees and 212,640,768 for each installation. This excludes
the FFT butterflies and the PBS computations.

`countedFFTExact` proves the row transform and bounds its butterfly
count together. A sparse split charges one butterfly per overlapping
pair. The odd transform and dense fallback reserve full radix-2
schedules. `butterflyBudget` sums these charges for arbitrary row
inputs and cache choices across the six trees. It allows up to
1,007,325,184 butterflies for setup and 945,156,096 per installation,
with the same vacancy and prepaid work limit as `rowBudget`.
Copies, fills, twiddle generation and PBS products are separate.

The Rust callback implementations, physical buffer access, optimized
transform backend, SHAKE, salt sampling and I/O remain outside extraction.
The transform proofs cover mathematical models of the SIMD kernels.
They do not certify compiled instructions or runtime feature detection.

The service proof interprets trusted callbacks on typed Lean values.
For other state representations, `machineChecked` transfers the decision
and exact command count given a relation between initial states and a
proof that each command and reply preserves that relation.

For the honest sender, `StaticRequest` retains the case, claim, auxiliary
memory, two encoded banks, one seed and one field payload. The verifier
reconstructs the public wiring, checks capacity itself, and derives
the standalone layout and advice. It uses the same fields for every
four-root input and sets the installation flag to false.
`honestRoundtrip` proves this recovers every successful honest output.
`staticChecked` proves that under the registration validity hypothesis
the honest output passes the pair check and the interpreted Rust loop,
with the exact remaining command budget. The adaptive soundness proof
continues to quantify over the larger request type.

`RegisteredRequest` replaces the full PBS claim with the 728 mask words
and one body word of the output. Lean reconstructs the parameters,
key and inputs from the profile and registered state. The Rust service
still checks the supplied input pair against the registry.
The extracted canonical word check covers both the 1,458 input words
and the 729 output words. `outputRoundtrip` and `outputRepack` prove both
directions for the output, with canonicality required for repacking.
`matchedRequest` recovers every matching static request and
`registeredChecked` preserves honest acceptance and the command budget.
`registeredOutputSound` uses the lifetime validity condition, which
requires accepted tables to be correct. `wrongOutputFault` drops that
condition. Accepting a canonical output that differs from
the modeled PBS result triggers `WhirDynamicCharge.fault`. This connects
the output representation to the existing game failure event.

Rust exposes `PlanRequest<D>` as a registered request with a checked
`ClaimedOutput`, parsed `Fields` and a design `D`. The two encodings
serve different purposes.

* `Body::batch_bytes` and `Body::from_batch_bytes` implement the Lean
  `WhirEnvelope.batch` layout at k = 11. The caller supplies two parent
  roots, checked on read, and the representation flags. The lookup stage
  supplies multiplicity claims separately. The parser corresponds to
  `read`. The additional gate depth check in `readFor` belongs to the
  verifier. The service audit regenerates a 7,037-byte Lean fixture
  and compares it with the Rust test input. Rust checks both directions
  and rejects malformed tags, widths, roots, truncation and trailing data.
* `Fields::to_bytes` and `Fields::from_bytes` transport the fixed profile
  locally. An eight-byte little-endian byte count precedes the prior
  transcript frames in `TranscriptFrame.encodeMany` format. The body
  preserves raw 64-bit limbs, packs 16 flags in row order and omits
  lengths for fixed arrays. `bodyBytesExact` and `fieldsBytesExact`
  give the modeled sizes. The body takes 5,674 bytes plus the rows,
  masks, path lengths, nodes and opening blocks counted by
  `variableBytes`. Fields add eight bytes and the prior frame bytes.

For the lookup replay suffix, `replay::append` writes canonical frames
directly into the prefix. `replay::read` validates the entire suffix
before returning borrowed slices. The caller must first separate the
public frames. For n bytes, `replaySize` gives n plus 45 bytes per
65,536-byte chunk, counting one chunk even at n = 0. `replayPrefixFits`
reduces the 64-bit length check to the public encoding length and n.
Neither check establishes that the recorded answers are correct.

`Fields::read_back` checks a verifier-supplied public prefix and reads
four 64-byte starting roots from the replay suffix. A collector selects
each answer length using the preceding answers. Starts consume zero
bytes, reads consume their declared length and hashes consume 64 bytes.
The reader checks the remaining payload length before reserving memory
and copies a single answer across chunk boundaries as needed. Extra
bytes at completion, missing bytes and exhaustion of the local command
allowance reject the record. Local replay makes no additional oracle
queries.

The service audit extracts the Rust `replay_record` loop and instantiates
its traits with Lean's adaptive oracle program and a list of reply bytes.
`replaySound` and `replayReceiptSound` prove that success agrees with the
Lean decoders, including on arbitrary supplied answers. This is a parsing
property. The verifier must separately establish the public binding and
validate the answers. `profileReplay` shows that `replay_limit()` (2^45
commands) suffices for every registered recipe and world in the model.
For honest records the exact local charge is the original collector cost
minus the initial tree construction cost. For arbitrary record contents,
`replayTotal` proves termination with the supplied allowance minus
`replayWork`, using subtraction that stops at zero. The first command
whose answer is missing costs one unit when budget remains. Checking
for trailing bytes costs no command. The count excludes framing, allocation,
byte copies and the collector's internal arithmetic. The online oracle
allowance remains separate.

The audit also extracts the byte copy loop `chunks_take`. For a canonical
Lean record, `cursorStart` establishes the initial byte offset (301),
the available bytes in the first frame and the logical remaining length.
`cursorRead` proves that an in-range read of n bytes copies exactly n
payload bytes and preserves the cursor invariant. If a bytes remain
in the current frame, the physical cursor advances by n plus 45 times
the ceiling of max(0, n − a) / 65,536. A zero-length read never skips
a header. `cursorStep` links the empty and length checks and successful
copy to the replay loop's list-based record under successful allocation.

The extracted `replay_payload` initializes the physical cursor and runs
`replay_record` with the Rust `Payload` implementation of `Record`.
`payloadStart` proves the machine-word arithmetic is safe for every
opened suffix. `payloadTake` proves that oversize reads reject, successful
reads copy the requested bytes in order, and reservation failure rejects.
The Rust allocator adapter uses `try_reserve_exact`. The Lean interface
requires a reservation to return either failure or an empty vector.
Aeneas models successful vector extension without allocator exhaustion.

`CollectorView` relates collector states to Lean programs by their next
command, answer width, continuation on every answer of that width and
final output. Under this relation, `payloadLoop` and `payloadWork` prove
that the extracted loop agrees with list replay, including the command
debit on rejection, if reservations succeed. With fallible reservations
the additional outcome is early rejection after at least one debit.
`payloadSound` connects success to `WhirHonestNativeRecord.readBack`.
`profilePayload` instantiates the honest calculation for the two logs
of a registered recipe.

The Rust `Phases` collector runs the producer and passes its completed
log by reference to `Sampler::start`. The sampler can choose requests
based on that log and every later answer. Switching phases consumes
no command. A zero-width request still consumes one command, including
at the boundary between the two phases. Both logs are retained on
success.

`phaseCollector` proves the extracted composition implements
`WhirHonestPhaseReplay.collect` on arbitrary replies given the two
component state relations and the sampler initialization rule.
`phasesRest` identifies the exact registered producer and sampler
programs. For any successfully replayed answers, `phasesSound` recovers
the registered parser result and exact remaining command budget, even
with fallible reservations. For honest transcripts and successful
reservations, `profilePhases` proves that the two phases together
return the registered result with the same remaining budget.

To record a phase, initialize `Monitor::Ready(machine, Vec::<Entry>::new())`.
The machine issues a `native::Query` and borrows the reply during resume.
The monitor then moves the query and reply into the vector. Repeated
reads retain their individual offsets and answers in order. A start
takes an empty reply and a hash takes 64 bytes. Invalid transitions,
incorrect reply lengths and failed log reservations put the monitor
in the failed state. Exhaustive matches on `ReplayStep` now need a
`Reject` arm. Both phases propagate rejection without charging another
command. Any debit for the attempted read remains in effect.

`monitorView` relates the extracted monitor to Lean's observation log.
`mappedCollector` lets the sampler inspect the original Rust vector
while the proof compares its observations with the Lean log.
`recordedPhases` applies this to registered replay. A successful replay
returns the expected observations for both phases and exactly the
remaining Lean command budget. The theorem allows answer allocation
to fail early. It assumes log reservation preserves entries and succeeds
below the phase command cap. The Rust adapter uses `try_reserve(1)`.
The extracted push and failure transitions are checked separately.

The first concrete machine, `GoldReads`, implements the collection loop
in `NativeFieldVector.collect` between the field start and its receipt.
Initialize it with the pending transcript bytes, the number of bytes
already consumed, the outstanding word count and the remaining trial
fuel. `goldStart` checks that the offset can advance by eight bytes per
trial without wrapping. `goldWordExact` verifies little-endian decoding
and the strict comparison with the Goldilocks modulus.

`goldCollection` proves the phase relation by induction over fuel for
all eight-byte replies. Each trial advances the offset by eight and
uses one unit of fuel. Only accepted words decrease the outstanding
count. The monitor keeps rejected words as well, since the receipt
covers all consumed bytes. A finished log can represent a suspended
request when fuel ran out. The caller must check completion before
issuing a receipt.

For a separate collection record with B reply bytes and F trials,
`goldWork` and `goldReplay` bound command debits by the smaller of F
and ⌊B / 8⌋ + 1. The extra command covers a truncated final attempt.
Successful replay agrees with the Lean observation log and remaining
budget under the reservation contracts above. Each issued read clones
the pending message for the owned log entry. The command count excludes
the cost of those clones and assumes the extracted vector clone succeeds.

`GoldRequest::new` starts from the prepared transcript, a label, a
base-field word count and a trial limit. `goldPending` checks the kind-4
frame, including the 16-byte little-endian modulus and eight-byte count.
`goldRequest` proves the oracle command sequence for the entire request.
The first command starts the field reader. Completion starts a separate
reader on the domain string followed by every raw trial in order and
reads its first 64 bytes. Zero requested words still trigger the receipt.
Exhausting fuel with outstanding words ends the log without a receipt.

For the scalar challenge, `replay::scalar_request` accepts the transcript
before preparation. It prepends the three typed extension frames to the
field request and asks for four Goldilocks words. The 1,158 fixed bytes
in `scalar.bin` include the multiplication table for the basis with
X⁴ = 7. The service audit regenerates the bytes with Lean and checks the
file used by Rust. `goldScalar` establishes command correspondence with
`WhirForkExecution.scalar` given that byte equality. The Rust test also
constructs the table independently.

`phaseWork` bounds replay work for any modeled phase. For a standalone
scalar record, `goldScalarReplay` bounds the Rust debit by trial fuel
plus three commands, including failed attempts and truncated records.
It identifies the exact observations and remaining budget on success
under the reservation contracts above. The receipt bytes are supplied
by the record. Checking them against the online oracle remains necessary.

Use `replay::scalar_replay` to reconstruct a value from a standalone
scalar record after opening its public prefix and roots. It takes
ownership of the transcript and label, retains up to four accepted
words, and advances a byte counter for every trial. It avoids cloning
the pending transcript on each read. It still charges one command for
each reader start and each attempted read, including receipt commands.

The outer option returned by `Fields::read_back` reports record success.
On success, the inner option distinguishes a suspended scalar request
from a completed one. A completed `ScalarValue` contains four canonical
Goldilocks words in basis order and the input for the next operation.
`goldFinish` verifies the kind-5 frame. Its payload contains a 16-byte
little-endian count of consumed trial bytes followed by the 64-byte
receipt digest. Rejected trials contribute to that byte count.

`scalarValueReplay` compares the extracted collector to local replay of
`WhirForkExecution.scalar` for arbitrary replies under the descriptor,
size and allocation contracts. `recordingWork` transfers the fuel-plus-three
command bound to value reconstruction. The proof interprets the words
using the registered degree-four basis. Value reconstruction alone cannot
authenticate the supplied replies or digest. Online verification still
needs the original queries.

For a sequence of row-fold coefficients, `replay::row_folds` runs the
registered `WhirStageExecution.coefficients` program with one cursor and
one command budget. Every draw uses the same row-fold label and trial
limit. Each completed draw contributes 1,356 transcript bytes, including
both copies of the 30-byte label. The constructor checks space for the
whole sequence before starting. The next draw takes ownership of the
updated transcript. The collector keeps the coordinates in draw order
and does not retain intermediate transcripts.

A zero-length sequence returns the original input and an empty list
without a debit. Exhausting trial fuel suspends the sequence immediately.
A missing reply, trailing bytes or insufficient command budget rejects
the record. Finishing a draw and moving to the next costs no additional
command beyond the new reader start.

`foldProgramExact` identifies the sequence with the registered program,
converting the indexed coefficients to an ordered list. `rowFoldsReplay`
compares the extracted Rust collector with Lean on arbitrary record bytes.
For N coefficients and F trials per coefficient, `coefficientsWork` bounds
the debit by N × (F + 3). Success preserves the exact remaining budget
and projected output. On completion, `FoldShape` guarantees N raw rows
with four canonical words each and a final transcript length of the
original length plus 1,356 × N. The proof uses the same descriptor and
allocation contracts as scalar replay.

The generic `DrawPlan` interface lets a Rust plan inspect prior accepted
coordinates before choosing the next label and frame. For `drawReplay`,
the plan must agree with the Lean continuation on every reachable
canonical history. The number of draws and total transcript growth must
be fixed across branches. The Rust test for a data-dependent early stop
exercises a case outside this theorem.

Starting from `StagePlan::Gamma`, `stageProgramExact` and `stageReplay`
cover the challenge sequence in `WhirStageExecution.run`. The caller
supplies the registered row and cross frames, middle bytes and suffix.
Gamma and beta precede N row folds and two DEEP draws. When N is zero,
the first DEEP draw takes both the middle bytes and the suffix. The
projection keeps the final transcript and all N + 4 challenges in order.
On completion the transcript grows by the four supplied byte lengths
plus 5,418 + 1,356 × N bytes.

For F trials per draw, the entire stage debits at most (N + 4) × (F + 3)
commands from one budget. Under the descriptor, buffer, size and opening
contracts, reliable allocation gives exact local replay and remaining
budget even on rejection. With fallible allocation the same equality
holds for non-rejection. This checks replay of supplied bytes only.
The caller must separately authenticate oracle replies and establish
that the frames came from the required computations.

Two constructors reduce the inputs required for stage replay.
`stage_plan` takes serialized row and cross payloads. It writes the
operation byte, both little-endian lengths, and the registered labels.
`stageFrameExact`, `stagePlanExact` and `framedStageReplay` account for
47 row header bytes and 49 cross header bytes.

`typed_stage_plan` takes nested Rust vectors. `RowValues` relates each
stage, table, query and cell to the public shape and corresponding raw
word. `CrossValues` relates each missing table and its evaluations to
the four coordinates in order. These are caller obligations. The
constructor does not validate the shape or check the field range.
`stageLengthExact` covers the four standard unsigned length encodings.
`rowPayloadExact` and `crossPayloadExact` prove that the writers append
the registered encodings to any sufficiently small existing buffer.
Quartics include a vector length of four before the four 64-bit words.

`typedStageReplay` connects these value relations directly to the
extracted plan constructor and replay loop. On completion the transcript
grows by the two encoded payload lengths, the middle and suffix lengths,
and 5,514 + 1,356 × N bytes. The same command bound applies. This Rust
path materializes the two payloads and copies them into their frames.
Transcript growth alone does not account for those copies or for buffer
growth during serialization.

For the two direct `WhirHonestNativeBook` allocations, use
`rotation_stage` or `switching_stage` with an empty initial transcript.
The array type fixes the number of four-lane rows. Each plan fixes one
stage, one table, one query, no missing tables and the corresponding
fold count. The constructors write the raw words directly into the row
frame and emit the empty cross vector. They avoid building nested vectors
and copying intermediate payloads into frames.

| Native stage | Input words | Both frames (bytes) | Draws | Completed transcript (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Blind rotation | 744 | 6,055 | 190 | 263,689 |
| Key switching | 100 | 901 | 29 | 40,219 |

`nativeProgramExact` identifies the projected honest sampler with the
registered stage replay. This works because the native cross vector is
empty and the head, middle and suffix are empty for every challenge
history. The projection retains the final transcript and challenges.
It discards the sampler's mask evaluation and intermediate messages.

`rotationReplay` and `switchingReplay` require the input words to match
the masked folded lanes. For physical row i and lane k, `nativeFlatWords`
reduces this obligation to applying the native flat matrix fold to source
words at offsets 4 × cell + lane, adding the mask at allocation offset
+ 4 × i + k in Goldilocks, and taking the canonical representative.
The constructors accept raw words and do not compute or validate that
relation. The native replay proof also tracks actual answer vectors.
For D draws, F trials per draw and B opened reply bytes, the sum of
answer bytes and vector count is at most B + D × (F + 3). A successful
or suspended replay copies all B bytes and issues one vector per debit.

The `masked_rotation_stage` and `masked_switching_stage` entry points
take separate folded lanes and mask words. They normalize each input
modulo the Goldilocks prime and update the owned lane array in place.
`maskedWordExact` proves canonical addition for any two 64-bit words.
The comparison with the prime minus the second residue ensures that
the addition branch fits in a word.

`maskedRotationReplay` and `maskedSwitchingReplay` compose this loop
with the native constructors and replay. `MaskPath` counts transitions
of the extracted loop body. There are exactly 744 or 100 successful
updates, respectively, followed by one terminating guard check.
These counts are separate from the replay command budget and do not
measure CPU cycles. `FoldedLanes` still requires the input array to
represent the flat matrix folds. `StagePads` requires the pad array to
represent consecutive memory slots beginning at 29,000 or 30,000.
Neither constructor derives that memory from randomness.

The packed input proofs connect the checked Lean evaluator
`NativeGoldPackedFold.evaluate` to those entry points. `lanePairsValid`
and `lanePairsValue` show that the two row-major 4 × 4 matrices at each
round encode the stage query. `laneTableValid` uses the query's size
bound to validate the source prefix. `laneEvaluation` proves successful
evaluation for every row and agreement with the flat fold, including
the constant-table shortcut and zero-round queries.

`PackedLanes` specifies the raw four-word result of each evaluation
at the corresponding offset in the fixed-size array. `rotationInputs`
and `switchingInputs` prove that such arrays exist for every source and
that the projected sampler agrees with replay using those arrays and
the canonical memory words. The packed evaluator in these theorems is
the Lean arithmetic model.

### In-place four-lane Rust folds

The `rotation_from_rows` and `switching_from_rows` entry points consume
186 and 25 owned row buffers respectively. Each cell has four raw
Goldilocks words. Each query pair contains the zero and one matrices
in that order, with four rows of four entries per matrix. At depth d,
every input row needs exactly 2^d cells, with d at most 16. The row
evaluator checks these conditions before the first write. At depth
zero, it returns the sole cell. In each subsequent round the evaluator
reads cells 2i and 2i + 1, applies both matrix products, and writes their
sum into cell i. This halves the active prefix without reallocating.

`evaluateMalformed` proves rejection with the original row intact for
a size or depth mismatch. `evaluateExact` covers valid inputs, including
arbitrary raw representatives. The loop invariant preserves every
unread pair. `bankExact` establishes the order of all four output lanes
across rows. For R rows, `BankWork` counts R × (2^d − 1) cell combinations
along the extracted loop transitions. Each combination uses eight
four-term dot products. This path processes the full active prefix,
including constant, duplicated and zero-padded data. The test suite
compares its field results with `PackedTable::evaluate_slice`, which
has additional shortcuts. No timing comparison is implied.

`rotationFromRows` and `switchingFromRows` connect the extracted bank
result to masking and replay. The earlier premise about precomputed
folds is discharged by the bank proof. The caller must still establish
the row contents, the query matrices and the pad memory. The audit
checks the Rust forwarding calls at the source level and substitutes
the separately extracted Goldilocks multiplication and addition for
the matching trait calls. It does not verify compiler dispatch, machine
instructions, memory allocation costs or timing.

#### Streaming both stages from one captured trace

`PublicKey::stage_trace` saves one 728-control trace for a pair.
`StageTrace::rotation_stage` takes 16 matrix pairs and reads witness
rows 0–83 and 180–185 from that trace. It reads rows 84–179 from
the transformed blind key. `StageTrace::switching_stage` takes nine
matrix pairs and reads 13 coefficient rows followed by 12 borrow rows.
Each method checks the depth before building a row, then folds that
row in place. The largest temporary row holds 65,536 four-word cells
(2 MiB of data). This excludes the retained key, saved trace, allocator
overhead and output. The preassembled rotation bank at the same depth
holds 372 MiB of cell data.

`registeredStreams` derives both masked stage replays from one capture,
the two registered projection chains and a common pad memory. The
theorem uses the calibrated table construction and PBS backend model.
`stageQueryExact` proves that encoding each projection as pairs of
four-by-four word matrices recovers the projection in the correct order.
`padWordsExact` supplies the two slices of pad memory. For callers with
their own encodings, `stagesFromCapture` requires equality after field
decoding. Neither theorem requires preassembled row contents.

| Stage | Cells pushed | Cell combinations | Masked lanes |
| --- | ---: | ---: | ---: |
| Rotation | 12,189,696 | 12,189,510 | 744 |
| Switching | 12,800 | 12,775 | 100 |

`RowPath` counts four-word pushes in the extracted builder.
`StreamPath` sums those counts and the in-place fold counts across
the actual loop transitions. These are operation counts. Individual
trace reads, key preparation, allocation and processor cycles have
no unit cost assigned here. The audit checks the Rust trace adapters
and forwarding calls by source matching. For other chains, `stages_with_queries`
still takes the two matrix arrays from its caller.

#### Fixed projections and auxiliary memory in the registered job

For the concrete v13 job, `StageTrace::registered_stages` takes only
the first 32,768 field words of auxiliary memory. It uses the same
captured trace for both stages. The public roots and the two fixed
chains come from the Lean registration. The Rust code needs no matrix
array for this particular computation.

The key fact is that `WhirHonestNativeAllocation.chain` initializes
the terminal point coordinates to zero. `rotationProjection` and
`switchingProjection` prove the exact effect on **arbitrary** source
tables for these two installed chains. The scalar lane map sends the
first word to the constant coefficient of the extension field and
clears the other three lanes. Each subsequent fold keeps its zero
child. Consequently a row contributes `[row[0], 0, 0, 0]` before
masking. This simplification applies only to the fixed source
projections. The other transcript draws and opening checks still
apply. A change to the registered chains must preserve these proofs
or use the general folds with the corresponding matrices.

| Stage | Source words read | Auxiliary word indices | Mask updates |
| --- | ---: | --- | ---: |
| Rotation | 186 | 29000–29743 | 744 |
| Switching | 25 | 30000–30099 | 100 |

`ProjectPath` and `PadPath` count the successful iterations of the
extracted projection and pad loops. Each iteration reads one word.
The fixed projection needs no row buffer or matrix products.
`publishedStages` connects both projections and masked replays to
the published roots and stream zero of `WhirConcreteV13Protocol.job`.
`fixedStagesExact` also accepts other word representatives of the same
auxiliary memory. The counts exclude the cost of computing each
source word and preparing the trace.

#### Sampling the private auxiliary memory

`StageTrace::sample_stages` draws a fresh stream-zero prefix and
returns the 32,768 words together with both registered stage plans.
The caller retains the words for other computations in this job.
`sample_auxiliary` exposes the same sampler on its own. Sampling uses
a private RNG separate from public Fiat–Shamir draws. Each address
accepts the first candidate below 18,446,744,069,414,584,321.
Six consecutive rejections at one address abort the job. The wrapper
returns `None` and drops the partially written allocation.

`privateFillTotal` accounts for every word returned by any total
source, including rejected candidates. The extracted loop consumes
the corresponding prefix in order and leaves the suffix untouched.
The hard bound is 196,608 calls to `next_u64` per auxiliary memory,
including failure. This counts calls, excluding RNG internals, heap
allocation and initialization. `sampledFixedTotal` uses the resulting
memory for both registered projections on success. It replaces only
the sampled prefix of stream zero in the nine-stream Lean job.

For independent uniform words, `privateOutputLaw` gives the probability
of success with output in any event as the uniform vector probability
of that event times the completion probability. `privateExhaustion`
bounds failure for one auxiliary memory by 2⁻¹⁷⁷. A word rejects with
probability (2³² − 1)/2⁶⁴, so the union bound over 2¹⁵ addresses costs
at most 2¹⁵ × (2⁻³²)⁶. This is a separate failure term for the bounded
sampler. The concrete RNG and freshness across jobs remain assumptions.
The audit matches the Rust RNG adapter, heap wrapper and stage calls
at source level. The sampler loops themselves are extracted.

The base stage plans still use the empty suffix in
`WhirHonestNativeBook.input`. For the installed blinding, use
`v13::veil::VeilJob::sample` once per proof and pass the captured trace
to `VeilJob::stages`. The returned plans append the VEIL frames just before
the first DEEP draw. Each suffix contains an 88-byte blinded evaluation
frame and a 7,575-byte frame for 228 quartic coefficients.

The job uses stream zero for both the stage pads and the evaluation.
Rotation reads its 186 four-word rows starting at 29000 and its final
quartic at 29744. Switching uses 25 rows starting at 30000 and the
quartic at 30100. The row weights start after gamma and beta.
`veilRhsExact` proves the memory formula, including the zero exponent
of beta in the single stage. `veilRotationTail` justifies copying stream
four directly. `veilSwitchingTail` adds the weighted rows of stream seven
to stream six, with 228 base-field words per row.

`veilRotationReplay` and `veilSwitchingReplay` connect the extracted
schedule and frame writer to Lean's installed stage generator given
correct folded lanes, pads and callback outputs. The respective transcript
growth bounds are 271,352 and 47,882 bytes. The command bounds are
190 × (fuel + 3) and 29 × (fuel + 3). They exclude the cost of field
arithmetic, allocation, message copies and CPU time. The replay theorems
also bound the number and total length of copied answers.

`otpHornerExact` exchanges the row and coordinate sums. Rust first
accumulates the four weighted columns, then uses three quartic products
in Horner order for each bank. `otpColumnsExact` proves 744 rotation and
100 switching iterations of the extracted `weighted_column` loop.
`tailBankExact` proves another 5,700 iterations for the 228 switching
coefficients. Each iteration performs four base-field multiply-adds.
Rotation copies its tail without running the loop. Rust tests compare
every encoded coefficient and the evaluation against a separate
row-by-row implementation using schoolbook multiplication modulo X⁴ − 7.

`publishedInstalledStages` instantiates both callbacks for the published
registered job. For a valid challenge history, `bankOutputExact` connects
the extracted Rust `bank_output` to the Lean payload. The computation
reads gamma, skips beta, collects 186 or 25 weights, folds the columns,
reads all four final pad words and evaluates the quartic expression.
It writes 228 canonical tail entries per bank. `rotationSourceExact`
and `switchingSourceExact` use this result for registered replay.

FormalProof4FHE's `scripts/check-whir-v13-service` includes the field
proofs in the same Lean check as the bank computation. The independent
`scripts/check-hasteboots-whir-check` also checks the Horner expression.
Both use the same lowering of Rust quartic operations. `veil_basis_exact`
identifies the coordinates with the registered basis. `bankHornerExact`
uses `veil_horner_exact` to prove the lowered computation through the
conversion back to canonical words. The Rust type layout, operator
dispatch and conversion to the lowered representation remain reviewed
source assumptions. The checker pins the outer `Bank::finish` selection
and constructor wrapper to their modeled source forms.

`registeredBankWork` counts continuing iterations for one successful
call per bank on valid histories. It includes the inner column loops
separately from the writes that invoke them.

| Bank | Weight reads | OTP column steps | Tail column steps | Tail writes | Total steps | Column multiply-adds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rotation | 186 | 744 | 0 | 228 | 1,158 | 2,976 |
| Switching | 25 | 100 | 5,700 | 228 | 6,053 | 23,200 |
| Combined | 211 | 844 | 5,700 | 456 | 7,211 | 26,176 |

The last column counts four base-field multiply-adds per column step.
These counts exclude terminating loop tests, straight-line work such
as Horner evaluation, allocations and machine-level costs.

`veilSampleWork` accounts for the four private buffers in call order.
They use 32,768, 912, 912 and 5,700 field samples. With six attempts per
sample, the bound is 241,752 RNG calls, including rejected words and any
early stop. `sampledInstalledStages` connects successful fills to the two
stage plans, preserving the prior job outside those four stream prefixes.
For uniform sampling, `veilExhaustion` bounds the sum of the four
marginal exhaustion probabilities by 2⁻¹⁷⁶. This covers failure in any
buffer by the union bound. The bound assumes the stated distribution
for each buffer and does not establish the security of a concrete RNG.

#### Private streams for a registered proof

Use `v13::veil::ProofCoins::sample` once per proof. Pass the same
`coins.stages.veil` to the stage plans and read the two masking
polynomials through `coins.stages.rotation_mask(i)` and
`coins.stages.switching_mask(i)`. Read the final mask through
`coins.final_mask(i)`. A mask read returns four canonical Goldilocks
words or `None` for an out-of-range index. Any sampling failure discards
the whole job. The following table gives the allocation order.

| Lean stream | Rust buffer | Field samples | Use |
| ---: | --- | ---: | --- |
| 1 | `first` | 32,768 | Rotation multiplicity tail |
| 2 | `second` | 32,768 | Switching multiplicity tail |
| 8 | `final_mask` | 131,072 | 32,768 final mask coefficients |
| 0 | `stages.veil.auxiliary` | 32,768 | Shared auxiliary memory |
| 4 | `stages.veil.rotation` | 912 | Rotation tail |
| 6 | `stages.veil.switching` | 912 | Switching tail |
| 7 | `stages.veil.rows` | 5,700 | Switching row coefficients |
| 3 | `stages.rotation_mask` | 1,048,576 | 262,144 rotation mask coefficients |
| 5 | `stages.switching_mask` | 1,048,576 | 262,144 switching mask coefficients |

The two multiplicity buffers use absolute indices. The histogram
overwrites the logical prefix in the Lean row, so only later entries
use the sampled tail. `lookupMatrixExact` proves that interpreting the
finite tail and auxiliary buffers preserves that row and its weighted
sum. `registeredMaskOpenings` covers the initial stage claims for every
batch. `finalMaskClaims` covers both the final claim and its encoded
mask row.

The arrays hold 2,334,052 field words (18,672,416 bytes).
`sampledProofCoins` bounds the total at 14,004,312 RNG calls including
rejections and early exits. It recovers the Lean job from successful
buffers, maps the stream numbers back to allocation order and installs
the registered stage replays. `finiteJobExact` proves equality of the
reconstructed job and final mask plan with those of
`WhirConcreteV13Protocol` for the decoded streams, extended by zero
outside their stored ranges. `maskCoefficientExact` checks the extracted
index arithmetic and coordinate order, including rejection before
multiplication for every out-of-range machine index.

For uniform draws under the individual buffer laws, `proofCoinsExhaustion`
bounds the sum of the nine exhaustion probabilities by 2⁻¹⁷⁰.
This is a union bound for sampling failure. It does not establish a
joint distribution for a concrete RNG, secrecy of the masks, or the
security of the complete Rust prover. The extraction covers the fill
loops and coefficient reads. The service checker pins the allocation
wrappers, lengths and sampling order at source level. The cost excludes
allocation, zero initialization and the internal work of the RNG.

#### Masked lookup multiplicities

Use `StageTrace::multiplicities(&coins)` to obtain both masked rows
from the same saved PBS trace. The registered producer reads each
coefficient once, then processes all its levels before fetching another
coefficient. It adds weight two to each bin for the two logical copies.
All 296 zero-padded rotation rounds share a single nine-level zero
word with weight 1,212,416 (296 × 2,048 × 2). Each update adds its
weight to the masked row in the Goldilocks field. The producer uses no
address arrays.

`WhirWeightedLookup` proves the sum identities for duplicate copies
and zero padding. `weightedExact` relates the extracted outer loop and
per-level loop to the flat weighted sum. `capturedLookupWork` uses the
728 saved rotation records and the switching nonce buffer to prove
that both resulting rows equal `WhirHonestEntries.row` at every stored
position, given the registered source consistency and NTT setup.

| Stage | Outer iterations | Weighted updates | Prefix writes | Updates plus writes |
| --- | ---: | ---: | ---: | ---: |
| Rotation | 1,490,945 | 13,418,505 | 1,534 | 13,420,039 |
| Switching | 1,024 | 13,312 | 255 | 13,567 |
| Combined | 1,491,969 | 13,431,817 | 1,789 | 13,433,606 |

The rotation outer count includes the single synthetic zero word.
`LookupPath` tracks outer iterations and per-level updates separately.
The last column counts writes to the masked rows. It excludes allocation,
tail copies, loop checks, and the cost of the arithmetic within an
iteration. The checker pins the Rust adapters for trace reads, row
initialization, stage selection and failure propagation.

To compare both schedules on an x86-64-v3 host, run the standalone
benchmark from the HasteBoots root. It checks identical output after
every pair of runs, alternates order, and reports the median of 13
timed samples after warmup. It measures histogram accumulation on
synthetic inputs and excludes PBS trace capture and row initialization.

```sh
rustc --edition 2024 -O -C target-cpu=x86-64-v3 tools/bench_v13_lookup.rs -o /tmp/bench_v13_lookup
/tmp/bench_v13_lookup
```

For lower-level streaming, call `ProofCoins::rotation_multiplicity()` or
`ProofCoins::switching_multiplicity()`. Both constructors now select
the registered width internally and return a `Multiplicity` directly.
For each active cell, pass the zero-based request and first matching
row index to `v13::multiplicity::rotation_bin` or `switching_bin`.
An invalid request or position returns `None`. Feed chunks of the
resulting 16-bit addresses to `Multiplicity::extend` and call `finish`
after the last chunk. Each active occurrence contributes one increment.

`WhirNativeTableLayout` proves the following layout by deduplicating
complete tables in first-occurrence order. Rotation requests 0–17 use
the residue modulo nine. The three 64-row switching tables differ in
their comparison bits and require separate bins.

| Stage | Request or residue | Height | Base |
| --- | --- | ---: | ---: |
| Rotation | 0–3 | 257 | 0 |
| Rotation | 4–7 | 256 | 257 |
| Rotation | 8 | 1,021 | 513 |
| Switching | 0 | 32 | 0 |
| Switching | 1–5 | 64 | 32 |
| Switching | 6 | 64 | 96 |
| Switching | 7–11 | 64 | 160 |
| Switching | 12 | 31 | 224 |

The constructor copies the 32,768-word tail and replaces the histogram
prefix with stream-zero pads at offset 0 or 21,504. The counter adds
directly to these pads in the Goldilocks field. An out-of-range address
causes `extend` to discard the partial row. The caller can reuse a small
chunk buffer throughout. Materializing the entire rotation address list
would take 72 MiB.

`histogramInitExact` and `histogramBatchExact` prove the extracted loops,
including the rejection test and a bound on updates before failure.
`lookupBinCount` connects the flattened addresses to the Lean sum over
requests and cells. `multiplicityExact` proves equality to
`WhirHonestEntries.row` at all 32,768 stored positions whenever the input
chunks are a permutation of the active addresses and the width and
offset match the registration. The address order and chunk boundaries
are unrestricted.

For this lower-level API, `fixedMultiplicityWork` counts 37,748,736
rotation and 26,624 switching increments, plus 1,789 prefix writes.
The caller must supply the entire address multiset. The registered
producer proves its own coverage and combines repeated contributions.

`rotationTraceAddress` and `switchingTraceAddress` prove that for each
registered lookup cell the extracted Rust address function returns
exactly its Lean bin. They require a word equal to the coefficient
at the registered source location and the corresponding level.
`WhirNativeComparisonIndex` proves that the digit, flag and incoming
borrow formulas recover the first matching table row without a scan.

`WhirNativeAddressCoverage.rotationCells` and `switchingCells` give
bijections from the producer coordinates to the registered requests
and logical cube points. `rotationInput` and `switchingInput` identify
the level and coefficient at each such point, including the repeated
copy and zero-padded rounds. This accounts for the permutation induced
by the packed source layout.

The release test `streamed_trace_stages` independently counts the
requests in table order and checks both masked prefixes and tails.
The registered sender also needs opening computations, phase command
bounds and integration with the verifier.

#### Diagonal claims for the lookup matrix

Call `fold::multiplicity_dot` once per masked row with its 32,768
quartic weights in the registered basis. It returns four canonical
Goldilocks limbs. Both calls use every position, including the sampled
tail. The last-coordinate test isolates the final tail word in one
limb and compares all four limbs with independent 128-bit arithmetic.

`multiplicityDotExact` connects the extracted Rust function to
`WhirHonestMatrix.dot`. Each call executes 32,768 iterations of
`weighted_column`, performing four base-field multiply-adds per
iteration. The pair takes 65,536 iterations and 262,144 multiply-adds,
excluding initialization and canonicalization. `capturedDiagonal`
shows that the same captured trace produces both rows before the
weights are selected. The theorem takes arbitrary weight vectors.

#### Batched lookup weights

Build `gate::LookupColumns` from two `gate::LookupBatch` values with
scratch for 1,534 rotation and 255 switching quartic cells. Each batch
supplies the lookup challenge and ordered groups. Construct each group
with `fold::LookupGroup::select` from its start, ordered rows, row
challenge y and a bounded slice of candidate shifts. It returns the
number of consumed draws, the canonical shift and the computed group.
Advance the draw cursor by that count. If no candidate works, abort.
A start plus row count that overflows usize also fails. The lower-level
`from_table` and `new` constructors take a supplied shift or precomputed
denominators respectively.

For a row of width w, reverse Horner evaluation starts at zero and
performs w multiply-adds, then adds z with a final multiply-add by one.
This gives z + sum(row[i] × y^i), including z for an empty row. The
entire table uses C + R calls to `gate_product` for C entries across R
rows and stores R quartic denominators. There are no oracle calls during
this computation. The selector uses one additional quartic multiply-add
per draw to canonicalize the shift. It skips compression for a zero shift.
For every nonzero shift, it computes the whole table and scans the
denominators through the first zero or the end. The first successful
table is reused for expansion. The lower-level batch inversion still
checks for a zero product.

`lookupDenominatorExact` connects the reverse loop to the forward
`WhirLookupWeights.row` specification. `lookupTableExact` counts both
loops and checks construction and overflow. `shiftScanExact` counts the
denominators read for a candidate. `lookupSelectExact` verifies
the first acceptable shift against `WhirLookupWeights.accepts`,
including the consumed prefix length and exhaustion. `tablesBuiltExact`
gives the per-group executions in registration order. `tableGroupsExact`
establishes that the resulting denominators are nonzero and match the
inputs for expansion. The successful stage requires an acceptable draw
in each supplied slice.

For a successful `WhirLookupRetry.retry`, `retryReadsExact` reconstructs
the consumed list of shifts, including the rejected ones, from scalar
reads with the same world, successive transcript prefixes and exact
observation log. `retrySelectExact` proves that the canonical encoding of
those reads makes the extracted selector return the registered shift
and table while consuming the entire reconstructed slice.

#### Live lookup draws

Use `gate::draw_table` for a single table on a child transcript. Pass
the online slot and salt, the current transcript, table start and rows,
per-scalar fuel F and reciprocal attempt budget A. On success keep the
returned transcript, challenges y and z, compressed group and total word
trial count. The wrapper checks arithmetic bounds and reserves space for
the longest transcript before entering the kernel. A failure aborts
the lookup. This includes allocation and size failures in the wrapper.

`kernel::live_table` samples y once. `kernel::live_shift` then samples z
up to A times. Every completed scalar extends the transcript, even if
the shift is zero or a denominator vanishes. A scalar that exhausts F
word trials terminates the whole operation immediately. With A = 0 the
kernel still samples y before returning failure, as specified by
`WhirLookupRetry.challenges`.

`liveShiftExact` and `liveTableExact` relate these extracted kernels to
the registered retry program and the one-table challenge program in a
shared oracle world. For k shift draws and U total eight-byte trials on
success, the transcript grows by 1,356 + 1,368k bytes. The observation
log contains U + 3(k + 1) commands and 8U + 64(k + 1) output bytes.
Failure costs at most (A + 1)(F + 3) commands and (A + 1)(8F + 64)
output bytes. These are oracle costs. Table arithmetic is counted
separately above. The service checker pins the Rust table adapter and
forwarding code. The proof assumes the stream contract, descriptor and
size bounds.

#### Ordered registration branches

Call `gate::draw_tables` once for each branch on its own child transcript.
Pass tables in the order given by `WhirLookupLayout.rows`. The kernel
threads each completed receipt into the next table. A failed draw stops
the branch before any further table is read. An empty branch returns the
original transcript with empty vectors and zero trials. Retain the
challenge pairs for the layers and the compressed groups for
`LookupBatch` once the branch delta is available.

For m tables and k total reciprocal draws on success, m ≤ k ≤ mA.
The transcript grows by 1,356m + 1,368k bytes. With U word trials, the
observation log has U + 3(m + k) commands and 8U + 64(m + k) output
bytes. The cumulative trial bound is (m + k)F. On failure the bounds
are m(A + 1)(F + 3) commands and m(A + 1)(8F + 64) output bytes.
The wrapper checks the trial and transcript size bounds before entry.
The extraction assumes successful allocation.

`liveTablesExact` relates the loop to `WhirLookupRetry.challenges`.
`registeredTablesExact` specializes this result to registered rows. For
any later sums and delta with enough space for the expanded terms, the
returned groups equal the groups of a `TableBatch` for that registration.
Each table's reciprocal reads form a sublist of the shared observation
log. This supplies the batch input used by `liveStageExact`.

#### Lookup top frame and branch delta

Call `BranchDraws::begin_layers` with the registered slot count and a
`LookupTop`. Slots count repetitions of requests. Each of the four
vectors must have that many entries. The frame writes evaluations,
masked sums, masked denominator products and masked inverses in this
order. The evaluation entry contains four quartics. The other entries
each contain one. Every vector has its own native length prefix.
For n slots with a prefix of L bytes the frame occupies 44 + 4L + 231n
bytes including the tag. L is at most nine.

`BranchLayers::inputs` exposes the extended transcript and ordered
challenge pairs. The table draws and running trial count are private.
`BranchLayers::finish` accepts a native layout, the auxiliary memory,
a `StageTrace` and a `GkrWriter`. It returns the registered branch and
the deferred stage plan together. It appends the masked terminal frame
and draws delta using the original salt, slot and fuel. The delta
request adds 1,378 transcript bytes on success. It consumes U word
trials, U + 3 oracle commands and 8U + 64 output bytes. The returned
trial count includes the earlier table and layer trials.
`RegisteredBranch::batch` pairs the retained groups with this delta.

`lookupTopExact` proves the byte layout and recovers the sums by applying
the registered reader to the emitted frame with any suffix.
`lookupTopReject` covers all four length checks. `liveDeltaExact` covers
the scalar and its failure path. `branchRegistrationExact` connects
the two kernels to the branch verifier given a matching child start,
ordered table run and layer run. It uses the stored sums and the
sampled delta for the registration.

#### Registered lookup layers

Choose `GkrLayout::rotation()` or `GkrLayout::switching()` for the
corresponding comparison tables. The mask frame records the
multiplicity offset + width + 4. With n layers, R = n(n+1)/2 rounds
and S request slots, the terminal masks begin at that address plus
12R + 4n + (48 + 28n)S. The driver checks the slot count and rejects
any region extending into the reserved tail starting at word 32,264.

Draw the initial fold challenge, write the mask frame and draw the
masking challenge even when n is zero. At depth d from 1 through n,
draw alpha and process d cubics. Each cubic frame has the depth and
zero-based round before its coefficients. Starting with the second
round, check that p(0) + p(1) equals the previous evaluation before
drawing rho. The writer receives rho after the frame is absorbed.
Write one row of four child evaluations per slot and then draw the
layer fold challenge. The driver retains the final layer's rho
vector and fold challenge mu. Discard the writer on failure.

A successful schedule uses D = 2 + 2n + R scalar draws before delta.
The driver reserves 1,360D + 62 + 193R + n(64 + 132S) bytes for this
part, allowing nine bytes per ordinal. It counts the actual eight-byte
trials from every draw, including rejected words. For U such trials,
the schedule issues U + 3D oracle commands and reads 8U + 64D bytes.

`gkrMasksExact`, `gkrPolyExact` and `gkrChildrenExact` match extracted
encoders to the registered frames. `gkrExecutionPath` decomposes a
successful Lean execution into its ordered frames and scalar draws.
Under the stream specification and size bounds, `gkrWorkExact`
realizes these draws with the extracted scalar kernel and proves the
two accounting equalities above. Both paths retain the label and
quartic value of every draw in order. `gkrLastExact` locates the
final rho sequence followed by mu in that same event list.
`retainedUnique` proves a suffix of the native length determines
both the rho slice and mu uniquely.

`kernel::gkr_draw` accepts one of five request types. First and Alpha
draw directly. Mask, Rho and Mu first append the encoded offset,
cubic or child vector respectively. `gkrPendingExact` matches the
frame and scalar label to the registered message, given the wire
data and sufficient room. `cursorFromRun` links a successful registered
draw to the updated Rust transcript, challenge and cumulative trial
counter under the stream specification and size bounds.

`gkrDrawExact` accounts for a single cursor request even when it
returns `None`. For n word trials the stream input after domain
selection is the length of the transcript including any new frame,
plus the label length, 1,233 bytes and 8n bytes. On exhaustion,
n equals fuel, the oracle log has n + 1 commands and output is 8n
bytes. A completed draw has n + 3 commands and 8n + 64 output bytes.
`cursorTotalExact` checks the cumulative counter against the actual
number of trials. Overflow discards the result after the digest and
still incurs the full completed-draw cost. The Rust cursor test
forces a rejected word, all earlier exhaustion points, exact fit
and overflow by one trial.

The extracted `fold::collect_layers` drives both loops through
`LayerSource`. Its callbacks receive one-based depths and zero-based
rounds. `LayerCalls` specifies the callback results and state changes.
Each successful callback returns the corresponding registered draw.
A failed callback returns `None` and its resulting state. There are
no requirements on subsequent callbacks after failure.

`collectRoundsExact` and `collectLayersExact` prove that the loops
propagate that first failure and its state, or return the last layer's
mu and ordered rho vector on success. The callback count includes
the first failed call and is bounded by 2n + R, with equality on
success. This counts attempts to draw a scalar, including a callback
that can fail before an oracle request. It excludes the initial fold,
masking challenge and delta. `collectedRotationQuery` and
`collectedSwitchingQuery` connect successful collection to the
extracted query builders and specialize the count to 250 and 75.
The Rust test `layer_collection_stops_at_each_failed_draw` checks
every failure position, complete success and the zero-layer fallback.
The positive-depth Lean theorem covers both native layouts.

#### Online layer callbacks

The extracted `fold::OnlineLayers` combines a writer, a challenge
cursor, the slot count and an optional previous claim.
`onlineClaimExact` checks all four encoded limbs of the Boolean sum
against that claim. `onlineNextExact` identifies the next claim with
the cubic evaluated at the decoded challenge.

`onlineAlphaExact`, `onlineRhoExact` and `onlineMuExact` give the
result and state after each specified callback trace. A missing
polynomial, mismatched claim, missing child vector or incorrect slot
count stops before the draw. A failed draw retains its returned
cursor. If the writer fails after a draw, the cursor has already
advanced. In particular, a failed bind retains the new claim.
`online_layer_failures_preserve_callback_order` exercises these paths.

`onlineScheduleExact` turns the writer and cursor traces into
`LayerCalls` for the extracted adapter. Its work list counts one
event per writer call, cursor request, claim check or claim update.
A failed schedule counts the executed prefix, with at most five
events per attempted callback. On success, each layer has two
events at alpha and three at mu. The first cubic has four events
and each remaining cubic has five. `onlineSuccessWork` gives
4n + 5R events, or 1,130 for rotation and 315 for switching.

These events have different costs. A cursor request includes the
scalar work described above. The trace theorems assume the specified
writer and cursor method results. They do not derive the concrete
writer's messages from the witness or price its internal work.
The Rust forwarding methods and request mapping are source-checked.

#### Four initial standalone trees

Use `StageTrace::prepare` with the registered slot, published salt
and a cryptographic RNG. It derives the initial gate layout internally,
samples one nine-stream job and keeps the full codewords, nodes,
corrected rows and comparisons in `rows::Prepared`. Only the requested
openings belong in the public proof. Keep the prover state private
and discard it on failure.

`StageTrace::multiplicities` ends with the sampled tail. For a
commitment, `balance_lookup` then replaces four words per row. In
rotation, the pad at word 1,534 is subtracted from the auxiliary
pad at 1,534 and written at 32,268. In switching, the pad at 255
is subtracted from the auxiliary pad at 21,759 and written at
32,272. `balanceLookupExact` proves both corrections, including
the unchanged entries.

The fourth row uses the **initial** template. The subsequent installed
gate commitment has its own challenge-dependent contents. For this
first tree, `initial_gate_row` writes 1,745 cells into a zeroed row.
It evaluates each of the first 1,625 products directly from three
four-word pad addresses. The final 120 cells copy their additive pads.
The last one copies words 6,976 through 6,979. In `balance_gate` those
four entries cancel the matching auxiliary words, so words 32,276
through 32,279 receive the negatives of auxiliary words 32,264
through 32,267.

| Initial gate indices | Source | Pad bases |
| --- | --- | --- |
| 0–89 | Rotation top, five per slot | 4,138 and 4,642 |
| 90–1,169 | Rotation inner, three per slot and layer | 5,002 |
| 1,170–1,234 | Switching top, five per slot | 22,463 and 22,827 |
| 1,235–1,624 | Switching inner, three per slot and layer | 23,087 |
| 1,625–1,744 | Unused | Four times the gate index |

The trees commit to the auxiliary, rotation, switching and initial
gate rows, in that order. Each uses a 15-variable Boolean input,
a difference transform and a bit-reversed 131,072-point Goldilocks
transform. Every leaf starts with WHB1, the auxiliary context and
round zero. The index and count precede four canonical evaluations.
The online slot and salt apply to both leaves and parents. Each
descriptor is a singleton and uses its tree root directly.

`initialPrepared` connects the same 728-round capture, initial
commitments, branch runs and recorded replies to the registered
starting program and successful checked producer. It constructs
the expanded circuit internally for `basePrepared`. The layout
proof covers every gate in the registered Lean template.
`initialProductLoop` and `initialProductsExact` verify the compact
Rust evaluator, preservation of the zero tail and the final correction.
The proof also covers the extracted header, leaf and histogram
operations, with the row transform and tree reduction models. The outer Rust schedule and SHAKE256
adapter are pinned for source review. Allocation and Rayon are outside
the extraction.

| Cost in four initial trees | Amount |
| --- | ---: |
| Field differences | 983,040 |
| Butterfly slots, upper bound | 4,456,448 |
| Leaf hashes | 131,072 |
| Parent hashes | 131,068 |
| Hash input bytes before domain separation | 33,291,752 |
| Digest bytes | 16,776,960 |
| Padded SHAKE256 input blocks | 524,280 |

Together with the comparison producer this costs at most 266,318
observations and 1,006,461 padded input blocks. For T comparison
word trials the payloads total 98,718,497 + 8T input bytes and
16,799,552 + 8T output bytes. These are logical costs under the
shared oracle. The replay carries only four roots and the recorded
comparison answers from this portion. Stage sampling, final gate
work and WHIR openings are separate.

`scripts/v13-base-vector.py` in FormalProof4FHE computes a reference
root by direct polynomial evaluation and SHAKE256. The service check
compares that vector with the Rust test. The full-size
`v13::rows::base::tests::prepared_from_one_job` test checks all four
retained rows and paths. `initial_commitment_matches_expanded_template`
also compares all 32,768 words of the compact and expanded circuits
on random inputs and field boundary values.

#### Sampling the two registered stages

Call `Prepared::stages` to continue the same job. Each branch saves
its input through the top frame. The stage resumes there, using the
masked terminal bank at the final GKR point. It does not rerun the
blind rotations. The live sampler and scalar replay use the same
`VeilPlan`. Gamma, beta and the row weights determine the two VEIL
frames. The two DEEP challenges follow those frames. Keep both final
transcripts and the accepted coordinates for subsequent openings.

| Successful stage | Rotation | Switching |
| --- | ---: | ---: |
| Saved head bytes | 14,108 | 18,401 |
| Masked row frame bytes | 6,005 | 851 |
| Cross frame bytes | 50 | 50 |
| Row weights | 186 | 25 |
| VEIL suffix bytes | 7,663 | 7,663 |
| Scalar draws | 190 | 29 |
| Final transcript bytes | 285,460 | 66,283 |

For T trials across the stages, 876 ≤ T ≤ 1,971. The stage tape
has 438 starts, 657 + T commands, 29,594,929 + 8T input bytes,
14,016 + 8T reply bytes and at most 218,298 padded input blocks.
The two VEIL banks together take 7,211 continuing loop iterations
and 26,176 base-field multiply-accumulates in the bank model.
A rejected word still goes into the receipt and the tape. Exhaustion
ends the job immediately.

`savedStageSources` identifies the copied heads and the two masked
plans on a successful comparison. `liveChainPath` verifies the loop
including early termination. `stagePairReady` connects the two
extracted live samplers to the stage messages, their saved outputs
and the same replay tape. This part assumes the corresponding Lean
runs, the stream specification and the fixed descriptor. The callback
and reservation adapters remain source-checked.

`stage_rejections_and_exhaustion_match_replay` forces failure at
each switching draw in turn and checks the successful nine-trial
boundary. The full-size `native_writer_both_branches` test also
recomputes every SHAKE256 request and receipt, checks both final
transcripts against scalar replay and verifies the byte and block
totals. Run the ignored tests explicitly for these large jobs.

#### Writing and reopening the registered prefix

For local proof generation, call `Service::proving_input(index)` on
a live service with a native key. The view borrows the key, pair
and packet from the same installed entry and carries its slot and
salt. Empty or invalid indices and a stopped service yield `None`.
Call `evaluate()` once on the view, then `record(&mut prover_rng)`
on the resulting trace for each attempt. Always use fresh prover
randomness independent of the service RNG. These helpers operate on
published registration data and charge no verifier credits. They
are outside the remote command interface.

The saved evaluation borrows the input pair and keeps both 1,024-word
halves of the accumulator used for extraction. The public output and
all 2,048 accumulator words come from that same evaluation. Clients
using the lower-level `Prepared::record` supply the matching packet
themselves. It consumes the prepared job and returns a `Recorded`
value.

The first 39,437 bytes encode the public frames. The remaining
payload has four 64-byte roots followed by the comparison and
stage replies, including rejected words. `kernel::append_record`
writes straight into the reserved destination. The comparison tape
ends at or before payload offset 47,832. Only the stage tape can
cross the 65,536-byte boundary. The last frame is omitted when
the first holds the entire payload.

Let T count all attempted words across comparisons and stages.
On success 2,264 ≤ T ≤ 5,094. The table counts the four initial
trees once. Their hash replies do not go on the replay tape.

| Quantity | Count |
| --- | ---: |
| Starts on the two reply tapes | 1,140 |
| Replay commands | 1,712 + T |
| Total commands to issue the record | 263,852 + T |
| Request bytes | 128,313,426 + 8T |
| Answer bytes | 16,813,568 + 8T |
| Padded input blocks at 136 bytes per block | ≤ 1,224,759 |
| Replay payload bytes | 36,864 + 8T |
| Complete prefix with one or two 45-byte headers | 94,458 to 117,143 bytes |

These are logical transcript counts. The registration, public key
evaluation, gate proof and subsequent openings have their own costs.

`recordedHeaders` identifies the two saved heads with the ones
selected by the native sender. `preparedRecord` and `registeredRecord`
connect the successful Lean runs to the extracted writer, reader,
the exact pair of decoded logs, and the header used by the gate fork.
The latter takes a 39,437-byte public entry for the same statement.
`allPublicValues` and `publicRecordExact` derive its fields from the
packed input, output, accumulator, registered packet and fixed profile.
The fixture check compares the fixed bytes with Lean's encoders.
`recordOnSlot` specializes this to a successful registration with the
trusted setup and a well-formed pair. The pads used in the new proof
can differ from the registration pads. The tests in `full_registration`
exercise two fresh jobs after a duplicate registration and check the
published packet and service budget.

The proofs use the stream and fork specifications. Allocation, the
Rust hash implementation and the callback scheduling remain outside
these byte and cost proofs.

`direct_record_agrees_at_split_boundary` checks both extrema,
the three lengths around 65,536 and rejected overlong fields.
`prepared_from_one_job` builds a full-size job with synthetic
registration digests, independently evaluates the output and
accumulator, and checks all bytes against the general frame writer
and reader.

#### Reusing the online SHAKE256 prefix

Each recording starts with an empty cache in the slot and salt domain.
For scalar draws, the recorder compares the entire previous input
with the beginning of the new input. On a match it absorbs only the
suffix. A mismatch or a shorter request restarts from the same domain.
If reservation fails, the direct reader leaves the cache unchanged.
Each call finalizes a clone for its own reader. The independent receipt
always starts with the domain and the consumption tag. Fork starts
and receipt queries bypass this cache.

The two tapes retain their full logical charges. `reused_bytes()`
counts the matching prefix lengths, `compared_bytes()` counts the
lengths submitted to slice equality, and `saved_blocks()` counts
complete SHAKE256 input blocks reused. A match of k bytes saves
floor((42 + k) / 136) blocks, with final padding paid on every draw.
This accounting excludes the cost of comparisons, copies, cloning and
squeezing. The comparison lengths give an upper bound on bytes tested.

`cacheRequest` proves the extracted update and counter values from
the reset and incremental absorption laws. `cacheStream` transfers
the fresh reader specification to either path. `recordCacheReports`
covers arbitrary selections of cached starts on both complete logs.
The Rust glue, allocation decisions and SHAKE256 remain trusted.
The ignored `native_writer_both_branches` test reconstructs each
request independently, compares all answers and counters, and times
the same scalar windows with and without caching. Timings are
diagnostic. They exclude comparison tree construction and all other
proof stages.

In two standalone release runs of that test on this development
host with `target-cpu=x86-64-v3`, the median of five passes over
347 scalar comparison streams was 186–219 ms fresh and 4.2–4.3 ms
cached with logging. The corresponding medians for 219 stage streams
were 85–86 ms and 2.1–2.2 ms. The fixed transcript reused 476,554 of
481,638 comparison input blocks and 214,933 of 217,955 stage input
blocks. Timing depends on hardware and load. Neither the rate nor
the speedup applies to the whole prover.

#### Installing the recorded gate products

Call `Recorded::install` once after the two tapes have been built.
It consumes the record. The returned `Installed` keeps the original
record and the new gate row together. For each branch the builder
takes its masked top messages and layer messages from this job.
It checks 18 rotation slots across 20 layers and 13 switching slots
across 10 layers. Each slot contributes five products at the top and
three per child layer. This gives 1,170 rotation products and 455
switching products. Each factor has a public constant and subtracts
four indexed auxiliary pads. The remaining 120 gates have two zero
factors. All 1,745 output positions include the additive pad.

The fourth tree in the replay frame belongs to the initial assignment.
That frame stays byte-for-byte intact. For the response, `rows()`,
`trees()` and `descriptors()` reuse the first three commitments and
expose the populated fourth row and its new tree. `finish()` uses
these four digests, with padding 15, cursor 0 and gate count 1,745.
Each descriptor selects slot 0 of a one-row group.

The extracted shape and gate loops are covered by `installedBuild`.
`installedPackage` ties the factors to the two recorded comparison
branches and the retargeted package. `installedGateRow` gives the
balanced row and `installedCost` counts the 13,000 sparse terms across
the two factors. These counts exclude vector allocation and the new
tree. The Rust ownership and tree scheduling code is checked by
source digest and exercised by `prepared_from_one_job`, including a
separate traversal of every gate and a check of the new fourth path.

#### Starting the gate proof from the installed job

Call `Installed::begin_gate` on the job above. It uses the original slot,
salt and complete recorded prefix, appends the response finish frame,
and opens a gate child with cursor zero. It derives the 1,534 rotation
weights and 255 switching weights from the comparison messages, reads
the two committed multiplicity rows and writes the two masked claims.
It then samples the linear challenge with a cap of nine word trials.
On success `GateStart` retains the installed job, both short columns,
both claims, the challenge, its trial count and the child transcript.
A failed draw returns `None` and consumes the job.

`registeredInstall` connects the 39,437-byte public entry, issued
initial roots, successful comparisons and selected stage headers to
the response, including the committed gate row and fork. It charges
one more tree with 65,535 commands, 8,322,938 input bytes, 4,194,240
answer bytes and 131,070 padded input blocks. The row transform has
245,760 differences and at most 1,114,112 butterfly slots. The fork
uses seven commands, four starts and 192 answer bytes. Its input is
twice the finished parent length plus 1,988 bytes, at most 236,936.
The 1,716-byte child grows by a 125-byte multiplicity frame and a
1,342-byte scalar step.

`registeredLinear` derives the claims for this same selected job from
the two guarded comparisons. The initial multiplicity commitments
supply the rows. The registration's pointer bounds and successful
draws justify the diagonal identities. The theorem covers the
extracted linear sampler on both success and bounded failure.

Let t be the total number of eight-byte trials in the comparison
and stage tapes (2,264 to 5,094) and k the trials for a successful
linear draw (4 to 9). `ClaimCharge` bounds cumulative oracle traffic
through this step, including the original trees and tapes.

| Quantity | Successful draw |
| --- | ---: |
| Commands | 329,397 + t + k |
| Answer bytes | 21,008,064 + 8(t + k) |
| Logical input bytes | at most 136,876,397 + 8(t + k) |
| Padded input blocks | at most 1,357,601 |

The caps of 334,500 commands and 21,048,888 answer bytes also hold
when the linear draw exhausts its budget. These are logical charges
before prefix reuse. The Rust ownership code in `gate/registered.rs`
is pinned separately from the extracted operations. The full-size
job test recomputes both claims and independently replays all 3,183
child bytes, the sampled coefficient and its trial count.

#### Computing the gate column without a dense ledger

`Installed::begin_gate` also computes the masked gate evaluation
`y` and retains its sparse column for the cross openings. The generic
`fold::gate_claim` remains available for row-by-row inputs. The
registered path skips equations with empty gate terms and preserves
their positions in the powers of the linear challenge z. It never
allocates the 4,194,304 equation rows to compute this column.

The two branches start at gate indices 0 and 1,170 and equation
indices 0 and 262,144. For top slot i, let p be z raised to the
branch's equation offset plus 3i + 1. The three equations weight
the third product by p, the fourth by pz, and the fifth minus the
first two by pz². The switching branch reaches its first power by
18 squarings and one multiplication by z.

Only the second equation of each inner layer reads gate products.
For its absolute zero-based equation index E, slot i starts with
z^(E+1) times the layer equality value times alpha^(2i). Its first
two products use that coefficient and its third also includes
alpha. The first equality point is the first fold challenge. Later
points prepend the preceding layer's mu to its rho vector.

`WhirNativeFractionLedger.columnEq` proves the column identity on
arbitrary gate memory. The proof accounts for the empty gate terms
of the public rows and the terminal lift masks. The balance block
at word 6,976 contributes four terms. Rotation contributes 4,680
and switching 1,820. `ledgerClaimExact` checks the extracted writes,
the 6,504-term affine scan (26,016 base-word multiply-adds), and
the canonical result including the blind at word 32,276. The job
test compares every coefficient and the evaluation to a separate
calculation using absolute indices at zero, one and the sampled z.

This covers the gate-dependent part of the equation ledger. The
auxiliary column for the cross openings is a separate calculation.

#### Eleven rounds and the root fold

Call `GateStart::prove` with a reusable `fold::GateTable`. It consumes
the start state and runs the same `Rounds::run` used by `gate::prove`.
The table remains private scratch. A successful `GateProof` holds the
installed job, the two short columns and claims, the linear challenge,
the sparse gate column, the proof fields and terminal equality weights.
The final root challenge and its receipt belong to this same job.
A failed draw or a zero masking scalar consumes the start state.

`registeredGate` extends `registeredLinear` to this point.
`SenderGate.success` carries the generator run and the gate verifier
prefix with the same returned values and observation log. It retains
the exact eleven challenge points on each side of the masking scalar,
the nonzero scalar itself, the decoded proof and all 2,048 weights for
the terminal point. The proof checks the extracted scalar, product,
round and fold functions. The driver that moves buffers between them
remains source-pinned. In particular this theorem ends before the
twelve cross openings.

| Child boundary | Bytes |
| --- | ---: |
| After the linear challenge | 3,183 |
| After the gate claim and eleven initial draws | 18,107 |
| After the masking scalar | 19,461 |
| After eleven cubics and their draws | 36,093 |
| After the four terminal values | 36,269 |
| After the root folding challenge | 37,623 |

Let t count the comparison and stage trials and D count all 25 child
draws' eight-byte trials, including rejections. On success D is
between 100 and 225. The child alone uses D + 75 commands, 50 stream
starts, 496,884 + 8D logical input bytes and 1,600 + 8D answer bytes.
`GateCharge` covers the cumulative work from the initial commitments.

| Quantity | Successful root draw |
| --- | ---: |
| Commands | 329,469 + t + D |
| Answer bytes | 21,009,600 + 8(t + D) |
| Logical input bytes | at most 137,370,184 + 8(t + D) |
| Padded input blocks | at most 1,361,308 |

The cumulative caps of 334,788 commands and 21,052,152 answer bytes
also hold on bounded failure. These counts describe logical oracle
traffic. They exclude allocator and scheduling costs. The full-size
test replays every child draw and independently evaluates each cubic,
the terminal checks and the equality table.

#### Compact public PBS contribution

`GateProof::pbs_coefficient` uses the saved linear challenge and the
installed ciphertext pair. All 2,983,641 public PBS equations contribute
to a single four-word block at auxiliary offset zero. The public digits
are literals. Each masked state uses the same negative pad. The two
mask slots have absolute indices 203 and 262,330, so the first PBS
row has index 262,331 and weight z^262332. The slot calculation counts
a repeated source's alias check in place of its lift checks.

Write S(k) for the sum of z^i over 0 ≤ i < k, and w for z^1024.
The initial public accumulator contributes
−(1 + w) w² S(1024). At each subsequent rotation the masks cancel
except at the negated outputs. For a shift e below 1,024, set U(e)
to S(e). For the other shifts use S(1024) − S(e − 1024).

1. Start with S(1024) − z^1752 for the final equations.
2. Visit controls 727 down to 1. Replace the running value A by
   2(1 + w) U(e) + z^4096 A.
3. Add the initial contribution to z^4096 A and multiply by z^262332.

The loop builds a 1,025-entry table and performs 727 updates after
deriving 728 shifts. The two binary powers take 11 and 19 iterations.
There is no division by z or z − 1. The release tests compare with
a direct scan at zero, one, an extension field value and the actual
job challenge. They cover both edges of the sign change and modular
rounding in the public input.

`senderPbs` ties the extracted shift calculation and coefficient loops
to the chosen registered circuit. `PbsAnswer.rows` gives the public
PBS slice for every auxiliary memory, including nonzero pads. This
covers one component of the auxiliary column. The owner method is
checked by its source digest. Allocation, scheduling and the machine
code remain outside the loop proof.

#### Auxiliary terms of the comparison equations

`GateProof::comparison_column` consumes the saved challenges from the
two comparison branches. It emits the coefficients for a negative pad
on every product and a positive pad for the top denominator. Each
layer uses the previous fold point for its parent, and the equality
evaluation for its children. The two endpoints use the same row
powers of alpha, so one pass emits both. Each mask coefficient combines
its start and end weights before expanding into four basis coordinates.

| Branch | Top blocks | Parent and child blocks | Mask blocks | Words |
| --- | ---: | ---: | ---: | ---: |
| Rotation | 108 | 2,520 | 650 | 13,112 |
| Switching | 78 | 910 | 175 | 4,652 |

`senderAux` uses precisely the registered package selected by the
successful branch run. Its `AuxAnswer.ledger` splits the full
auxiliary linear form into this sparse column, the compact PBS block,
the two multiplicity equations, and the terminal, lift and final mask
checks. The identity holds on any auxiliary memory. The stage checker
filters zero terms before insertion. The proof shows that filtering
preserves evaluation and that every write lands at an empty position.

`AuxTrace` keeps a path for each of the 30 layer transitions. This
includes 490 paired row iterations, 265 iterations writing triples of
mask coefficients, and each equality-product loop where present.
`AuxWork` also records the top iterations, the 18 squarings for the
gap before switching and all 17,764 writes. The full-size Rust test
sums the emitted terms by index and compares every usable coordinate
with a separate computation from the endpoint equations. It checks
four challenges including zero and one. These counts apply to logical
loop iterations and writes, excluding allocation and scheduling.

#### Source identities and multiplicity terms

`kernel::root_layout` scans each bank in registration order and
returns the first index having each digest. A repeated digest adds
four alias equations. `SourceLayout` proves the first-match result,
the row count and the search lengths for arbitrary digest patterns.
`SourcePair` bounds the two banks by 153 and 300 digest comparisons.
The recorded job retains both maps.

`GateProof::multiplicity_column` uses those counts to select the powers
at exponents `131 + left_alias` and `262230 + right_alias`.
`MultiWork` checks exactly 8 and 19 exponentiation steps. The group
indices come from Lean’s registration order. Each side builds five
successive powers of its delta times the negated equation weight.
It emits one four-lane block per slot, then reuses the original
1534 or 255 short weights and emits a final four-lane block.
The two sides write 1610 and 311 words.

`senderMulti` specializes these checks to the same branch executions
as `senderAux`. `MultiAnswer.ledger` holds at every linear challenge
and every auxiliary memory. Its remaining terms are the terminal,
lift and stage mask equations. The two Rust helpers that pass
the registered inputs and retain these outputs are source-guarded.
The arithmetic and the loops run through extraction.

#### Terminal coefficients at the registered source indices

`GateProof::terminal_column` starts at the powers 95 and 262204.
It compares each repeated source to its first occurrence, emitting
two opposite scalar coefficients per lane and advancing the power
four times. `AliasPath` accounts for one outer visit per source and
one inner visit per alias equation. The outputs of both loops are
the starting powers for the remaining terminal checks.

The final layer contributes four masked child blocks per slot.
The numerator's prefix and each denominator's additive challenge are
constant in the auxiliary memory. The denominator also contributes
the source blocks from the requested tuple or affine column.
`TermWork` counts 424 rotation and 356 switching words after the
aliases. It checks the final challenge reads, all four-word writes
and the absolute equation positions.

`senderTerm` derives the two source schemas from the installed
package. Replacing each masked bank value preserves the coefficient
on its pad. `TermAnswer.ledger` holds for arbitrary linear draws and
auxiliary memory. The lift equations and the two final stage mask
checks remain in `stageRest`.

#### Stage masks in the opening column

`GateProof::stage_mask_column` borrows the stage draws retained in the
registered record. The first 188 and 27 words of the two banks contain
gamma, beta, and the row challenges. The two remaining draws in each bank
stay in the transcript. Each bank contributes a four-lane pad, then four
geometric weights for each row. The stage equation powers are 204 and
262331, including the initial constant position. The implementation writes
852 indexed extension elements without scanning the equation space.

`WhirNativeFractionMaskTraceAt.issuedTraces` connects the recorded run to
the traces of the selected package after the collector changes the
queries and installs the challenge readers. `registeredGate` carries both
stage results and their common reply tape. `senderMask` uses those results
to extend the auxiliary column identity for every memory and challenge.
It leaves the representative lift equations as a separate summand.
`MaskWork` records the two power paths (8 and 19 steps), the 186 and 25
weight reads and row iterations, and both pad writes. The four direct
pushes in each row are checked individually. These are source operation
counts. They do not measure CPU cycles.

#### Representative lifts in the opening column

`GateProof::lift_column` reuses the two root layouts and the last
rotation layer. For challenges `x = rho[17]` and `y = rho[18]`, the
eight addresses of each rotation source have the form
`[a,b,c,0,a,b,c,0]`. Their fold has three coefficients
`(1-x)(1-y)`, `x(1-y)` and `(1-x)y`. The kernel computes the three
quartic multiplication matrices once. It applies their transposes to
the four successive equation weights for each retained source.
Switching needs a single four-lane copy. Each bank also subtracts the
four lanes of the source at the terminal.

`WhirNativeFractionLiftRank` relates the ordinal in the representative
set to the count of earlier fixed points. The proofs carry this order
through the selected job, address computation and final-layer reads.
`LiftWork` covers the two power loops (8 and 19 steps) and the scans of
18 and 25 roots. For `u` and `v` alias rows in the two banks, the
number of emitted terms is exactly `488 - 4*u - 2*v`. Each repeated
rotation root contributes four alias rows, and so does each repeated
switching root. The full-size Rust test compares the result with direct
eight-address folds of every basis vector under several root layouts.

`senderLift` completes the auxiliary ledger identity for every memory
and linear challenge. It covers comparisons, the public PBS rows,
multiplicities, terminal checks, stage masks and representative lifts.
The final balancing block belongs to the opening column.

#### Assembling the first two opening columns

`GateProof::auxiliary_column` keeps the comparison allocation, adds the
public PBS coefficient at zero and appends multiplicity, terminal, mask
and lift entries. Four negative basis terms at word 6976 balance the
last gate. This offset follows from the installed gate at index 1744.
The resulting count is `21813 - 2*u`, where `u` counts rotation alias
rows. The switching contributions to terminal and lift lengths cancel.
The comparison allocation reserves the maximum once.

`FullAux` verifies this assembly and the count. `FirstAux` and
`FirstGate` identify the functions computed by the sparse columns for
all memories. The gate column has 6504 terms. In
`WhirNativeFractionFoldAgree`, evaluating on the unit memories recovers
the sum of the coefficients at each index, including repeated indices.
Consequently the compact columns can replace the first columns of
the registered matrix while preserving both installed blind blocks.

#### Registered matrix opening through beta

`GateProof::open` takes two reusable 32768-element scratch columns.
It borrows the four installed rows and the short vectors. The result
keeps those columns attached to the installed job. The prover folds the
six auxiliary columns and two gate columns in ascending powers of the
root challenge. The twelve off-diagonal products occur in row order,
skipping the diagonal. Their vector length is part of the hashed frame.
The draw after that frame uses the online registration domain and
nine trials of fuel. The child transcript then contains 39406 bytes.

`registeredOpen` packages the prefix, generated messages and charges
in `OpenEvidence`. `SixPaths` counts 1745 gates, 13000 factor terms,
6980 mask entries, 2048 product blocks, two four-term pads and eleven
mask iterations. The terminal equality table is reused. `CompactFolds`
counts `42065 - 2*u` auxiliary terms and 14696 gate terms, where `u`
is the rotation alias row count. `MatrixWork` gives three dot products
per column in addition to the two earlier diagonal claims.

From the standalone roots through the beta draw, `OpenCharge` bounds
both successful and exhausted executions by 334800 commands and 21052288
output bytes. On success let `n` be the comparison and stage trial
count and `t` the trial count from the linear draw through beta.
The latter is in 104 through 234 inclusive. Total commands are
`329472 + n + t`, output bytes are `21009664 + 8*(n+t)`, logical
input bytes are at most `137409503 + 8*(n+t)`, and the padded rate
block bound is 1361601. These counts apply to the successful recorded
prefix and the subsequent gate and opening calls. They exclude private
sampling, registration and the rest of WHIR.

The full-size Rust test independently multiplies the four rows and
columns, checks both earlier short claims and reproduces the beta draw
from the framed cross terms. The script checks the outer Rust call
sequence by source digest and extracts the arithmetic and transcript
kernels. Lean models the enclosing Rust control flow and buffer choices.

#### Combine the opening vectors in place

`Opened::batch` consumes the four columns after beta has been drawn.
It replaces the first column with the sum of the columns weighted by
1, beta, beta squared and beta cubed. For the two short columns it
visits the histogram prefix, its four pad coordinates and the independent
blind block. No dense expansion of those columns is needed. The same
pass reads stream 8 of the installed coins and accumulates the quartic
inner product of the mask with the combined vector. It leaves the
fourth buffer available as scratch.

`registeredBatch` takes a successful `OpenEvidence` into `BatchReceipt`.
Its two runs retain the root and beta observations in order.
`batchFrame` identifies the resulting cells with `WhirInstanceFrame.weights`
and the encoded inner product with `WhirHonestInitial.maskClaim`.
`BatchCharge` proves the loop and its short-column branches. The count
of 67343 quartic multiply-adds includes two powers, 32768 fourth-column
terms, 32768 mask terms and 1805 short-column terms. This step adds no
public transcript queries.

The full-size test independently computes the complete vector and
inner product using field operations. It also checks that the output
still uses the original auxiliary buffer. The arithmetic loop is
extracted. The Rust wrapper that transfers the two borrows is checked
by source digest.

#### Commit the quartic mask

`Batched::commit_mask` reads the four strided lanes of stream 8. Each
lane uses the same depth-15 transform as a standalone base row. The
four transforms run independently. Leaf i stores four evaluations
of each lane, with lane index first. A single path authenticates all
16 words. The leaf prefix contains WHG1 and the 64-byte context. It
omits the round number. The online slot and salt come from the same
installed registration as the gate fork.

`WhirNativeFractionMaskTransform.project` proves that lane projection
commutes with evaluation at all base-field points. `maskCellsExact`
specializes this to every point of the bit-reversed domain.
`maskFrameExact` checks the extracted header and 18 little-endian
words, including the leaf index and width. `maskTreeExact` identifies
the root with `WhirHonestBase.maskRoot`. The four transforms cost at
most 4456448 butterfly slots and 983040 coefficient differences.
`MaskCommitment` accounts for 65535 hashes, 11337594 payload bytes,
4194240 output bytes and 131070 padded rate blocks. Including the
online headers gives 14090064 input bytes.

`registeredMask` joins the tree to the successful beta state and the
original stream. For T = n + t trials through beta, `PrefixPrice`
gives 395007 + T commands, 25203904 + 8T received bytes, at most
148747097 + 8T payload bytes and at most 1492671 padded blocks. These
are logical costs, with the tree charged separately from the scalar
transcript. The Rust driver computes the tree after beta. Lean's
selector can compute the same tree before the draws in the shared
world.

A reference script computes WHB1 and WHG1 directly from sparse
polynomials over the registered domain. The Rust tests compare both
roots, reconstruct paths and evaluate a sampled mask directly at 12
points. The transform adapter and parallel assembly remain reviewed
source boundaries.

#### Bind the shared instance and sample eta

`Opened::batch` computes the auxiliary diagonal before overwriting
its column. The two lookup claims and the gate terminal supply the
other diagonals. This uses one new full dot product, one quartic
multiply-add for the gate and twelve for the four Horner evaluations.
`Committed::sample_eta` uses the finished gate root and the other
three installed roots in order. Each descriptor has slot zero and
count one, even when roots coincide. The 721-byte instance payload
binds these descriptors and all four claims. The mask root and its
claim follow in a separate frame. The input grows from 39406 bytes
to 40314 before the draw and to 41668 after a successful draw.

`senderEta` takes the mask receipt and validity of the installed
assignment. `SharedEvidence` links the extracted arithmetic, framing
and bounded draw to `WhirHonestMasked.generate`. On success,
`EtaPath` gives the same result and observation list for
`WhirForkVerifier.verify`. Exhaustion gives a failed generator run
with the observations actually made. The wrapper that preserves
ownership of the matrix and commitments is checked by source digest.

For T total scalar trials through eta, `SharedPrice` gives 395010 + T
commands and 25203968 + 8T received bytes on success. Payload input
is at most 148788673 + 8T bytes and the padded rate block bound is
1492979. The gate through eta contributes 108 to 243 trials to T.
Counting exhaustion as well, the command and received byte bounds
are 400347 and 25246664. These are logical oracle costs through eta.
The full-size Rust test recomputes the four dot products, rebuilds
both frames and replays the draw independently.

#### Derive validity from issuance

`registeredEta` starts at the same public frame, guard and selected
stage hypotheses as `registeredOpen`. There is no extra assumption
that the compiled circuit is valid. `senderValid` derives validity,
the lookup identities and clean placement. The proof recovers the
actual commitment record at the selected root, transports the
guarded result to the configured recipe and recovers the sampler
execution from the two retained stage outputs. This argument is
pointwise in the oracle world. The successful sampler premises are
still required here.

An early failure through beta gives `EtaStop`, with the same failing
prefix and observation list as the masked program. The remaining
branch supplies a mask commitment and `SharedEvidence`, which also
covers failure at eta. These statements do not assume that the
bounded scalar sampler always succeeds.

#### Mix the five committed sources

`Shared::mix` reuses the gate buffer for the polynomial and retains
the beta-weighted vector in the auxiliary buffer. The four base rows
have coefficients 1, eta, eta squared and eta cubed. The fourth
power multiplies the private mask. Per coefficient, three scaled
base-field additions use twelve lane multiply-adds. Only the mask
uses a quartic multiply-add. The loop therefore uses 393216 lane
multiply-adds and 32768 quartic multiply-adds. Three more quartic
products generate the powers and four evaluate the claimed inner
product. No further public input is absorbed at this step.

`registeredMix` takes the successful eta receipt into
`WhirHonestProver.start`. `MixEvidence` includes the compiled PBS
statement, both prefix executions, the initial WHIR state invariant
and the commitment and opening conditions of `WhirHonestReplay.Bound`.
`MixWork` records 32768 iterations of the extracted in-place loop.
`SumInputs` records both active prefixes, the claim, transcript and
trial count. The full-size Rust test compares every coefficient to
a five-term field calculation and the accumulated dot product to
the initial claim. The ownership transfer remains source-checked.

#### Fold two variables before the first extension commitment

`Mixed::first_fold` consumes the two live tables. It sends the
constant and quadratic coefficients and recovers the linear term
as the current claim minus twice the constant and minus the
quadratic coefficient. `registeredFirstFold` proves this message is
the honest quadratic, assuming the successful eta receipt and
the same issuance, guard and sampler premises as `registeredMix`.
On success, the two polynomials, points, final claim, transcript
and two 8192-entry prefixes agree with the WHIR state. Each point
is drawn after the corresponding polynomial has been absorbed.
The test uses a separate three-coefficient expansion.

`QuadReceipt` gives the generator, verifier and direct writer
executions. Both interactive runs have the same observations.
`QuadRun` also covers exhaustion at any variable. `QuadLedger`
records the executed loops and 98308 quartic products on success,
including four Horner products. On exhaustion the count stops
before folding the failing variable. The outer two-variable
schedule and ownership of the buffers are checked at source level.

With T scalar trials through these folds, the successful prefix
uses 395016 + T commands and 25204096 + 8T output bytes. Input
is at most 148876276 + 8T bytes, with at most 1493629 padded rate
blocks. The trial count in this fork lies between 116 and 261.
Including exhaustion, there are at most 400371 commands and
25246936 output bytes.

#### Commit the folded coefficients

`FirstFold::commit` commits the active 8192 coefficients to the
first WHE1 tree. The four Goldilocks transforms run independently.
Each leaf contains eight quartic values in the registered order.
The prover keeps the leaves and levels for opening. The test
rebuilds the root and checks selected values by direct evaluation.

`registeredFirstRoot` connects this tree to the successful first
fold. `QuadReceipt.commit1`, `commit2` and `commit3` cover the three
shapes. The arithmetic proofs use the same transform interface as
the mask tree. Parallel scheduling, allocation, the digest backend
and the Rust wrapper that assembles each leaf remain review points.

| WHE1 round | Coefficients | Leaves × width | Hash calls | Input bytes | Output bytes | Rate blocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8192 | 8192 × 8 | 16383 | 4439930 | 1048512 | 49150 |
| 2 | 1024 | 4096 × 8 | 8191 | 2219898 | 524224 | 24574 |
| 3 | 128 | 8192 × 2 | 16383 | 2473850 | 1048512 | 32766 |

Input bytes exclude the 42-byte domain per invocation. Rate blocks
include the domain, padding and output. Through the first tree,
the successful prefix uses 411399 + T commands and 26252608 + 8T
output bytes with the same trial count T as at the end of the fold.

#### Evaluate the first folded row

`FirstRoot::evaluate` absorbs the first WHE1 root before drawing
the out-of-domain point. `registeredPoint` checks the resulting
draw, evaluation, state and transcript from the successful fold
and commitment receipts. The evaluation uses the Boolean basis
at successive squares of the point. `OodSteps` covers the 8191
line interpolations and 12 challenge squarings. The active 8192
coefficients stay intact. All temporary writes use the inactive
region starting at offset 8192. The test checks the value by an
independent basis dot product and checks the two buffer addresses.

`PointPath` also handles scalar retry exhaustion. On success
the prefix through the evaluation has 46123 transcript bytes.
With T total scalar trials it uses 411402 + T commands,
26252672 + 8T output bytes, at most 153362182 + 8T input
bytes and at most 1543120 padded rate blocks. The trial count
in the current fork lies between 120 and 270. The inclusive
bounds, covering exhaustion, are 416766 commands and 26295584
output bytes.

#### Bounded nonce search after the evaluation

`FirstEvaluation::mine` requests 32 bytes from the registered
transcript and scans the 267 batches of 2^18 candidates in order.
The seed request and answer bring the transcript to 46229 bytes.
The nonce tests are independent queries against the same online
domain and leave this transcript alone. `registeredMine` covers
the seed request, the extracted search and the successful nonce
test used by the verifier. The byte oracle and hash interface
must implement the specified shared world.

For n tests and T total scalar trials the prefix costs
411404 + n + T commands and 26252704 + 64n + 8T output bytes,
at most 153408346 + 51n + 8T input bytes and at most
1543460 + n padded rate blocks. `PowRun.outcome` identifies
n with nonce + 1 on success. The test recomputes each hash
from the domain, label, seed and little-endian candidate.

If all 69992448 tests fail, the native prover returns no proof.
Lean's total winner function defaults to zero in that case.
The exhaustion theorem shows that the good-mining event fails,
so this default is never needed in the correspondence on that
event. Exhaustion is included in the work bounds.

#### Nonce commitment, ordered cosets and the first shift challenge

`FirstNonce::draw` binds the standard bincode nonce and draws 848
bytes in one response. Each consecutive little-endian word selects
a location by its low 15 bits. Keep all 106 entries in draw order,
including repeats. Only the later Merkle traversal removes duplicates.
The gamma request follows the query answer on the same transcript.

`registeredReply` checks the extracted encoders, draw and mask loop
through gamma, including trial exhaustion. `firstStageMatch` relates
success to the honest generator and verifier exchange. With m nonce
tests, T total scalar trials and an ell-byte nonce, success uses
411409 + m + T commands, 26253616 + 64m + 8T output bytes, at most
153503102 + 51m + 2ell + 8T input bytes and at most 1544166 + m
padded rate blocks. The fork now has 48529 + ell bytes and has used
124 to 279 field trials. The command and output caps through this
step are 70409230 and 4505813272.

#### Answering ordered queries from the next codeword

The new commitment already contains each value needed by the
following shift. In the registered bit-reversed ordering, the
smaller domain occupies an initial segment of the larger one.
`FirstReply::response` uses the ordered location as a flat cell
index and reads the retained quartic value. A point calculation
takes 32 base-field squarings and at most b further base-field
products for a b-bit location.

`registeredResponses` uses the proved domain inclusion, the WHE1
retained symbols and the exact fold to identify these reads with
the honest prover's sampled responses. The release tests check
all 45056 possible locations across the three domains, compare
samples with direct evaluations and check out-of-range reads.

#### In-place WHIR weight updates

`FirstReply::shift` and the subsequent exchanges use the inactive
part of the weights buffer for temporary powers. They add the OOD
evaluation first and then each ordered response with a fresh power
of gamma. The same powers update the running claim. A regression
test keeps three identical positions and checks all three powers.

`openingShiftExact` and `performShift` connect the extracted loops
to the honest update. The following counts cover the shifts alone.
Each scale multiplies four base-field lanes.

| Remaining cells | Quartic products | Scales | Differences | Additions | Reads | Domain squares | Other domain products at most |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8192 | 9688 | 868246 | 876437 | 876544 | 106 | 3392 | 1590 |
| 1024 | 1891 | 79794 | 80817 | 80896 | 78 | 2496 | 1014 |
| 128 | 510 | 5969 | 6096 | 6144 | 47 | 1504 | 564 |

#### All three shifts on the registered fork

`FirstShift::remaining_shifts` runs the two remaining exchanges
on the same transcript and retains all three extension trees.
The successive batches use 2, 3 and 3 quadratic messages and
106, 78 and 47 ordered queries. The final 128 cells and weights
stay in the original buffers.

`runRound` covers completion, failed scalar sampling and failed
nonce search. `registeredThreeShifts` composes the successful
runs with the honest replay under the stated mining event. For
nonce widths a, b and c the fork reaches 48529 + a, 56645 + a + b
and 64513 + a + b + c bytes. The cumulative scalar trial count
through this point lies between 164 and 369. The three exchanges
after eta together use at most 210018481 oracle commands and
13441175112 bytes of oracle output. The receipt also accounts
for absorbed bytes and rate blocks. The release test independently
replays each exchange and compares the live values and weights.

#### Terminal polynomial and final queries

`ShiftedRounds::finish` folds the remaining variable with the
ninth quadratic message. The final polynomial consists of the
64 remaining quartic cells in order. Its 2113-byte payload and
2148-byte frame precede the last nonce search and the 34 ordered
13-bit queries. The transcript ends there.

`registeredPost` connects all four exchanges to the successful
honest nonce schedule under the mining event. The receipt binds
the codewords, terminal response, nonces and cost to one run.
The cursor ends at 68636 bytes plus the four encoded nonce widths,
at most 68672 bytes, after 168 to 378 scalar trials since the fork.
From eta through the final queries, the caps are 280010945 oracle
commands and 17920692224 bytes of oracle output. They include the
worst permitted search lengths. The release test checks the folded
polynomial and independently reproduces the terminal frame, nonce,
query list and cursor.

#### Eight openings from the retained trees

`FinalRound::openings` sorts and deduplicates four query lists.
The four row commitments and the mask share the first schedule.
For each level the prover visits indices in increasing order,
pairs queried siblings and fetches only the missing siblings.
It reads the existing tree levels directly.

`openingOrder` and `nodesExact` connect these schedules and
reads to the honest openings, including the ordering of path
hashes. For t queries the insertion loops have at most t(t−1)/2
continuing steps plus t terminal steps. The four schedules visit
at most 975, 595, 345 and 301 parents. Their respective bounds
on missing nodes are 870, 518, 299 and 268 per tree, or 5435
hashes across the eight openings. Tests cover all subsets of an
eight-leaf tree and reconstruct every root in a full-size run.

#### Registered prover output

After registration, `Service::proving_input(index).evaluate()`
prepares the trace. Calling `prove` on it with a cryptographic
random source produces an optional registered request. The
result contains the output claim and the fixed-profile
`body::Fields`. The final assembly moves the retained public
frames into the prefix. The proof includes the terminal polynomial
and all eight openings. The release test compares the emitted
fields with an independent assembly of the transcript and checks
a fresh run through the service.

`registeredProof` connects the translated final stages to
`WhirHonestChain.build` on a successful mining run with the
stated backend and input hypotheses. `WrittenPost.unique` fixes
the decoded proof. The prefix and body represent the fields
projection of a Lean request. The registered case, auxiliary
memory and table proofs in the full request require separate
correspondence.

#### One run from commitments to submission

`registeredSubmission` builds a receipt for the exact fields
of a successful Lean submission. `publicSubmission` also obtains
the public frames from the registered inputs. The receipt carries
the selected stages, batch, fork, mixing, shifts and openings in
order. Its hypotheses include the matching public key and frames,
the registered stream and oracle specifications, a successful
lookup, and the mining event.

`sentCharge` counts work from the first four commitments through
the final query list. Let m count nonce tests, including winners,
and T count scalar trials. Here m is at most 279969792, and T
lies between 2432 and 5472.

| Quantity | Formula or upper bound | Maximum |
| --- | --- | --- |
| Oracle commands | 436028 + m + T | 280411292 |
| Oracle output bytes | 27828424 + 64m + 8T | 17945938888 |
| Oracle input bytes | ≤ 159204637 + 51m + 8T | 14437707805 |
| Rate blocks | ≤ 1608959 + m | 281578751 |

These counts exclude registration, PBS evaluation, sampling
random pads, side proofs and local memory or arithmetic costs.

#### Exact packet and size in the registered game

`registeredProver` takes the very request returned by
`WhirConcreteV13Protocol.prove` for a valid registration.
`ExactRequest` pairs its extracted fields with the PBS output
claim, restores the same typed request, and checks the Lean
verifier through the extracted stream interpreter. The remaining
allowance plus the charge equals 110580000000000 commands.
The interpreter here consumes the model's verification program.
A native verifier must also construct the checks for that program.

`PayloadCost` bounds the fields encoding at 100140 to 532009
bytes, excluding the output and other typed inputs. At most
409184 bytes are variable opening data. The correspondence
requires the stated public, backend and frame hypotheses and
`ProverReady`. For a fixed valid setup, pair, pads and tape family,
`proverReadyBound` bounds failure of this last event by 2⁻¹²⁸
over the online oracle. The estimate is for a fixed instance.
Adaptive selection needs the separate game accounting.

#### Verifying the Merkle paths

`whir_tree` walks strictly increasing in-range leaf positions,
taking missing children from the supplied path. It hashes a
level only after all its pairs are available. A short path
can stop verification before the next level. Extra nodes and
a different root both fail the terminal check.

`checkTree` relates the translated loop to
`WhirProofProgram.tree` under the online oracle specification
and a valid nonempty position list at depth up to 31. The proof
allows arbitrary digests and sibling lists. The receipt tracks
each level and counts its parent hashes, each with a 134-byte
message before domain separation. Tests cover all 255 nonempty
subsets of eight leaves, including missing and trailing nodes.

#### Verifying base and extension leaves

`checkBase` covers the four singleton commitments and the mask
under the prepared four-path table. `baseShort` covers rejection
of a different path count. The four row lengths are checked before
any cost is incurred for hashes. The verifier reaches the mask
length check only after four successful paths. `checkExtension`
handles all three extension openings using their actual WHE1
round tags and block widths.

The theorems allow arbitrary submitted blocks, roots and paths.
They use the sorted query positions and charge only visited
hashes, with equality to the full charge on success. The release
test checks every root in a registered proof, changes blocks and
path lengths, and checks separation of the extension rounds.

#### Opening traffic and verifier challenges

For the four registered query schedules,
`WhirNativeFractionAuthTraffic.traffic` bounds the total cost
of the eight opening checks. Even if every check is reached,
the bounds are 6805 hashes, 949608 input bytes before online
domain separation, 435520 output bytes and 13860 padded SHAKE
rate blocks. Early rejection can reduce these costs.

`whir_draw` checks the submitted nonce once, including when the
nonce is outside the honest search range. Failure stops after the
two seed commands and one hash. A passing nonce also triggers two
commands for positions. `alignedExchange` checks the complete
point, evaluation frame, nonce, positions and gamma in one shift
exchange. For n prior bytes and m raw position bytes, the ceilings
are 29 oracle commands, 4n + 7757 + m input bytes and 368 + m
output bytes. The padded traffic bound is 4n + 8910 + 2m bytes.
Positions retain multiplicity and order for the shift. Only the
tree reads use the sorted unique list.

The release test independently replays the three exchanges and
last draw and checks all resulting positions and transcripts.
A scripted oracle tests both branches at the largest wire nonce.

#### Submitted sumcheck polynomials

`alignedChecks` relates `whir_checks` to
`WhirProofLoop.execute` at the registered retry limit. Every
submitted quadratic is tested at 0 and 1 before sampling its
challenge. The Rust field operations reduce coefficients for
arithmetic. They preserve all four original limbs for framing.
Even two encodings of the same value can lead to different
oracle inputs.

For up to three checks in any of the four rounds the proof
covers rejection, bounded retries and success. On success it
identifies all challenge words, the next claim and the full
transcript, with 1479 bytes added per polynomial. `checksCap`
bounds calls, input, output and padded traffic on either branch.

#### Registered round verifier

`whir_first` and `whir_later` bind the incoming scalar claim,
quadratics, next root, out-of-domain evaluation, nonce, positions
and gamma to the authenticated openings. `alignedFirst` assumes
a prepared table and four base paths. `alignedLater` uses the
preceding commitment and registered width and mask. Both
correspond to `WhirProofLoop.roundProgram`, including failed
checks. A response carries the original positions for the shift
and a sorted distinct list for reading the opened leaves.

`shiftCharges` adds the three round budgets at transcript lengths
41668, 48538 and 56663. Together these allow at most 6653
oracle commands, 1984505 input bytes before domain separation,
418120 output bytes and 2882938 padded bytes. The bounds cover
the three exchanges and their Merkle checks. They exclude
earlier batching and the terminal round. The allowance for
padded traffic is a bound on 136 times the block count.

#### Terminal verification and arithmetic

`alignedFinish64` checks the Rust result of `whir_finish` against
`WhirProofRounds.finish` on the same transcript, third root,
terminal message, challenge, remaining weights and claim. This
includes binding all 64 submitted coefficients, testing the
nonce, authenticating WHE1 pairs, comparing at every distinct
position and enforcing the weighted sum. The weights must
represent the supplied Lean function on indices 0 through 63.
This lemma does not reconstruct the weights itself.

The base-field reciprocal uses the same shrinking and bit
reversal as the forward point. `inverseWork` proves the result
using the checked reciprocal of the top generator. The point
test permits arbitrary submitted limbs. Each evaluation takes
63 two-input folds and five base-field squarings. The loop
examines at most 34 positions, including a failing test.
The final dot product uses 64 multiply-adds.

Including the preceding terminal quadratic, `terminalTotals`
bounds the last stage by 352 oracle commands. Adding the three
earlier stages gives `continuationTotals` with 7005 commands,
2233178 input bytes before domain separation, 440064 reply
bytes and 3177754 padded bytes. These are logical allowances
at the registered stage sizes. They exclude pre-WHIR work
and the prover's nonce search.

#### Folding the authenticated responses

`firstResponse` reconstructs each queried block from four raw
rows and one lane-major mask. `oneFold` lets the implementation
combine them first and evaluate one fold. The verifier shares
the four powers of eta across all base blocks. `laterResponse`
decodes the eight extension symbols at a requested position.
Both accept arbitrary submitted u64 words, including values at
least as large as the field modulus. `Aligned.opened`,
`readBaseLengths` and `readExtLength` recover the necessary
length checks from successful round verification.

`foldBlock` follows the executable in-place array updates. It
charges three pair evaluations in two layers per base block and
seven in three layers per extension block, with inverse domain
points computed by the same powering routine as the prover.
The release test compares the resulting values at all 106, 78
and 47 drawn positions with polynomial evaluations from the
prover's coefficients.

#### Shifting the running claim

The out-of-domain value has coefficient gamma. For each draw the
verifier advances the power by one and looks up its folded value by
binary search. `selectDraw` shows that every requested position
is found within seven probes. `shiftedClaim` matches the claim
in `WhirProofLoop.update` followed by `Shift.next` for arbitrary
challenge values and all orders and multiplicities. It takes a
`FoldedValues` table for the authenticated positions.

The executable loop visits every draw exactly once. Including the
three out-of-domain terms, the three calls use 465 extension-field
multiply-adds and at most 1,617 table probes. The standalone Rust
test covers each table size from 1 to 106, repeats and reversed
orders, missing identifiers and a mismatched table length.

#### Building the response table

`baseClaim` and `laterClaim` supply the full folded table and the
shifted running claim from the corresponding registered opening.
They use a `RoundRead` and the lengths obtained on a successful
round, with the registered roots of unity. `FoldReceipt` links
one visit per distinct block to the response specified by
`WhirProofLoop.startResponse` or `WhirProofLoop.responseAt`,
the in-place folding path and the ordered claim pass.

`responseTotals` bounds all three shifts at 587 folding layers
and 1,193 pair evaluations, in addition to the claim work above.
These are operation counts. The oracle traffic is separate and
appears in `continuationTotals`. The registered test now feeds
each computed claim into the following round and checks it
against the prover's independent intermediate state.

#### Compacting the initial public weights

`combinedAlphas` assembles the nine challenges in the registered
2, 3, 3, 1 order. `compactExact` performs nine in-place binds on
the initial 32,768-cell public weight vector. `CompactBill`
counts exactly 32,704 updates on this path. The active prefix
agrees with `WhirFinalWeights.compact` at every final index.
`readWeights64` copies exactly the first 64 entries, independently
of the stale contents beyond them.

The Rust test evaluates the 512-term multilinear basis against
every segment independently, then overwrites the entire inactive
tail before checking the copy.

#### Transporting a saved point

`transportPoint` proves the update of the point and its scalar
coefficient through one remaining challenge. When the point belongs
to the base field, two four-lane scales replace extension products
for the slope and square. The branch on that fact follows the
public type of the draw.

`propagateOne` charges one transport step per remaining challenge
and one dimension-six addition. The addition reuses the prover's
weight expansion for 63 cell splits, five point squarings and
64 additions. The test builds the complete weight vectors for
base and extension points and checks their explicit folds against
the small-buffer routine.

#### Deferred verifier weights

`saveVerifierReply` records the out-of-domain point, ordered
positions and gamma. `registeredSaved` identifies these with the
saved points of the Lean edge. For all three registered edges,
`continuationWeights` therefore uses the same function as
`rebuildExact`. The resulting 64 cells match both the verifier
and the sequential calculation by `WeightRebuild.agrees`.

For all 234 saved points, including the three out-of-domain
points, the deferred calculation uses 1,113 transport steps,
14,742 splits, 1,170 squarings during expansion and 14,976
additions into the active weights. Full expansion at the three
intermediate sizes would use 963,584 such additions. These
counts exclude the domain lookups, the 231 updates of powers
of gamma, the shared initial weight binds and the copy. The
registered test times both schedules on the same initial
weights, alternates their order, and compares all 64 outputs
of each run with the prover.

#### Carrying verified rounds forward

`alignedStart` and `alignedAdvance` integrate the endpoint,
challenge, opening and claim checks. The verifier only indexes
a submitted opening after authenticating it. On acceptance,
`StepRead` supplies the next transcript, the updated claim,
the exact challenges, saved points and the counts of trials
and distinct openings. The test chains all three stages using
one moved transcript buffer and the preceding output claim,
then compares them to the independent prover state.

#### Terminal verification with rebuilt weights

`alignedLast` consumes the single terminal quadratic.
`alignedClose` rebuilds the entire vector used for the final
weighted check from the original public weights and the three
verified round records. On acceptance `CloseRead` identifies
the actual distinct table sizes, and bounds each of the four
sumcheck trial counts and three exchange trial counts. The
scratch array is consumed by the verifier. Its contents on
rejection are immaterial to the verdict.

#### One continuation verifier

`whir_verify` consumes the public state after eta and a decoded
proof. Under `PreparedContinuation`, the fixed profile, oracle
interfaces and initial state equations, `alignedContinuation`
proves agreement with `WhirContinuation.program` on every branch.
`verifiedContinuation` hides the trace for the outer check.
The same 7005-command bound applies even to a rejected proof.
Rust tests exercise the serialized round trip and changes to the
claim, transcript, eta, roots, weights, stages and openings.
Validation of the earlier transcript and preparation of the table
are separate obligations.

#### Submitted gate checks

`alignedGate` connects `whir_gate` to `WhirForkExecution.gate`
for arbitrary raw quartics. The initial claim is the sum of the
first cubic at zero and one. Each subsequent sum must match the
preceding evaluation. The terminal frame goes into the transcript.
The opening matrix uses its four entries, the initial and final
claims, the nonzero masking scalar and both challenge vectors.

For an input of 3183 bytes, `gateCheckCharges` bounds all
branches by 276 oracle commands, 457912 input bytes, 3128
output bytes and 466100 padded bytes. These include the eleven
equality coordinates, the masking draw and eleven round draws.
They exclude the parent fork, linear draw and subsequent folds.

#### Detached child through beta

`alignedBatch` relates `whir_batch` to the prefix of
`WhirForkVerifier.verify` through beta. Its inputs are the
registered parent frames, finish record, two raw multiplicity
claims and the typed body. `BatchRead` preserves the gate
messages and terminal claims as well as the public challenges,
39406-byte transcript and trial bound. The helper copies twelve
cross entries in order. For a prior of at most 117143 bytes,
`beforeInstanceCharges` gives 319 oracle commands, 775011
input bytes, 3728 output bytes and 784923 padded bytes.
The caller still has to validate the public parent and derive
the multiplicity inputs.

#### Public gate diagonal

The opening matrix uses the same four row claims in both
directions. The verifier computes the first diagonal from the
six public opening expressions. `verifyEquality` uses eleven
updates for the product of coordinate agreements. The masking
scalar inverse uses the existing fixed chain. `verifyDiagonal`
and `canonicalClaimsRead` take the ledger and two factor
constants as `GateConstants` and account for the raw gate and
cross entries. No mask coefficients enter this computation.
Representation flags act on the resulting canonical claims
before transcript absorption.

#### Instance representation flags

`whir_represent_claims` restores the four-by-four flags from the
body. For a canonical limb below 4294967295 the upper encoding
adds 18446744069414584321. All other encodings retain the
canonical value. `verifyClaimsRead` checks the full field of
16 flags against `WhirClaimWords.combine`, including choices
that cannot produce an additional 64-bit representative.

#### Registered layout guard

The registered backend accepts four independent descriptors in
auxiliary, rotation, switching and gate order. It checks each
slot, width and digest against the public parent and requires
exactly four base paths. Equal digests do not merge rows.
`verifyLayout` proves the result of this check for any body.
`prepareRegistered` proves that its success supplies a table
and that Lean's preparation returns it without any oracle work.

This is the installed profile used by the registered prover.
The more general Lean checker can also represent shared trees.
The Rust backend rejects such descriptors before verification.

#### Public reconstruction of the batched weights

The verifier combines the two long public columns and the
two short lookup columns in the auxiliary buffer. It does
one pass over 32,768 cells without the prover's mask or rows.
`publicWeights` accounts for every iteration of the extracted
loop. `verifyWeightData` relates the result to
`WhirInstanceFrame.weights` for arbitrary gate and auxiliary
columns, including both sets of blind positions in each lookup
column. The full-size test compares every limb with the
separately evaluated prover batch.

#### Verifier reconstruction of the instance

`instanceRead` ties the extracted arithmetic and the raw
representation flags to the entire Lean instance, including
the roots and the mask. `alignedInstance` then proves
agreement with the end of `WhirForkVerifier.verify`, for
both exhaustion and a successful draw. Success includes
the reconstructed running claim, the exact 41,668-byte
post-state, the prepared table and at most 243 scalar trials
since linear batching.

The child fork through eta has budget 331 oracle commands,
816,659 input bytes, 3,864 output bytes and 826,927 padded
bytes. The statement still requires the three public
constants, the registered descriptor layout and the parent
replay state. The source guard pins all five arithmetic
forwards to extracted functions.

#### Complete response from a replayed parent

`whir_respond` performs the registered layout check, child fork,
cubic verifier, matrix reconstruction, eta draw, opening checks
and WHIR continuation in one call. `alignedResponse` covers
both success and rejection for arbitrary submitted body words.
It uses `WhirHonestParentReplay.respond` on the four installed
groups. A different group layout returns a rejection immediately.
On success Rust reports the child scalar trials, the round trial
counts and the three distinct-position counts.

`responseCharges` gives an upper bound of 7,336 logical commands,
3,049,837 input bytes, 443,928 output bytes and 4,004,681 padded
bytes for this suffix. The bound includes the continuation once.
It excludes earlier replay, field arithmetic, allocation and
construction of the columns.

The remaining interface here is `SuppliesColumns`. For every
successful batch a service-side builder must derive the two long
vectors and three constants for the public circuit. The two short
vectors must be the public multiplicity weights. The test uses an
independent copy of the columns to exercise the whole response,
including failure with bad weights, cross entries, masks and paths.

#### Gate constants for the response

The verifier reuses the 2,048 equality weights for both gate
factors. `factorConstants` proves a single pass over the
installed gates in index order and `factorTotal` gives the two
finite sums in the terminal rule. For 1,745 gates this costs
3,490 extension-field multiply-adds, independent of the
sparsity of the two factors.

#### Deriving long columns for arbitrary submissions

`publicColumns` uses the submitted sumcheck challenges, the
installed gates and the linear ledger to build the two long
columns. The proof covers all 2,047 equality updates, the gate
constants, and the sparse column paths including duplicates.
`sameGateParts` proves that the factor and mask terms depend
only on the evaluation point. The computation therefore applies
to arbitrary submitted cubic coefficients, independent of
honest generation. The full-size test compares both resulting
vectors with the prover and then reuses them for the response.

#### Sparse public equation constants

The registered ledger has 4,194,304 equation positions.
`constantSource` constructs a finite representation that skips
zeros and retains absolute positions. `ledgerConstantExact`
proves agreement with the weighted public constant at every
linear challenge, including zero. Consecutive positions require
one multiplication and one multiply-add. Gaps use binary
powering without dividing by the challenge. `limits` bounds
the total binary steps by the smaller of the full ledger
length and 23 times the number of retained coefficients.

Only the service can supply this list. Its contents are the
constants of the decoded circuit, independent of the linear
challenge. Submitted equation constants would require a separate
proof of their binding to that circuit.

#### Registered circuit reconstruction

`public_columns` reconstructs both long columns from the
rotation and switching comparison stages, source indices,
short multiplicity columns, ciphertext angles and gate list.
The verifier reads 188 and 27 challenge vectors from the
respective stage prefixes. No opening column comes from the
proof body. `reconstructedColumns` discharges the builder
contract from `RegisteredCircuit`, including its indexed
equation constants.

The full-size comparison checks all 65,536 output cells and
both factor constants against the prover-side calculation.
That comparison isolates the indexed constant with an empty
source. The sparse constant test covers nonempty sources.

#### Verification of generated response bodies

`alignedOpenBody` derives the builder inputs from a registered
opening and ledger, then relates every response body to the
Lean check for that parent. `generatedLayout` and
`generatedWire` link the serialized fields and registered
multiplicities to the generated wire. `checkedBody` proves
the extracted response returns a successful report for
the very fields of a successful submission. It uses the
decoded circuit's indexed constant source. The same oracle
world supplies the prover and verifier. The response charge
covers the verifier after the recorded parent.

The borrowed circuit view keeps the original branch order
and uses the registered stage prefixes. Its short columns
and indexed equations are decoder inputs. Checking an
untrusted header and reconstructing the parent are separate
from this response check.

#### Retained rows and the public constant

A service holding a valid registered auxiliary row and its
balanced gate row can evaluate the same public constant without
materializing a list of equation constants. At the linear challenge
it evaluates the two sparse columns on those rows, adds their
independent blind blocks and negates the sum.
`retainedConstantExact` proves this identity, returns the columns
unchanged and records the scan of the auxiliary terms. The gate
scan is charged by `LedgerResult`. This calculation depends on
the registered row equations and uses neither a submitted claim
nor a submitted evaluation. It is only for a decoder that already
has these valid rows.

#### A verifier with retained registered rows

`retained_columns` computes the constants and both columns in
one pass through the reconstructed sparse terms. It reuses the
terms for the folds. `retainedColumns` and `alignedRetained`
show that this builder gives the same Lean response, including
rejection, when the registered rows satisfy the circuit.
The service supplies the auxiliary row and balanced gate row.
Neither row is a wire field, and the public constant index
is never read by this builder.

#### Binding a response to retained state

`whirMatchesExact` checks the entire expected output and
recorded prefix before starting a response. It compares all
729 output words and requires equality of lengths as well as
byte equality. A proper prefix cannot select this decoder.
The comparison reads at most 729 words and 117,143 bytes
for a registered record. It makes no oracle requests.
This is a match against a specific installed job.

#### Checking a response against an installed job

`Installed::verify_response` accepts a borrowed registered
request. It first compares its output and entire prefix to
this job. It derives the short weights and claims from the
registered banks, takes the domain from the installation and
reconstructs both long columns. The result reports the
sampling counts and authenticated positions of accepted
responses. The caller cannot select an alternate arithmetic
backend or column supplier.

`registeredResponse` proves the source-level composition of
these calls agrees with the header and installed response
check on an arbitrary typed request for this job.
`checkedSubmission` obtains an accepting report for the exact
generated request. The response has at most 7,336 logical
oracle commands after replay. The proof of this bound includes
rejections. Prefix comparison and arithmetic on the four rows
make no oracle calls. They still cost computation.

This local verifier uses a valid retained job, including its
private rows. It does not allow a remote party to choose
those rows. Verification from a fresh registration packet and
public fields alone would also require reconstructing the
decoder and checking the preceding table proofs. The Rust
driver is pinned by the source check. The component calls
are extracted and their composition is modeled in Lean.

#### Optional local check before release

`RegisteredTrace::prove_checked` uses the ordinary proof
attempt and checks the resulting request against the still
installed job. No check failure yields a request.
`FinalRound::into_checked_request` exposes the same option
when stepping through the prover manually. Both preserve the
registered wire format. Ordinary `prove` moves the public
header without this extra copy or verification.

`registeredRoundTrip` connects the honest proof selected by
the registered game, the request fields and output, their
size and prover charge, the full Lean plan check and the
installed response check. `CertifiedReceipt` retains the same
job for both calls. `ResponseEvidence.emit` proves that a
successful local check returns the original output and fields.
`ResponseEvidence.valid` covers any accepted response for that
job, including equality of the output and the entire prefix.

This theorem uses the registered preparation and valid-slot
conditions, the stream and fork contracts, and the FFT and
PBS models of `registeredProver`. The Lean plan still includes
the setup and table material outside these Rust fields.
The local check is optional. It lends no private data to the
recipient and does not replace the full plan check.

#### Equivalence for linked plans

For an installed job and any candidate response,
`planEquivalence` relates the source check to the full
`WhirHonestParentChecked.accepted` predicate with that response
in the plan. The result is an equivalence. The extra local
guards require the registered output, exact recorded prefix,
and the ordered singleton layout of the four groups. The two
linear claims are supplied by the installed lookup.

The plan must have a linked prelude for every substituted
body. The proof does not require candidate nonces, messages,
or openings to have been generated by the honest sender.
`ResponseEvidence.responded` uses the 7,336-call upper bound
inside the 11,194-call allocation for this phase. In the
opposite direction `readAt` recovers a successful response
from the capped check by identifying its installed stage and
decoded public rows.

#### Installing new fields in a fixed registered plan

`linkedActual` obtains the plan's table sides and the linked
prelude from the selected registered lookup. For fixed public
inputs and private tapes, `registryReadyBound` bounds failure
of that preparation together with the honest search event by
2⁻¹²⁸ under the common oracle law. This bound applies to one
fixed preparation. It is not an adaptive lifetime bound.

`reattach` decodes a candidate into the same stored table,
banks, seed and statement. `validatesPlan` quantifies over
all candidates. The envelope and layout remain explicit.
`checkedWork` relates a pair-matching plan to the interpreter
in either outcome. `exactOnSuccess` links a successful
candidate to a typed request, its restored claim, a positive
decision and exact remaining allowance.

#### One issued request and all replacement candidates

`slotIssuedBound` fixes the registration world, selected salt,
pads and inputs and assumes a good registration packet. Over
the independent online oracle at that salt, the probability
that verifier preparation or proof issuance fails is at most
2⁻¹²⁸. The events use a single search budget. The lemma
`available` also allows a prior program selecting the roots,
cursor and vector within 2⁴⁶ units on the same history.

Given the issued request on that event, `verifyAtSlot` connects
the source driver, payload and charge to the actual registered
`prove` and `verify` functions. For every proposed output and
field record, a report exists exactly when the envelope passes
and reattaching the candidate to the recorded plan gives a
request that the registered Lean verifier accepts. The trusted
setup, frame and oracle refinements still apply. This does not
give a fresh 2⁻¹²⁸ exception allowance per adaptive submission.

#### Reusing the installed linear combination

`ledger_at` freezes the linear challenge, constant and two
sparse coefficient lists. `cachedRefines` proves that evaluation
with a successfully built ledger and its original challenge
returns exactly the same result, including changes to both
scratch columns, as evaluation with the full retained circuit.
This equality holds for arbitrary evaluation points and fold
weights. Rust also checks all four challenge words before use.
The implementation copies the short term arrays for each call.

#### Preparing a local verifier once

`Installed::into_verifier` computes the first linear challenge,
the two short columns, two claims and a sparse ledger. It
moves the output, prefix and gate descriptors and records
the finish fields and the original slot and salt. The compact
verifier drops the installed job, including its private row
buffers and trees. Keep this derived verifier local and trusted.
Its contents have no public serialization or secrecy theorem.

`freezeAny` proves equality of the entire response function,
including error paths, for every successfully constructed
verifier. `fixedBatchDraw` derives the challenge from the
recorded input before processing candidate gate messages.
`freezeFromReport` shows that a single successful response
suffices for the constructor to succeed. `SourceCache` ties
this computation to the original registered job.
The source drivers are pinned, and their component calls
are extracted. The memory allocation and deallocation code
and compiler remain outside the theorem.

#### Returning a verifier with a proof

`RegisteredTrace::prove_with_verifier` returns the public
request and an owned local verifier in one attempt. The
caller must keep the verifier trusted. Only the request is
intended for transmission. `FinalRound::into_request_with_verifier`
provides the same operation on a manually advanced prover.
All three emission modes share the final field construction.

`registeredVerifier` constructs both records for an issued
slot under the same setup and backend requirements as
`verifyAtSlot`. `VerifiedAt.original` gives full acceptance
of the original request. `VerifiedAt.exact` is an equivalence
for arbitrary output and field replacements.
`VerifiedAt.planWork` covers both decisions on any reattached
candidate satisfying the envelope. It relates the local
decision to the full-plan interpreter, whose residual work
plus the plan cost equals the verifier cap. A local response
check does not itself run the whole interpreter. The separate
response bound starts at the installed prefix.

#### Instantiating the verifier in the oracle game

`gameDriver` uses the same shared history for stream draws,
receipt digests, detached forks and challenge bytes. A stream
tracks the request input, offset and exact accumulated receipt.
`gameInterfaces` constructs the reader contracts at every
world. The scalar descriptor, fork parts and lookup frames
are built from the Lean definitions at their exact Rust lengths.

For a fixed valid registration packet and pads,
`gameIssuedBound` bounds the probability of failing to obtain
the registered request and an agreeing installed verifier
by 2⁻¹²⁸ over the online oracle. There is no premise supplying
an abstract oracle implementation or prevalidated frames.
The bound is in the ideal oracle game. The Rust SHAKE256
adapter, coins, storage and compiler are distinct boundaries.

#### Accounting for registration and online failure together

`issuedTogetherBound` replaces the valid-packet assumption
of `gameIssuedBound` by a probability calculation. Fix one
key setup, pair, salt and set of realized private tapes.
Sample the registration and online oracle histories for that
salt independently. The probability of failing to produce the
proof and its corresponding verifier is at most 2⁻¹²⁸.

The online calculation uses at most 1023/2¹³⁸ and the setup
exception at most 1/2⁴⁶⁰. `WhirNativeFractionVerifyJoint.joint`
allows the online choice to depend on the observed packet.
It bounds online failures on histories with choice cost at
most 2⁴⁶. The registered plan spends zero on that choice.
This is a completeness result for one registration. Reusing
the resulting verifier on arbitrary candidate bodies does
not introduce an independent registration per submission.

#### A single registry for the prover and remote checks

`PublicKey::registered_service` starts a prepaid service with
two equally sized empty arrays. `execute::<RegisteredSubmission>`
binds a pair and returns the registration packet. Only a
trusted local caller can run `prove_registered` on that slot.
A success installs the retained verifier once and releases
the output and proof. Failed preparation leaves the entry empty.
Preparation uses its own private randomness and work budget.
It does not debit a remote submission. The verifier depends
on local data from that preparation. The public packet alone
does not reconstruct it.

`RegisteredSubmission::from_fields` takes the two input
ciphertexts, claimed output and proof bytes. A registered
slot with no prepared verifier returns a negative decision.
The extracted `verify_installed` requires the online domain
with both the stored slot number and all 32 salt bytes.
`installedCall` uses that binding to recover the online tape
of the selected slot. `LocalSpec.test` gives the acceptance
criterion for a replacement and the `responseCap` bound on
a matching verifier call, including a negative response.
`installedSpecBound` specializes joint issuance to the
evidence needed to run this check.

The build audits source digests for the ownership, installation
and command wrappers. The extracted selector and the
instantiated Lean backend model the resulting calls. This
leaves the wrapper translation, private RNG, external libraries,
compiler and machine execution in the trusted boundary.

#### Decisions in the prepared service

`ServiceConfig` fixes the key, realized salts, history and
private pads. Each slot is vacant, registered or prepared.
`ServiceConfig.initial`, `advance` and `funded` cover the
initial state and funded remote operations. Registration
can fill one vacant slot. No remote command replaces an
existing packet or changes any prepared verifier.

`ServiceConfig.acceptedDispatch` starts with a positive
result of the extracted dispatcher. The machine index is
in range, the request carries exactly the registered input
words, and its 729 output words are the canonical PBS result.
The proof produces an accepted full plan request, including
its successful interpreter run and remaining work. It also
proves that dispatch preserved the registry and debited
110,580,000,000,001 units. This holds for any proposed typed
request and balance in a consistent service. A mismatch
stops at the pair comparison. Matching prepared requests
give a bounded response log on either decision.

The pointwise output guarantee uses the local computation
in the installed verifier. It does not justify accepting an
arbitrary verifier supplied by a peer.

#### The successful local installation

`Preparation.lookup` identifies the borrowed packet, both
oracle domains and the empty verifier entry at the original
machine index. `Preparation.install` preserves the packet array
and writes the verifier only there. A second successful
installation in the resulting slot is impossible.

`Preparation.submit` proves that the exact released request
is accepted through the extracted dispatcher with sufficient
credit. It includes the prover work record, the full Lean
sender and verifier equalities and the interpreter run.
`ServiceConfig.replay` applies again at any later consistent
state retaining this slot. Each submission reserves its own
full price.

#### A history with separate work totals

`SessionHistory` composes funded reads and commands with
successful trusted preparations. Replies may influence later
events. `registry` attributes every positive decision to a
prepared slot in the final registry. `capacity` limits successful
preparations to the number of first registrations, at most the
slot count. `append` composes histories without resetting state.

For R raw reads or registrations and A submissions,
`resources` gives the balance difference
2R + 110,580,000,000,001A exactly. It also bounds the
concatenated verifier logs for K matching, prepared requests,
where K ≤ A. The limits are 7,336K commands, 3,049,837K
message bytes, 443,928K output bytes and 29,446K rate blocks.
The block limit accounts for the 42-byte online domain. It
rounds down per response, before adding the bounds.

`shared` counts raw read inputs and returned bytes separately.
For each length L after a message of size M, the logical
SHAKE256 charge is 1 + floor(M/136) + floor(max(L−1,0)/136)
rate blocks. The two-unit read price alone cannot bound
unrestricted byte traffic. `delivery` adds each successful
prover's four-root-through-final-query bill, including the
exact number of searches and scalar draws, and the sizes of
its fields. These ledgers exclude CPU cycles, allocation,
failed local proving attempts, PBS and setup costs. The logs
are mathematical records kept out of the caller's view.

#### Preparation after adaptive registration

The adaptive completeness argument now retains the sampling
and mining evidence used by the local verifier. The same
event that proves honest delivery supplies it, including when
the public registration packet influences the choice of plan.
The concrete registration obligation still includes the
successful full-plan proof and verification.

`preparedSecurity` holds simultaneously over all prefixes of
a classical machine whose prepaid bill is at most W. Its
failure event includes any occupied entry for which the
service cannot construct a reusable verifier and the
corresponding proof. In the ideal experiment this event has
measure at most W/2¹²⁸. `preparedLifetime` specializes the
bound to 2⁻⁸⁰ for W = 2⁴⁸. The machine can adapt the pair
and slot to prior replies and raw reads.

The construction starts from the exact registry at the
selected prefix, on the original key, salts and oracle
histories. It prepares entries with the realized private pads
for their slots. `prepareSet` constructs the finite sequence
of successful preparations, at unchanged remote balance.
`DeliveryTotals` accounts for their proof work separately.

#### From a classical prefix to an adaptive remote client

`deploymentSecurity` combines the classical prefix guarantee
with operation of the prepared service. On the same good
history the service can install every occupied slot. For any
finite continuation, the client can branch on all preceding
answers, request raw prefixes and switch between slots.
All previous preparations remain usable. A newly registered
slot needs its own trusted preparation before it can accept.

`Dialogue.existsRun`, `deterministic`, `resume` and
`afterClose` cover client execution with a finite clock.
The machine exposes the registration reply, decision or
read result. The proof records and private plans are absent
from the continuation arguments. Only an out-of-range or
unaffordable command closes the interface. Charges, actual
response calls and the final registry follow from the same
history. `Dialogue.replayReady` applies to an open session
with enough remaining credit.

The probability bound covers the choice of the classical
prefix and the ability to prepare its registry. The later
typed dialogue has pointwise output integrity under those
installations. No additional completeness probability is
asserted here for fresh registrations made during that
dialogue. Timing, a malicious operator and independent
verification using only a public packet remain outside this
result.

#### Prepaid decoding of a registered transfer

`InstalledService::register_pair` and `submit_bytes` use the
same slots, salts and allowance as the typed interface. Submit
the borrowed input pair, output and `Fields::to_bytes()` result.
The service charges before checking the slot contents, comparing
words or parsing a length. The output and all prefix bytes must
agree with the trusted installation. This saves allocating a
second copy of the header and rechecking frame structure.

An occupied slot gives a paid negative decision on a mismatch,
a missing verifier or a malformed proof. The byte route also
rejects transfers over 532,009 bytes, the registered profile
ceiling. The host should limit incoming buffers before reading
them into memory. The structural storage APIs still accept
larger records and use fallible vector reservations.

The service check extracts the structural reader from Rust.
`ReadsAt` specifies normal termination and an equivalence for
the consumed bytes and exact remaining slice. `wireChunk`,
`wireFixed` and `wireVector` cover truncation, little-endian
lengths, array updates and guarded vector allocation. The
comparison uses the 64-bit count before narrowing. The Aeneas
model assumes memory for bounded allocations.

#### Exactly one registered transfer

`wireGetBody` proves the extracted reader consumes exactly
`bodyBytes (bodyRep.read b)`, preserving all raw scalar words
and the sixteen flag bits. This covers every fixed array,
query block, authentication path, descriptor and nonce.
`wireComplete` requires an empty suffix. `fieldsSpelling`
gives uniqueness for every encoding that fits a Rust slice.

`wireResponse` covers every borrowed byte slice, including
malformed input. Under bounded allocation it returns a body
exactly when the output agrees, the transfer fits the limit
and the bytes equal the little-endian installed prefix length,
the prefix itself and that complete body. `wireTyped` and
`wireMalformed` specialize this result to the public
`fieldsBytes` encoding. A prefix copied from an installation
needs no second frame scan by the verifier. These are structural
and binding checks. The gate and WHIR equations run afterwards.

#### Sending the issued record

`wireValidFrames` proves agreement of the extracted frame
scanner and `TranscriptFrame.decodeAll` on arbitrary bytes.
It covers every tag, both 64-bit sizes, short headers and
truncated payloads. The scanner reads headers and skips the
two payloads without allocating them.

`wireSerialize` proves that, for encodings fitting a Rust
slice, the extracted writer rejects exactly invalid header
streams and emits `fieldsBytes` otherwise. `wireBodyRoundtrip`
also covers structural bodies independently of registration.
The size hint can be any machine word in the functional memory
model. `PayloadCost.transfer` proves that every completed
registered payload passes the frame check and the size limit.
Submitting those bytes with the same prefix and output returns
the original Rust body from the bounded reader.

#### Exact allocation size

`wireBodySize` and `wireFieldsSize` prove the checked arithmetic
in the Rust lengths for every body and record that fits in a
machine-word length. The count reads the four row lengths and
one length per base authentication path. The remaining fields
use fixed widths or vector lengths. No node digest is read by
the count. `wireEncodeBody` and `wireEncodeFields` use the
actual size calculation as the capacity hint. `PayloadCost.send`
gives the complete writer, count and bounded reader round trip
for issued fields. This proves the requested capacity and the
emitted length. Allocator success remains a runtime assumption.

#### Byte submissions and the prepaid registry

The borrowed request, pair check, typed and byte entry points
and the installed byte verifier are now in the extracted Rust
kernel. `wireVerifyBytes` gives the same optional report as
the typed verifier on a complete record. `wireVerifyNone` rules
out invoking the body checker on malformed records. Both use
the installed `StoredBody` methods. The local bridge to scratch
allocation and the cached columns is pinned in gate/registered.rs.

`wireInspectExact` reads the candidate in the proof from its
public bytes alone. `Submitted.project` maps malformed records
to an impossible pair in the typed model. This value is never
sent or allocated. `wireDispatch` preserves the reply, balance
and complete registry for all commands, including malformed,
unfunded and out-of-range submissions. The real service still
borrows client data through the credit check.

`ServiceConfig.wireAccepted` recovers the original pair, exact
encoding and canonical PBS output from a positive byte decision
in a consistent installation. `Preparation.submitBytes` and
`ServiceConfig.wireReplay` cover the converse for a successful
local job with sufficient credit, including Rust serialization
and the checked size. The credit is charged again on replay.

#### Adaptive clients of both submission interfaces

`ClientRun` allows registration, arbitrary raw oracle requests
and both typed and encoded submissions under one balance.
The continuation may use every public answer. `ClientCall`
requires the actual command result or paid read. Observations,
verification logs and correctness are conclusions of the
simulation. `ClientRun.project` gives the typed dialogue,
preserving command order and final state. `Dialogue.toClient`
realizes that dialogue for the original client.

`ClientRun.deterministic` includes the full funded public
command trace. `ClientClosed.reason` characterizes closure by
an unaffordable call or an out-of-range index. Open prefixes
can be resumed and closing is permanent. `ClientRun.correct`
binds every positive decision to its original slot in the final
registry. `ClientRun.replay` permits funded byte replay of an
issued proof after any open prefix. No client command installs
a private verifier.

#### Public counters in Rust

`Service::work()` reports paid operations using the original
registration, submission and raw read tariffs. The counters
also expose installations, encoded submissions, raw SHAKE
input and output sizes and modeled rate blocks. `offered`
includes all Fields bytes on paid byte submissions. `eligible`
includes only lengths up to 532,009, even if dispatch rejected
the request before parsing. Neither reveals verifier timing.

`Volume` represents high × 2⁶⁴ + low. A full credit balance
can finance enough raw traffic to exceed 128 bits.
`volumeIncrement` checks widening, low-word addition, carry
and truncation. `workBlocks` checks the raw rate calculation,
including empty output. `PaidCall.exactUpdate` proves all ten
counters for each Rust operation when the resulting totals fit.

#### Whole-session resource bounds

`ClientRun.measured` proves that running the extracted
counter methods in order, from zero, completes without
overflow and gives the public totals of every funded call.
This holds throughout the u128 balance range. The proof
allows u64 lengths and both supported pointer widths.
`ClientRun.occupancy` checks the installation count against
the actual change in occupied slots. `ClientRun.resources`
pairs the counters with the private response log.

`ServiceLimits.total` includes one key, new registrations,
raw reads and the measured verifier log. For I installations
and A paid attempts the rate bound is 6,826,040 + 8,939,612 I
+ raw blocks + 29,446 A. Raw blocks depend on public input
and output lengths. The command bound is 1,052,699 + spent
credit + 2,105,388 I. Both count logical work. Prover work
is on the separate delivery ledger. Neither formula measures
allocation, wall time or the cost of machine instructions.

#### Prepayment and salt consumption

The extracted controller owns the account for both routes.
A call to an occupied slot, an invalid index, an unfunded
call and a submission all skip the entropy callback. A
funded first registration consumes exactly one salt. A
failed debit or out-of-range command closes the account.
An already closed account returns without changing the
buffer, table, counters or entropy. The Lean theorems
`controlPaidQuery`, `ServiceConfig.clientPaid` and
`ServiceConfig.clientStopped` follow the actual Rust
branch and counter order. These use a functional stream
of salts and a prefix oracle at the two callback boundaries.
The external RNG and hash guarantees still apply.

#### Public return values

`ServiceConfig.installedAfter` rules out an installation
reply without a stored record. `controlResponse` checks
the second table access made by the public method, including
its index and the salt conversion. Decoding the actual
return gives the observation supplied to the adaptive client.
No verifier state or private audit log is part of this value.

#### Extracted client execution

`ServiceConfig.executable` builds a `ClientExecution` for
any consistent initial table, u128 balance and bounded
adaptive client. `ServiceConfig.beginClient` opens the
account and calls `runClient` with the initial verifier
array. The interpreter feeds received bytes and public
replies back to the client. It has no trace argument.
`ClientRun.executed` proves exact equality of the final
client state, table, remaining balance, stop flag, meter
and unused entropy suffix. The generalized version also
works when the meter already contains earlier charges.
`closedForever` covers calls after permanent closure.

The execution uses the per-slot salts of the fixed Lean
world, supplied in first registration order. `firstUse`
proves that this order contains each activated index only
once and that every such slot started empty. `draws`
identifies the stream length with the installation counter.
Different slots may receive equal salt values. This is
a pointwise replay statement. It keeps the hypothesis
on the external randomness source separate.

#### Security at the client boundary

`ServiceConfig.runnable` requires a delivery for every
occupied slot followed by successful execution of any
finite public client, all with the same key and oracle.
`clientSecurity` bounds the probability of a bad classical
prefix or inability to provide that service at any prefix
with bill at most W by W / 2^128. `clientLifetime` gives
2^-80 for W = 2^48. For a fixed horizon and a fixed hash,
`clientEndToEnd` adds the original hash and sampler error
terms and requires a bill bound on the classical game.
No new error term is charged for calls through the extracted
controller. The client has a separate u128 starting balance
and can activate new slots. This particular bound covers
local preparation of the slots occupied at the chosen prefix.

#### First registrations after adaptive observations

`WhirNativeFractionActivationGame.Schedule` separates first
registration from later observations. A client may probe an
arbitrary salt and use the full history of past replies to
choose its next index and pair. A reveal can be any countable
observation with measurable fibers from an already registered
slot. Opening an unregistered slot directly gives up coverage
at that index. The simulation therefore has to check that
every reveal is preceded by registration.

The proof freezes all slots except one. Before activation a
matching premature probe has probability at most w / 2^256.
Without that match, the selected setup and online tapes remain
fresh at first use. The proof charges the joint issuance bound
only on paths that actually activate the index. Summing over
slots costs at most w / 2^128 plus n w / 2^256 for w tickets.
`ActivationTransfer.security` transfers this calculation to the
shared raw oracle, giving W / 2^128 when w = floor(W / 2) and
n ≤ 2^64. `ActivationIssue.preparation` instantiates the failure
event with the two tapes of the registered prover.

#### Routing and public key

`ActivationGuard.activated` obtains the joint preparation
witness and keeps the guarantee at all remaining free
indices. `lookup` only permits an observation from a slot
already removed from the free set. `ActivationRead.proceed`
routes the complete input and offset of a shared read. An
unrelated read receives the original outside answer.

`ActivationPublic.security` permits the schedule to depend on
the reusable public key. The proof conditions on the public
key roots and independent outside tape, then transports
the result to the single oracle used by the protocol.
The paid ticket count is the integer part of W / 2.

#### Observability of the main openings

`WhirNativeFractionObserveStable.Stable` uses the product
topology on oracle bytes. At each world the returned value
is fixed by a finite set of coordinates. That set can
depend on the world. This proves measurable fibers even
for a result type with no chosen measurable structure.
The proof covers adaptive oracle programs, Merkle roots
and paths, ordered queries, table and coset openings, and
the grouped and switching payloads. It never assumes that
the entire infinite oracle has the discrete sigma algebra.

#### Replaying adaptive proof generation

The finite dependence argument extends through the staged
openings, parent and mask generation, retry selection,
recorded query history and proof writer. In particular,
`WhirNativeFractionObserveChoose.choice` first fixes the
job selected at the current oracle and then fixes the
result of running that job. These two steps use the same
oracle. No independent resampling of the second step is
assumed.

#### Public observations after registration

`WhirNativeFractionObserveVisible.visible` allows a
projection of the salt, registration packet, optional
proof plan and a verification result for a candidate
chosen from that plan. It handles setup and online answers
separately. Once the packet is fixed, the sender and each
verification are locally constant on the online byte
space. No countability hypothesis is imposed on plans
or the advice inside them. The conclusion concerns
measurability. It provides no confidentiality guarantee.

#### From an installed plan to observable responses

`LocalSpec.delivered` identifies the public proof byte
string from the unique successful decoding of the sender's
plan. `ServiceConfig.readyView` identifies the decision
of a prepared slot for any submitted fields. Agreement
of the group descriptors is derived from the accepting
installation and the ordered roots. The construction
never needs to project the private verifier record to
the client or to give the client a proof of acceptance.

#### Local installation and retries

The translated `control::prepare` checks the stop flag,
bounds, existing verifier and stored registration before
calling the private prover. It receives the account and
public records by shared reference. On failure the cache
is unchanged, even if the private prover consumed coins.
On success `Preparation.written` proves the exact new
cache and public request for the supplied successful
prover result. The Rust adapter constructing the trace
from the selected key, pair, salt and packet remains
source-pinned. Its prover callback is a separate proof
obligation from the controller's slot update.

#### Successful prover calls

`ServiceConfig.availableOn` turns joint success of
setup and online generation into an installable job.
`ServiceConfig.preparedBy` carries such a job through
the translated controller for any prover satisfying the
local callback specification. `ServiceConfig.productive`
supplies a single specification witness across all
registrations on the given tapes. It is noncomputable.
`ServiceConfig.sameRequest` shows that all such choices
return the same plan, fields and public request. The
witness establishes realizability in the model. The
actual private producer still requires correspondence
to this interface.

#### Interleaving public and trusted calls

A `HostAction` permits the host to schedule a local proof
between peer commands. Its continuation may depend on
the returned request. The public action interface retains
its original privilege boundary. The compiler tracks
vacant, waiting and installed slots and the public pair.
Only oracle observations can supply the registration
packet, decision or proof bytes. It uses neither the
private job nor the future salts as control state.

`ServiceConfig.admitted` spends one activation ticket
and supplies the evidence to build the new verifier.
`ServiceConfig.hostRemote` and `Preparation.proceed`
preserve this accounting for calls including repeated
registration, submission before preparation, switched
decoders and the actual return value of the prover.

#### Complete host runs

`ServiceConfig.completesOn` constructs a trace for
every finite interaction on the covered tapes. The
client can change slots, inspect the full local proof
when released by the host, read the raw oracle and
resubmit earlier proofs. Out-of-range, vacant and
already prepared local requests return no proof and
leave the session live. An unpaid remote call closes
the session. The trace includes the actual command
dispatch, the exact input to the local prover and its
public request and cached verifier. There is no
assumption that all future registrations succeed.

#### Replaying the combined controller

`HostRun.executed` follows the same returned records
and verifier slice through all public calls and
trusted preparations. It threads the account, prover
state and salt stream through the translated code.
The suffix of unused salts is arbitrary and unchanged.
The result tracks the final controller state, including
whether the service has stopped and the complete
contents of the verifier cache.

#### A single execution with both work accounts

`HostRun.certified` yields `HostExecution` for the
translated host loop. Its private history has an entry
for each successful local installation as well as each
paid public call. Erasing the local entries preserves
the credit debit, response and raw query totals and
the precise work reported by the Rust account. The
number of delivered proofs is bounded by the number
of distinct successful registrations. That number is
also the exact number of salts consumed. The proof
preserves all ten counters without wraparound and
checks every accepted typed or byte submission against
the final registry.

#### Every finite prefix of an adaptive host

`hostSecurity` bounds failure of the registered service
by W/2¹²⁸ in the ideal experiment, where W is the initial
remote credit, a Rust u128. The event includes inability
to give a certified execution for any finite stopping
point. The host may depend on the public key, coins,
earlier results, published proofs and arbitrary local
state. It can register new pairs after any such result.
The proof uses monotonicity under trace truncation.
There is no factor for the number of possible stopping
times or for the number of installations.

The bound quantifies over single-use provisioning on
each slot's realized prover tapes. It applies to the
registered controller with an implementation of the
specified prover callback. `ServiceConfig.instantiate`
also gives an unconditional execution for the
specification witness. Remote credit is a protocol
charge, distinct from local CPU time or wall time.

#### Concrete hash and sampler losses

`hostLifetime` gives at most 2⁻⁸⁰ ideal failure for
initial credit at most 2⁴⁸. For a fixed hash,
`hostEndToEnd` gives W/2¹²⁸ + δH + δR. The host,
auxiliary input distribution and budget are fixed.
`HostHashBound` is a uniform one-sided comparison on
the activation alarm at each finite horizon.
`HostSamplerBound` compares the actual seed law to
independent uniform salts on the resulting fixed-hash
failure event. `hostCoupling` supplies a sufficient
condition. Neither concrete loss is estimated here.
This result covers integrity and honest delivery. It
makes no claim about hiding, quantum security or the
performance of an unrestricted fixed-hash attacker.

#### An ordered stream of registration salts

`WhirNativeFractionSaltPublic.preserved` proves that
assigning independent salts in adaptive first-use
order preserves the joint law with the oracle. At
each step the next slot can depend on earlier replies.
The schedule cannot use the salt of a fresh slot to
select that slot. A walk appends unvisited indices in
increasing order to form a permutation. If two salt
streams coincide, induction forces the same visited
indices and then equality of all salt coordinates.
This argument permits repeats of the same salt value
at different indices. The permutation and its inverse
are measurable, including when the key chooses the
schedule.

#### Which draws the controller uses

`HostRun.usedPrefix` identifies the exact little-endian
salt bytes consumed by an execution starting with an
empty registry. The sequence is a prefix of the
adaptive permutation. A paid first registration draws
once. A duplicate, a stopped or unfunded call, a read,
a submission and a local proof job consume no salt.
The statement applies to both response encodings,
including failed parses, and to every finite prefix.

#### Execution from a sequential supply

`ServiceConfig.orderedRun` takes a certificate for a
slot-indexed sample and gives a run of `beginHost`
from the permuted stream. The execution consumes
only its prefix and leaves the exact suffix, with
any extra supplied bytes, untouched. The indexed
assignment is a proof witness. Changing it has no
effect on execution with a fixed input stream.

A callback must satisfy `streamProducer` for every
assignment. The logical witness `byInput` uses only
the supplied salt at that step. This proves the
contract is inhabited. It does not identify the
private Rust prover with that witness. Truncating
a certified run preserves the same supplied stream.

#### Adaptive runs with sequential salts

`streamSecurity` bounds the probability of a failure
at any finite stopping point by `W / 2^128` for
independent salts, an ideal oracle and a countable
mixture of private inputs. For a fixed horizon, the
preimage of failure under the adaptive permutation
is contained in the indexed failure event. The
permutation may change with the horizon. The events
on the common input streams are increasing because
a successful run truncates with its supplied bytes
unchanged. Taking the union costs no extra factor.

#### Instantiating the sequential experiment

With the hash fixed, renumbering preserves the pool
of independent salts separately at each private input.
`streamEndToEnd` gives the bound `W / 2^128 + δH + δR`
for any stopping point using the same `HostHashBound`
as the indexed experiment. `StreamSamplerBound` concerns
the actual distribution of the **sequential** input.
A coupling with probability of disagreement at most
`δR` suffices. No independence of the real sampler
is inferred from equality of individual marginals.

`streamLifetime` gives `2^-80` in the ideal model at
`W ≤ 2^48`. A fixed-hash deployment needs room for
both instantiation terms inside its target bound.

#### One prover driver for all three publication modes

The registered Rust trace now runs `control::attempt`.
It consumes the record, installs the job, generates
the gate proof, opens the columns, batches and
commits the mask, mixes the rows and executes the
folds, mining, draws and openings. The last call
chooses the original publication mode. The gate
table is gone before allocating the two columns.
The driver never repeats a stage on failure.

`proofStepsExact` characterizes both directions of a
successful call in terms of the 18 intermediate
calls, with the same values passed to the next stage.
`proofStopExact` describes every normal `None`, including
the last publication callback. The Rust regression test
checks each fallible boundary. These theorems concern
the extracted driver. The trait adapters that invoke
the native computations remain separately reviewed
and pinned to the checked source.

#### From recorded rows to the first fold

`installExact` uses the translated gate builder and
row writer, starting with arbitrary contents of the
fourth row. The unpacking lemma identifies the
entire zero-extended row with the balanced memory
used to compute the root. The registered finish
therefore commits the same row.

`startRecordedExact` constructs the child transcript,
both short columns, the two claims and the linear
draw. `gateSplit` puts the sparse column and claim
before allocation of the gate table, as in
`begin_gate`. `gateBridge` connects the rounds and
matrix opening. `sharedBridge` carries the resulting
columns through the batched claims, mask commitment,
eta draw and mixing. These functions retain the
installed data, root, shared challenge and the sum
cursor for the remainder of the proof.

#### Eight prover stages on one receipt

`SentReceipt.through` starts from the three recorded
rows, registration indices, mask, comparisons and
prefix of the same honest call. It establishes
`ThroughMix` including the row installation, gate
initialization, rounds, opening, batch, mask tree,
eta and mixing calls. Every intermediate result
is a required input of its successor. `throughMixExact`
identifies this relation with execution of the
composed functions. It reaches the sum cursor from
the receipt, for any initial fourth-row buffer.

#### Packed folds and retained trees

`RoundChecks.cells` derives the active coefficient
range after a round from the packed sumcheck cursor.
`foldedCommit` and `foldedSlice` recover the root and
lookup slice from that buffer. The same argument
covers each registered domain. Only the active
prefix participates even after shorter folds reuse a
larger allocation.

#### Replay from a packed cursor

`RoundResult.middleRun` composes the packed fold,
commitment, evaluation, seed, ordered nonce search,
query positions, gamma and shift. Each shift looks
up its symbols in the code from the preceding
commitment. The output includes the original draw
order and the exact updated coefficient buffer,
weights, claim, size, post and trial count.
`FinalReply.finalRun` uses one more check, tests the
64-coefficient length, absorbs the polynomial and
executes the last nonce search and 34 ordered draws.

#### Composing the registered driver

`packedDriver` fixes 16 of the 18 stage methods,
from installation to the last query list. Its two
arguments select the private record operation and
the publication mode. `stageDriverExact` proves
success exactly when those two calls and the
intervening `ThroughMix` and `ThroughRounds`
executions succeed on the same data. In particular,
the context used by publication is the one carried
from the original columns through all shifts. This
statement concerns function results. Native ownership,
allocation, compiler transformations and parallel
execution are separate obligations.

#### Recovering openings from retained prover state

The registered writer follows the retained arrays of query indices. The
`OpeningOrder` proof connects their sorted unique positions to the plan
used by the path builder. The first opening reads the three source rows,
the recovered fourth row and the mask. For each subsequent opening,
`RoundResult.opening` identifies the packed coefficient buffer from the
previous fold with the mathematical row used in the opening certificate.
The proof uses the live prefix of that buffer at the specified height.
`StageWritten.emits` checks the calls which encode each set of sum checks,
its root, the evaluation and the nonce. These are value and call-order
properties. The transform and primitive implementations retain their
separate contracts.

#### The emitted WHIR body

`WrittenProof.realized` uses the three recorded stage executions and
the final query execution from one proof. It identifies the live result
of each shift with the input of the next. `WrittenPost.realized` then
provides a single retained cursor satisfying both the packed driver and
the writer, down to the terminal check, 64 coefficients, nonce and last
opening. The intermediate cursor is internal. The result takes the
existing public proof type and field order as given.

#### Publishing a response with a local verifier

`publishRegistered` models the successful
`FinalRound::into_request_with_verifier` path. It reconstructs the
opening sources, selects the descriptors from the installed finish and
uses the batch and mask root carried by the cursor. It runs
`prepareVerifier` on the private installation and calls `whir_fields`
with the prefix from that verifier. The output snapshot travels through
the model as an immutable value. Rust keeps it inside the moved job.
Only the request crosses the public interface.

`SourceCache.fromRecord` proves successful execution of the extracted
attempt from that private record, including the final publication and the
same frozen job used in the verification proof. The record is still an
input to this lemma. Its preparation and the slot and salt supplied by
the surrounding service require separate connections. `runAttemptNone`
also checks the early return for ordinary record exhaustion.

#### Ordered comparison inputs

`loadedTablesExact` connects the three rotation tables and five switching
tables to the exact views used by the retry loop. The worker constructor
then runs the denominator and leaf kernels and builds a separate tree at
each slot. `FracConstruction.built` proves the resulting writer state
and all four top vectors. The model collects successful values in logical
slot order, which is the order of the indexed parallel collection in
Rust. It does not predict thread scheduling or memory allocation time.

#### Live comparison branches

`FracProduction.returned` obtains one concrete comparison result and
its copied header. It uses the same live table draw, tree builder, layer
state, terminal bank and final delta draw as the accepted branch. The
copied bytes are the prefix through the top frame before the layer
draws. They are compared with the stage anchor so the stage sampler
can use the saved header. The terminal bank contract is indexed by
branch and consumes the actual final point of this execution.

#### Rotation and switching use the same evaluation

The two terminal bank lemmas cover the 20-layer rotation path and
10-layer switching path. Each connects its query, bank fold, values,
pads and masked stage plan. `FracComparisons.executed` obtains a common
saved buffer from the 728 blind rotation rounds and checks both child
frames and comparison executions. `RetainedStages.sampled` uses the
matching headers and stage plans for the two calls to `live_veil`. The
binding is by exact header bytes, with no hash injectivity assumption.

#### Replaying the recorded observations

`storePhase` starts an empty reply tape and runs the extracted request
or read at each event. `FracTapePath.executes` identifies the resulting
tape, checking the machine length and actual returned bytes. The two
phase logs in `RecordDebit.phases` supply these observations.
`recordPhasesExact` connects the tapes to `append_record` in comparison
then stage order. The equality in `RecordIssued.same` uses the complete
encoding to identify the prefix independently of the choice of proof
witness. No second oracle sampling is required for this bookkeeping.

#### Initial commitments and public frames

The recorder saves the accumulator and blind rotation trace.
`commitRowsExact` initializes both histograms, looks up entries in that
trace, balances the two results, computes the initial gate products and
commits in the four designated slots. `recoverHistogram` preserves the
original pad outside the 32768-address Rust array when it constructs a
total Lean memory. `capturedOutputExact` and `capturedFramesExact` use
the recorded accumulator for the claimed output and public frames.
The equality covers the values on the registered path and allows the
evaluation to be shared without running a second PBS.

#### Constructing the private record

`recordSource` runs the captured evaluation, initial row commitments,
two comparison proofs, public frame builder, stage samplers, reply
recorder and root layout on the registered input. `recordReady` gives
its exact output on a successful honest invocation, including the
private rows and expected output consumed by the rest of the attempt.
The history input models the two lists recorded during those calls.
It is constrained at the actual roots. It does not supply a precomputed
prefix, response or verifier.

`nativeDriver` specializes all 18 operations of the extracted
`control::attempt` to the path that retains a local verifier.
`nativeExhausted` relates an ordinary empty return to the first
unsuccessful phase on that path. Rust allocation failures, compiler
correctness and the primitive backend contracts remain separate.

#### From a registered packet to the local verifier

`installedAttempt` shows that every ready installation under a fixed
public key runs the registered driver to an exact pair. The request
contains the packed public pair, the native evaluation output and the
response fields. The local job carries the slot, salt and verifier
certified for those fields. The theorem covers arbitrary scratch
contents and transform implementations satisfying their contracts.

`packetEvents` describes observations on the registered domain. Its
consistency condition is a proof device for interpreting the recorded
calls. The network verifier does not evaluate it. The proof uses the
same base roots, comparison results and prefix at all 18 methods.

#### Using the registered driver in the adaptive service

`ServiceConfig.nativeMaker` uses the current pair, slot, registration
packet and the next consumed salt. `nativeStream` proves that it meets
the service interface even when slots are visited in a different
order. This construction executes the prover stages. It needs no
choice of an implementation from a successful specification.

`nativeSecurity` bounds failure by `W / 2^128` in the ideal model,
simultaneously for all finite runs and valid initial scratch states.
`nativeLifetime` specializes this to `2^-80` at `W ≤ 2^48`.
`nativeEndToEnd` retains the two explicit instantiation terms
`δH + δR` for the fixed hash and joint sequential sampler.
The guarantee concerns the extracted controller and its modeled
backends. It inherits their contracts and the service work prices.

#### Keeping the first linear draw

`Drawn.seal` checks the short-column indexing and linear challenge
against a stand-alone verifier construction. `ThroughMix.seal` then
traces both lookup columns, the two masked claims and the linear
coefficient through the gate rounds, opening, batching, mask
commitment, eta sampling and mixing. It gives equality of the entire
verifier construction result, including failure. It is valid for
every successful prefix up to mixing, independently of any honest
input or challenge distribution. The final ledger still has to be
built against the installed rows.

#### Result equality at the prover boundary

`stagedEmit` factors the last callback out of the extracted Rust
controller. `emitAgreement` reduces equality of two attempts to equality
on their reachable publications. The private record may be any
computation returning the two installed inputs. An early empty result
or an Aeneas error is preserved before that callback runs.

`reuseAttempt` applies this to keeping the original linear draw. The
two attempts agree on their complete result, including the request
and local verifier. The equality uses the same backend and initial
state. It does not model allocation limits.

#### Reusing installed verifier inputs

The combined `prove_with_verifier` path moves the two boxed short
columns into the local verifier. The gate stage supplies both original
claims and the first batching coefficient. All four values come from the
same installed job. The stand-alone `into_verifier` path still computes
them from the job. Both call the same private ledger builder.

This keeps 1,789 four-limb cells (57,248 payload bytes) alive longer.
It removes the second pair of column allocations, lookup products,
child prefix construction and linear draw. The public proof layout,
peer inputs and salt domain are unchanged. The full registration
test compares every verifier field, serialized proofs, verification
reports and subsequent RNG output on identical tapes.

`reusePacketExact` identifies the result for each invocation.
`ServiceConfig.reuseMakerExact` extends this to the local installation
callback, so the entire adaptive execution, prices and exceptional
event agree. `reuseSecurity`, `reuseLifetime` and `reuseEndToEnd`
retain the same bounds. The Rust source check pins the private
ownership adapter outside the translated kernel.

#### Session work from public counters

`HostExecution.budget` combines the key, registration trees, raw
oracle reads, verifier observations and successful local proofs from
the same run. `commitmentTraffic` evaluates the tree weights with
the input length and a 64-byte output per commitment command.

| Component | Key once | New slot | One delivery | Paid submission |
| --- | ---: | ---: | ---: | ---: |
| Oracle commands | 1,052,699 | 2,105,390 | 280,411,292 | 7,336 |
| Input bytes | 921,957,270 | 1,074,661,582 | 14,437,707,805 | 3,049,837 |
| Output bytes | 67,372,736 | 134,744,960 | 17,945,938,888 | 443,928 |
| Rate blocks | 6,826,040 | 8,939,612 | 281,578,751 | 29,446 |

The first two columns include domain bytes. For the last two, add
42 input bytes per command as a conservative allowance for the
online domain. The block prices already include padding and domains.
Raw reads add their own counts, bytes and rate blocks. The public
bound allows one delivery per installed slot. No private trial count,
failure location or verifier history is needed to compute it.

A command can be one operation on an existing stream. These are
logical oracle charges. They exclude random pads, arithmetic, memory,
transport and failed local attempts. The service debit and the
security budget keep their original units.

#### Reading the public work bound

`InstalledService::work_bound()` computes the upper bounds above and
also reports nonce tests, scalar trials, encoded response bytes and
the exact number of salt bytes consumed. The paid parser allowance is
already available from `work().eligible`. Each wide result represents
`high * 2^64 + low` with a 128-bit high part.

`HostExecution.fits` derives the ranges of all operands from the
recorded calls, registry size and debit equation. The credit may use
all 128 bits. `BudgetFits.report` runs the translated Rust calculation
and proves equality with the mathematical allowance, including all
carry operations. A public report stays independent of private
verification decisions and prover retry counts.

Calling the report neither spends credit nor advances a transcript.
It is a bound for the modeled session, including one successful local
proof per installed slot. Repeated failed attempts outside a certified
run require separate accounting.

#### One execution with a cost report

`ServiceConfig.runWithBudget` reads the translated work report from
the account returned by the same adaptive execution. The output
includes the resulting registry, verifier cache and unused salt
stream. `AccountedRun` relates the public report to the recorded
history. Salt consumption is exact and eligible parser traffic is
bounded by 532,009 bytes per paid byte submission.

`meteredFailureExact` gives equality of exceptional events for all
finite stopping points, valid scratch states and sequential salt
assignments. In the ideal model `meteredSecurity` bounds the joint
failure event by `W / 2^128`. `meteredLifetime` gives `2^-80`
when `W ≤ 2^48`. The fixed-hash result `meteredEndToEnd`
adds the same hash and sampler terms. The report gives resource
bounds on covered histories. A compiler or a machine-time model
is outside this result.

#### Pooling hidden-salt probes

The prior union bound allows every index to use the entire query
budget. `WhirNativeFractionExposureProbes.probes` counts only raw
probes directed at one still-hidden slot. It continues the count even
on equality with the hidden salt. Until disclosure or activation, the
charged sequence then depends on the bank and the other slots, with
no dependence on that slot's hidden salt.

`WhirNativeFractionExposureAvg.targeted` integrates the resulting
probability over all banks and other slots. `ExposureSum.capacity`
bounds the sum of targeted probes and first activations by one shared
ticket budget on each realized path. The number of activations is
also bounded by the number of slots.

#### Accounting for finite capacity

For a service with `n` slots and credit `W`, put
`w = floor(W / 2)` and `k = min(n, w)`.
`WhirNativeFractionExposurePublic.bound` proves the bound

```text
(w - k) / 2^256 + k r
```

whenever every preparation selected by the monitor has failure
probability at most `r ≥ 2^-256` for every fresh salt. The generic
monitor gives `r = 2^-128`. The allocation follows from the cost on
each realized schedule before averaging. It covers adaptive indices
and gives no extra charge for the number of possible schedules.

#### A fixed registered recipe

The general setup allows up to `2^22` recipes. In the registered
protocol the digest selector maps to a single value of type
`Unit`. `WhirHonestNativeSlotPrice.single` counts both padding
banks once, yielding at most `2^58` candidate positions. The
product with the existing call bound is at most `2^105`.

`WhirHonestNativeMaskPrice.numericRegistered` includes the same
sampling, mining and stream terms as the general calculation.
`WhirNativeFractionVerifyJoint.jointRegistered` also includes setup
failure. The resulting per-slot rate is at most `1023 / 2^139`,
strictly below `2^-129`. The result uses the original fuel and
nonce limits. The previous general estimates remain available.

#### Witness-derived comparison branches

Use `gate::Comparisons::prove` for the registered pair. Supply the slot,
published salt, three `ComparisonRoots`, the saved stage trace and
stream zero of this job's private auxiliary memory. The caller must
derive the three commitments from that same job. The two branches
share the first commitment. Each branch includes its own multiplicity
commitment. The fixed setup uses 15, empty gaps, nine word trials per
scalar and one shift attempt per table. Use fresh prover randomness
and discard the entire job on failure.

`lookup_child` builds each 295-byte parent. It performs the seed
and checkpoint queries, starts the zero-count field request, reads
the empty receipt digest and returns the 1,730-byte child. Five
constant sections come from the Lean fixture. `fractionChild` proves
the exact input and the seven observations, including 192 output
bytes and 2,620 absorbed bytes before domain separation.

`NativeBranch` retains the table draws, masked top fields, per-layer
messages and draws, terminal frame, final transcript, trial count,
delta and deferred opening. `Comparisons::columns` derives the two
short columns from those groups and deltas. The lower-level
`GkrLayout::prove` API accepts a caller-supplied child and budgets
for a single branch.

The writer uses the three rotation tables and five switching tables
in first-occurrence order. It looks up compressed denominators by
histogram bin. Padded positions compare against zero and have
numerator one. The highest bit of each source selects identical
copies. The tree stores one copy with implicit unit numerators at
the leaves. Intermediate rows store two numerators followed by two
denominators. The writer keeps the high bit in the transcript, emits
its polynomial and processes its challenge.

For each round the writer evaluates a quadratic at zero and one
and computes its leading coefficient. The same suffix weights
apply to numerators and denominators. A reverse Horner pass combines
the slots, then an affine equality factor gives the cubic. Blinding
uses the evaluated prefix, the three current coefficients and half
the sum of the remaining coefficients. This construction works at
zero and one without dividing by a challenge. The writer parallelizes
independent slots and keeps their registered order.

`WhirNativeFractionMessages.written` proves equality of the four
coefficients with the honest writer for a tree with repeated high
bit. The extracted proofs cover bottom and interior tree construction,
in-place folds, weighted sums in both layouts, and the repeated row.
`fractionHeaderExact` checks the zero-product rejection and the
masked header. `fractionTopExact` relates a successful array of headers
to the registered top and proves nonzero leaf denominators.
`fractionPolynomialExact` connects the slot summaries to the message.
`fractionRhoMessage`, `fractionClaimExact` and `fractionMuMessage`
check its frame, the running claim and the child frame.

`fractionComparisons` uses the registered masked recipe with one
728-round capture and a shared oracle world. It derives both children,
the two writer runs, terminal reads, deltas and the 1,534-entry and
255-entry columns from a successful Lean producer execution. It
discharges buffer and trial bounds at both native layouts. The two
branches draw 259 and 88 scalars respectively. With T attempted
eight-byte words, including rejects, the total is 1,055 + T
observations and 22,592 + 8T output bytes. T is at most 3,123.
`fractionGuardReplay` also proves the exact debit for local replay
of the checked branch program. The upper bound of 4,178 observations
excludes the initial commitments and the later stage sampler.

`Comparisons::record` holds the public replies in program order, including
each rejected word. `fractionRegisteredRecord` relates a successful
checked run to the extracted `ReplyTape` callbacks and the registered
producer's exact replay bytes. It shows that replay consumes all the
bytes and subtracts exactly the recorded command count from any
sufficient allowance. The caller still supplies the three commitments.
The four-root header, stage log and chunk framing are separate.

The two branches use 702 oracle starts. T ranges from 1,388 to 3,123.
The tape needs at most 47,576 bytes. The request payloads total
65,426,745 + 8T bytes. The logical SHAKE256 input cost sums
`1 + floor((42 + n) / 136)` over every payload of length n, including
the domain and padding for each independent request. The proof
bounds that sum by 482,181 blocks. This price excludes squeezing,
memory operations, allocation and the arithmetic of the proof.

The service check extracts the arithmetic and loops from
`fold/fractions.rs`, `fold/chain.rs` and the transcript kernel.
The Lean proof connects the callback steps and their index order.
The Rayon adapter in `gate/writer.rs` is pinned for source review.
The actual scheduler, allocation, SHAKE implementation and outer
Rust control flow remain outside the extraction.

Run the full-size witness test with
`cargo test --release --locked --offline -p pcs --lib v13::gate::writer::tests::native_writer_both_branches -- --ignored --nocapture`.
It checks both branches on a saved trace, including top sums against
the independently accumulated histogram, layer endpoints, claim
updates, terminal openings and every weight against direct inversion.
It independently rebuilds each scalar request from the public frames,
rehashes it in full and checks every reply and all tape counters. Its
reported pair time excludes trace construction and these checks. The
smaller direct-sum test checks masked coefficients including zero
and one challenges.

#### Native terminal mask and delta

The driver derives the scalar query directly from the final point.
Mu and rho[0] weight the four lanes in low-bit-first order. The first
matrix pair combines these weights with rho[1]. Later pairs use the
quartic basis. Switching takes nine pairs and returns all 25 folded
rows. Rotation takes sixteen pairs and folds 186 physical rows.
For each of 18 sources it interpolates [a,b,c,0] using rho[17] and
rho[18]. The two halves selected by rho[19] are identical.

The terminal frame and deferred stage use the same folded bank with
separate pads. Use the returned stage plan for this live query.
Query construction costs four quartic products plus eight per pair.
Rotation adds three interpolations per source, giving 186 products
for rotation and 76 for switching outside the bank folds and masking.
These are source counts. The stream proofs count 12,189,696 cell reads
and 12,189,510 reductions for rotation, 12,800 and 12,775 for switching.

`terminalQueryExact` identifies the extracted pairs with the scalar
query prefix. `finalQueryExact` covers the extracted vector builder,
including one initial matrix pair and one iteration for each remaining
pair. Rotation runs 15 iterations after the initial pair. Switching
runs eight. `retainedRotationQuery` and `retainedSwitchingQuery`
derive the registered stage queries from the retained draws. The
rotation call also returns the two high coordinates used by the
terminal interpolation, read from that same slice.

Both stream theorems expose the folded lanes alongside
the masked stage. `routedBankExact` splits a routed table at the
physical row boundary. `rotationBankExact` and `switchingBankExact`
specialize this to the native depths given the matching query prefix
and folded lanes.

`registeredPointExact` splits the registered terminal point into
the first two lane coordinates and the remaining scalar query.
`registeredFoldExact` identifies each registered pointer table fold
with a fold over routed physical rows. It uses source membership and
agreement of source words for slots sharing a root. Given the streamed
bank, `registeredBankExact` reduces that fold to the high coordinates.
`registeredValuesExact` then supplies the evaluation condition for
`terminalDeltaExact` if each returned vector entry matches its high
fold.

The extracted vector builder reads the bank in groups of four words.
`bankRowExact` checks the word offsets. `bankValuesExact` proves one
successful loop iteration per entry, followed by one exit test.
`registeredRotationValues` and `registeredSwitchingValues` show that
the resulting vector satisfies the evaluation condition given the
matching registered bank folds, membership and root consistency.
Rotation also requires the registered three-row routing and the two
high challenges from the final layer. The rotation loop runs 18
iterations, each reading three four-word rows and applying three
interpolations. Switching runs 25 iterations, each copying one
four-word row. These counts describe the extracted operations.
They exclude allocation, compiler optimizations and machine costs.
A source check pins the `OnlineLayers` adapter and outer driver.
The remaining obligations include deriving `LayerCalls` from the
concrete writer and cursor, composing single-draw costs with work
before and after failed writer calls, and verifying the handoff from
the query to both masked outputs.

The driver checks the count, pairs each row with four successive
auxiliary words and calls `kernel::gkr_terminal`. Each lane is the
canonical Goldilocks sum of the folded value and its pad. The native
registry uses increasing source indices without gaps. A row is byte
4 followed by four little-endian words. For B sources the frame has
51 + L(B) + 33B bytes, where L is the native ordinal length.

| Layout | Slots | Layers | Sources | Auxiliary words (end excluded) | Frame bytes |
| --- | ---: | ---: | ---: | --- | ---: |
| Rotation | 18 | 20 | 18 | 15082..15154 | 646 |
| Switching | 13 | 10 | 25 | 26727..26827 | 877 |

`terminalStartExact` derives the start from the registered setup.
`terminalNativeRegions` specializes it to the comparison tables and
checks both frame sizes. `terminalFrameExact` and `terminalSendExact`
prove the extracted mask and encoder agree with the native writer.
`terminalRowsExact` proves the extracted row builder preserves source
order and reads four consecutive pad words per source. It takes B
loop iterations followed by one exit check, with 72 auxiliary reads
for rotation and 100 for switching. `terminalInputsExact` derives
the folded row and pad conditions for `terminalSuffixExact` given
the evaluation vector, registered start, region bound and memory
correspondence. The terminal callback uses `replayChain` to install
the actual layer result in the chain before computing the suffix.
`terminalDeltaExact` requires the evaluations for that updated chain
and includes its ordered draw events, the row builder, terminal frame
and extracted delta draw. The successful path uses the accounting equations above
with D + 1 draws, excluding the earlier table trials. A failed delta
has command and output bounds for the same combined history.

The release test `native_terminal_replay` replays both native layer
schedules from synthetic top values, a test writer and sparse rows.
It computes scalar weights independently and checks both the terminal
transcript and masked stage bytes. The concrete writer above also exercises this
terminal path starting from the registered comparison commitments.
The full Rust driver, including failure propagation and the SHAKE
adapter, still needs a separate refinement.

#### Lookup expansion and batch inversion

`fold::lookup_terms` expands the groups in order, advancing the challenge
power once per group even for an empty table. Row i uses position start + i.
For zero-based group g, the factor is delta raised to g + 1. This
includes the final multiplication by delta in `WhirLookupWeights.total`.
Repeated positions accumulate, including across groups.

The forward pass stores the product of earlier denominators times
the current factor. It rejects a zero total product before writing the
output column. The reverse pass starts with the inverse total product,
adds each saved value times the current inverse at its destination,
then removes the last denominator from the inverted product. Discard
both scratch arrays if either batch fails. The driver also rejects
out-of-range destinations.

For G groups and T terms, expansion takes G quartic products and
writes T terms. The two subsequent passes for a successful batch take T iterations
each, with two quartic products per iteration. The fixed inversion chain
adds 259 squarings and 17 multiplications. Including expansion gives G + 4T + 276 calls to
`gate_product`, T saved quartics and one clear of the destination.
A zero product costs G + 2T calls and skips the inverse and reverse pass.
The two batches make no oracle calls. These counts exclude allocation.

`lookupInverseExact` uses the cardinality of the quartic field to check
the fixed exponent. `lookupWeightsExact` supplies the loop paths.
`registeredWeightsExact` proves the resulting vector agrees with the
registered weights and the rejection condition in `WhirLookupWeights.build`.
`lookupTermsExact` proves the exact group and row counts and the ordered
term list under `GroupsMatch`. This requires the registered starts,
denominators and delta, a representable width and room for the flattened
list. `groupedColumnsExact` composes expansion and both short columns
before the gate transcript. A failed rotation skips switching.

#### Compact lookup claims and matrix cross terms

For the registered lookup vectors, use `fold::lookup_claims` for the
two diagonals and `fold::matrix_cross` for the twelve off-diagonal
cells. The latter emits `Body.cross` in row order, skipping the diagonal
in each row. The rows are auxiliary, rotation, switching and balanced
gate. The auxiliary and gate columns take full vectors.

`lookupDotExact` uses `WhirMultiplicity.opening` to justify reading just
the prefix and two blocks of four field words from each row. The first
block immediately follows the prefix. The second starts at index 32,268
for rotation and 32,272 for switching. Both blocks contribute in the
registered quartic basis. The Rust regression test constructs the dense
vectors independently and compares all fourteen canonical results.

| Calls across both functions | Calls | Weighted iterations per call | Total |
| --- | ---: | ---: | ---: |
| Auxiliary and gate | 6 | 32,768 | 196,608 |
| Rotation | 4 | 1,534 | 6,136 |
| Switching | 4 | 255 | 1,020 |
| Total | 14 | | 203,764 |

`MatrixWork` records the column paths. The cross terms account for
201,975 iterations and the two diagonals for 1,789. At four lane
multiply-adds per iteration plus four pad additions via `lane_mac`
for each compact call, this gives 815,088 source-level lane calls.
Evaluating all fourteen vectors densely takes 458,752 iterations.
These counts exclude weight generation, row construction,
canonicalization and serialization. They do not predict wall time.

`registeredCross` identifies all twelve decoded cells with the cross
field of `WhirHonestWire.wire`. `capturedCross` specializes the lengths
to the native tables and uses both histograms from one 728-round
capture. The caller supplies the completed auxiliary row, circuit
description and transcript-dependent weights. The diagonal
calculation gives field values. `registeredDiagonals` proves they equal
the decoded precommitted multiplicity words under the existing row
validity and separation conditions.

#### First gate batch claim

Use `fold::gate_claim(aux, gates, equations, lin, out)` to produce both
the canonical claim `y` and the balanced row used in `matrix_cross`.
The inputs are the completed auxiliary memory, the registered gates,
the gate terms of each equation and the quartic linear challenge.
Encode each equation as a `GateExpr` with zero constant and preserve
circuit order. Discard the scratch row on `None`. For the balanced row
alone, use `fold::gate_row`. Both entry points take the mask offset and
last index from the gate list. They run the raw and correction steps
below internally. Do not repeat those steps after calling either one.

For N equations, write Eᵢ for the gate terms of equation i evaluated on
the balanced row. The claim is the sum of the gate blind pad, the last
gate pad and ∑ᵢ linⁱ⁺¹ Eᵢ for i from 0 through N − 1. Rust evaluates
the equations in reverse with Horner's rule. The final multiply-add
shifts the powers by one and adds the two pads. No later sumcheck
challenge is needed. An empty equation list or zero challenge yields
just the pad sum.

`gateRowExact` covers deriving the final addresses from the same list
used to compute the products. `gateLedgerExact` counts N Horner updates
and the sum of the equation term counts in the nested affine loops.
Beyond row construction, T equation terms cost 4T base field
multiply-adds. The claim also takes N + 1 quartic multiply-adds and
four calls to `lookup_limb` for the pad sum. These are source operation
counts. `gateBatchClaim` matches the encoded field of the honest batch,
and `capturedCross` uses that same balanced row and matches the wire's
`gates.y`. The Lean encodings require equation and term counts to fit
`usize`. The low-level entry point takes the circuit data and challenge
as arguments. The installed job above derives the balanced row
and linear challenge directly from the selected job.

#### Cubic coefficients, mask and running claim

The registered gate sumcheck has eleven rounds. Use the same completed
auxiliary memory and circuit mask offset throughout. The mask occupies
34 quartic pads, so the largest physical starting offset is 32,128.

1. Call `fold::gate_initial` with the masking challenge ρ. The constant
   pad occurs 2,048 times in the Boolean sum and the 33 positive powers
   each occur 1,024 times. The Rust loop starts with the constant pad
   and then adds all 34 pads, including that first pad again.
2. Compute equality weights with `fold::gate_weights` at the initial
   point r. Call `fold::gate_start` with those weights and a reusable
   256 KiB table. Each row holds the two affine values A and B, their
   product C and the equality weight E. Padding clears A, B and C
   while retaining E. After a fold, C need no longer equal A times B.
3. At zero-based round i call `fold::gate_round`. It interpolates
   adjacent rows and sums the three positive-degree coefficients of
   E(AB − C). Each coefficient receives its own quartic pad multiplied
   by ρ times 2^(10 − i). The constant is half the running claim minus
   half the sum of the three masked coefficients. The function returns
   four canonical cells starting at degree zero.
4. Absorb the cubic before deriving the next challenge. Supply that
   challenge to both `fold::gate_next` for the new claim and
   `fold::gate_bind` for the in-place fold of all four columns.

`positiveMask` proves the positive-degree formula by subtracting the
line value at zero. This cancels masks from all other coordinates.
`positiveInputCausal` proves that the unmasked inputs depend only on
earlier round challenges. `gateInitialExact` counts 34 pad additions.
Each round uses three quartic multiply-adds for masking, three quartic
subtractions and two base-field scalings. The subsequent Horner
evaluation uses three quartic multiplications.

`positiveFromPairs` groups the Lean cube sum into blocks of 2^(i + 1)
identical terms. The normalization cancels this factor. The extracted
coefficient and bind loops each visit 2^(10 − i) pairs, or 2,047 over
eleven rounds. Per pair the coefficient loop calls the quartic product
helper eight times and the difference helper seven times. Binding adds
four calls to each. These counts exclude initialization and transcript
work. They do not measure machine cycles.

`coreBatch` and `capturedCross` identify the computed cubics with
`gates.polys` for the registered circuit and completed auxiliary memory.
The registered gate driver below supplies those challenges.

#### Registered parent and child

Call `v13::gate::prove` with the slot and salt of the registration,
the parent bytes before the finish frame, `ForkFinish`, per-scalar
fuel and the registered circuit. Include the auxiliary bank, both
completed multiplicity rows and the result of `LookupColumns::build`
in `Circuit`. Supply a row for the balanced products and a reusable
gate table. Discard both scratch outputs on failure.

`forkFinishExact` covers the three variable-length counters and four
64-byte commitments in the finish frame. The driver reserves room for
up to 331 bytes of finish data and 247 bytes of seed request, response
and checkpoint framing. The parent buffer is consumed. The driver
returns only the child side of the detached fork.

`forkChildExact` matches `WhirForkVerifier.beginChild`. Lean generates
the six fixed byte sections for the registered profile. The service
check compares each with the Rust constants. With P bytes in the
finished parent, the seed input has P + 112 bytes and the checkpoint
input has P + 247. The typed extension identity starts a 1,595-byte
input, consumes zero words and hashes the 34-byte empty receipt tag.
Together these account for 2P + 1,988 absorbed bytes after domain
selection, seven oracle commands and 192 output bytes. The child
transcript has 1,716 bytes before the multiplicity claims.

#### Live gate transcript

The driver computes rotation and switching claims with `lookup_claims`.
The two weighted sums visit 1,534 and 255 entries respectively. Both
include the row pad and blind block. `liveDiagonalsExact` connects these
loops to the canonical words of `liveLookup`. The template supplies
the registration and equation positions. Its claim fields are replaced.

For a valid registration with separated lookup rows, `liveLookupCircuit`
proves that this replacement preserves the circuit and the decoded values
of both claims. The entire lookup record agrees with the original exactly
when both original claims were canonical. Replay of an existing proof
must use its actual claim bytes, since replacing a representative can
change the linear challenge.

The driver absorbs both claims in a single 125-byte frame and samples
the linear batching coefficient. Its request and receipt add 1,342 bytes.
The driver uses that coefficient to compute the initial gate claim and
retains it privately for the opening phase.

The driver absorbs the initial gate claim, draws eleven equality coordinates
and then draws ρ. A zero ρ aborts. Each cubic is absorbed with its
zero-based ordinal before drawing its challenge. The segment retains the
wire fields, challenges, updated transcript and eight-byte trial count.
Each draw uses one SHAKE stream for candidates and another for the
receipt digest. The receipt covers rejected and accepted words in order.
Fuel bounds trials separately for each scalar. For T trials in a
successful run through the gate terminal frame, the two streams per
draw return 8T + 24 × 64 bytes in total. This excludes the cost of absorbing the growing prefixes.

`gateSegmentLength` proves fixed growth of 33,086 bytes in the Lean
run after the linear draw. The thirteen gate messages account for 2,186
bytes. The 23 scalar requests and receipts account for 30,900. Including
the linear draw and multiplicity claims, this adds 34,553 bytes.
Rust reserves 37,690 bytes once to cover this growth, the root draw,
the cross frame and the beta draw. `gateFrameRun` connects the extracted
Rust frame writers to the initial, round and terminal messages of a completed
Lean run with the same observations.

#### Streaming scalar correspondence

The driver uses `kernel::live_scalar` for all 26 draws through beta. The extracted
loop holds four words and a cursor. It sends each raw eight-byte trial to
the receipt before checking whether the integer is below the Goldilocks
modulus. Completion on the last permitted trial succeeds. Exhaustion
with fewer than four accepted words returns no scalar and emits no digest.

`liveScalarExact` matches the returned value and complete observation log
to `WhirForkExecution.scalar` for a fixed world, arbitrary input and label,
the registered descriptor and sufficient machine-word capacity. For T
trials the successful log contains T + 3 observations with 8T + 64 output
bytes. An exhausted draw uses exactly the fuel allowance T and has T + 1
observations with 8T output bytes.

`LiveAbsorption` also accounts for the bytes supplied to the two streams
after domain selection. Given a prefix of P bytes and a label of L bytes,
the candidate stream absorbs P + L + 1,199 bytes. The receipt stream
absorbs 34 + 8T bytes, including on exhaustion. This counts each candidate
prefix once. It excludes domain setup, SHAKE permutation costs and field
arithmetic.

`StreamSpec` requires both streams to use the same domain and tracks
their input bytes and positions. `oracleScalar` instantiates the proof
directly for any Lean byte oracle. Rust instantiates the four operations
with SHAKE256. Tests compare the resulting transcript with the request
and replay machines and force rejections at the modulus boundary. The
SHAKE adapter remains outside the scalar theorem.

#### Equality point and nonzero masking scalar

The extracted `kernel::gate_seeds` appends the 74-byte y frame and runs
eleven equality draws followed by the masking draw. Each draw starts
from the previous receipt. Exhaustion ends this sequence immediately.
The mask is rejected exactly when all four canonical words are zero.
A zero mask has already incurred the full cost of its receipt.

`gateSeedsExact` preserves the result and log for any continuation after
this prefix. `gateSeedPrefix` connects the balanced row and initial claim
to `WhirHonestGate.generate`. On success the Lean continuation starts
with the same point, mask and transcript as the Rust cubic rounds. For
T attempted words the prefix adds 16,278 bytes to the transcript and
uses T + 36 oracle commands with 8T + 768 output bytes. Failure preserves
the log up to and including the stopping draw. With per-scalar fuel F,
both paths use at most 12(F + 3) commands and 12(8F + 64) output bytes.

The proof requires room for the transcript, a receipt input of 34 + 8F
bytes and a trial counter of up to 12F, all within `usize`. Rust checks
trial addition and returns failure on overflow. The theorem covers
registered circuit data and completed auxiliary memory.

#### Adaptive gate execution

`kernel::gate_rounds` absorbs each cubic with its zero-based ordinal,
draws the challenge and only then advances the claim and folds the
table. A failed draw returns before either update. After all eleven
rounds it appends the four terminal openings. Rust tests force exhaustion
at each of the eleven positions and check which updates ran.

`gateExecutionExact` connects the initial claim, seed draws, adaptive
rounds and terminal openings to `WhirHonestGate.generate`. At each step
the proof considers every possible completion of the sampled prefix.
The current arithmetic state must compute the same message for all of
them. After drawing the next coordinate, the proof restricts the
continuations to those beginning with that coordinate.

On success the decoded Rust gate proof is accepted by the Lean gate
verifier with the same final transcript and observation log. For T
attempted words the gate sumcheck adds 33,086 transcript bytes and
uses T + 69 oracle commands with 8T + 1,472 output bytes. On failure
the generator and extracted schedule stop with the same log. The
bounds then are 23(F + 3) commands and 23(8F + 64) output bytes. The
full theorem requires space for the transcript and receipt input,
and 23F must fit the trial counter.

`linearGateExecutionExact` composes the multiplicity frame and linear
draw with that sumcheck in one shared world. On success the full
segment uses T + 72 commands and 8T + 1,536 output bytes, counting
trials across all 24 draws. Failure preserves the stopping log with
at most 24(F + 3) commands and 24(8F + 64) output bytes. The proof
requires 24F to fit the trial counter and space for the transcript and
receipt. The driver rejects fuel below four before starting.

`forkGateExecutionExact` joins the fork and all 24 draws. On success
the prover and gate verifier prefixes have identical shared logs,
with T + 79 commands and 8T + 1,728 output bytes. The child transcript
ends at 36,269 bytes. On failure the fork adds seven commands and 192
output bytes to the bounds above.

#### Root folding and matrix openings

After the terminal frame, `gate::prove` draws the root coefficient and
retains it in the segment. The child transcript now has 37,623 bytes.
`rootExecutionExact` recovers the linear and root challenges in both
the honest generator and verifier, together with the same gate batch
and observation log. An exhausted root draw ends the prefix before the
matrix calculation.

The segment retains four sparse columns computed with the same equality
table used for the terminal frame. For each gate, `factor_columns` scales
the two lists of linear terms and four mask basis elements by that gate's
weight. It preserves repeated indices and excludes public constants.
`product_column` emits all four basis elements for every padded row.

The segment also derives two sumcheck columns from the mask offset
and the eleven challenges. For the constant block the evaluation
weight is one and the sum weight is 2,048. For each subsequent cubic
the evaluation weights are the challenge, its square and its cube.
The sum weight is 1,024 for each positive degree.

Supply the unweighted auxiliary terms in `Circuit.auxiliary` in the
same order as the gate terms in `Circuit.equations`. The last gate
selects both balancing blocks. The auxiliary ledger starts with the
negative basis at that gate's mask offset. The gate ledger starts with
the positive basis at four times its zero-based gate index. Then
`ledger_columns` multiplies each side of equation i by the linear
challenge raised to i + 1, starting with i = 0. An empty equation still
advances the shared power.

The segment borrows all four rows and both short lookup columns through
`Segment::open`. This ensures that the diagonal and cross openings use
the same inputs. It owns all eight sparse columns. The driver puts the three factor
columns and then both sumcheck columns after the auxiliary ledger.
The padded product follows the gate ledger.
Supply two reusable 32,768-cell scratch buffers. On success these hold
the folded auxiliary and gate weights. Discard both on failure.

For each group, `fold_columns` clears the output, starts with power one
and adds each term times the current power to its indexed entry. It
advances the power even for empty columns. Repeated indices accumulate.
An index of 32,264 or higher stops the operation before that write.
After the last column the driver installs the four quartic basis elements
starting at 32,264 for auxiliary and 32,276 for gate.

`foldColumnsExact` proves the final array equals the registered dense
weights for any initial scratch contents. `PackWork` counts all outer,
inner and blind installation iterations. For S total sparse terms across
both groups, the two folds perform S indexed updates, eight power updates
and eight blind writes. The first two categories use S + 8 calls to
`gate_product` in total. The two initial clears cover 65,536 cells.
Column construction has a separate cost. For G actual gates with L linear
terms across both factors, `factorColumnsExact` accounts for G iterations
and L + 4G inner iterations. `productColumnExact` covers 2,048 iterations
of four terms each. Each inner iteration performs one `gate_product`
and one vector push. This adds L + 4G + 8,192 of each operation and no
oracle calls.

`sumcheckColumnsExact` covers two initial blocks and eleven pairs of
three-block writes. Each of the 68 blocks takes four products and four
pushes. Including the eleven squares and cubes gives 294 calls to
`gate_product`, 272 pushes and no oracle calls for the two sumcheck
columns.

For N equations with E unweighted terms across both sides,
`ledgerColumnsExact` accounts for two four-word balancing blocks, N
power updates and E term writes. This takes N + E + 8 product calls,
E + 8 pushes and one quartic subtraction to form the negative unit.
There are no additional oracle calls. All counts exclude allocation
and vector growth costs.

`stageSparseCount` proves that S = E + L + 4G + 8,472 for every
choice of challenges, including zeros. The fixed contribution is
8,192 padded product terms, 272 sumcheck terms and eight balancing
terms. Combining the loop counts gives 2S + N + 30 calls to
`gate_product` for constructing and folding all eight columns. This
excludes the earlier equality table and subsequent matrix products.

`factorStageExact` proves the resulting lists match the registered order
of `WhirStageWeights.auxCols` and `WhirStageWeights.gateCols` given
the registered equations, matching gates, mask offset and equality
table, and lengths that fit `usize`.
`packedStageExact` passes both computed arrays to the next operation.
The driver retains the registration domain and fuel from the segment.
It runs `matrix_cross` and serializes the twelve off-diagonal values in
row order. The payload has a one-byte count and twelve 33-byte quartics.
The complete frame adds 439 bytes before beta. `betaExecutionExact`
connects these values to the honest wire for the registered lookup
and matching rows and columns.

`stageExecutionExact` continues the successful root prefix. The verifier
reads the Rust cross terms and the generator computes the honest cross
terms. Both reach the same beta, final transcript and shared log.

`liveStageExact` joins the claim calculation, fork, gate proof, root,
matrix and beta proofs. `LiveStagePath` records the balanced row and
the equality table retained from the gate proof. `liveStageUnique`
proves the path fixes the returned stage or failure. `Stage.claims`
contains the two canonical claim words used by the transcript.

For T total eight-byte trials, the costs include the fork and receipts.

| Through | Child bytes | Oracle commands | Output bytes |
| --- | ---: | ---: | ---: |
| Root coefficient | 37,623 | T + 82 | 8T + 1,792 |
| Stage beta | 39,406 | T + 85 | 8T + 1,856 |

If beta exhausts its fuel, the generator stops with at most 7 + 26(F + 3)
commands and 192 + 26(8F + 64) output bytes. The counter must fit 26F.
The service checker extracts the scheduler and arithmetic separately and
checks the Rust forwarding calls at the source boundary. The proofs
assume successful allocation, matching profile constants and the shared
oracle contracts. The caller supplies the registered circuit with unweighted
equations, completed auxiliary and multiplicity rows, parent prefix,
finish fields, registered tables, candidate shift slices and lookup challenges.
Their construction, the concrete SHAKE adapter and the remaining WHIR
opening phases are outside these theorems.

#### Terminal gate openings

Once all eleven gate challenges are available, pass them in transcript
order to `fold::gate_weights` with a reusable 2,048-cell scratch table.
The first challenge selects the low bit. At round i the first 2ⁱ entries
already hold the product of the earlier equality factors. For each old
entry w the upper half receives w times the new challenge and the lower
half receives w minus that product. `gateWeightsExact` proves the table
independently of its initial contents. There are 11 rounds and 2,047
inner updates, each with one quartic multiplication by a challenge
via `gate_product` with a zero addend and four base field subtractions
via `lane_mac` with multiplier −1.

Pass this table, the registered gates, the completed auxiliary memory
and the balanced row from `gate_claim` to `fold::gate_sent`. The four
canonical cells in wire order are the weighted left factor, right
factor, masked gate product and auxiliary pad. The caller must retain
the same inputs and use the actual challenges. The table and row are
ordinary buffers, so the function cannot check their provenance.

`gateSentExact` counts one iteration per real gate and one nested
affine update per term across both factors. Each gate uses four
quartic multiply-adds for the openings. Each affine term uses four
base field multiply-adds. The proof uses the zero extension of the
gate products and preservation of the padded cube by the correction.
This justifies skipping the unused suffix even though Lean sums the
third opening over all 2,048 positions. `gateBatchSent` and
`capturedCross` match the resulting cells to the honest batch and
the registered wire's `gates.sent` field. The cubic steps above use
the same challenges and auxiliary row.

#### Raw gate products

Call `fold::raw_gates(aux, gates, out)` with the registered circuit in
gate order. Each `GateExpr` starts with a quartic constant. Each term
contributes the quartic coefficient times one auxiliary word. Repeated
indices contribute separately. For every gate, Rust multiplies the two
affine values, adds four consecutive auxiliary words as a quartic pad
and writes four canonical words. It clears all remaining output words.
Discard the output on failure since earlier gates may already be written.
The bounds checks alone cannot authenticate a circuit description.

For G gates with T terms across both factors, the successful computation
takes T affine updates with four lane multiply-adds each, G quartic
products and G quartic pad additions. It writes 4G product words and
32,768 − 4G zeros. There is one final loop check per expression, one
for the gate loop and one for the suffix. This accounting excludes
constructing the circuit and allocating the term vectors.

`circuitWordsExact` constructs the Rust representation in Lean given
term counts that fit `usize`. `gateAffineExact` and `gateCellExact` track
the expression paths and masked values. `rawGatesExact` checks the
gate and suffix loop paths, and `rawGatesBank` equates all 32,768 output
words with the encoding of `WhirPbsWord.memory` for any initial buffer.
The extraction checker pins the quartic adapter to the same multiplication
and addition used by the registered Horner calculation. A Rust test
checks the result against schoolbook multiplication modulo X⁴ − 7.
Producing the registered gate records from the live Rust transcript
and auxiliary layout remains a separate integration step.

#### Gate row correction

The low-level routine `fold::balance_gate(aux, gate, mask, last_gate)`
corrects the raw gate products in place. Here `mask` is the auxiliary word offset of
the last gate's pad and `last_gate` is a zero-based gate index. A mask
above 32,260 or a gate index above 8,065 returns false and leaves the
row unchanged. These checks enforce the physical layout. The caller
must use the offsets from the registered circuit.

For each of the four limbs, the correction subtracts the auxiliary blind
word and the masked last gate word from the last gate's auxiliary pad
word. It writes canonical Goldilocks words to indices 32,276 through
32,279. The successful loop performs four updates and a final stop
check. The four updates use twelve row reads, eight calls to
`lane_mac` with multiplier −1, four canonicalizations and four writes.

`balanceGateReject` proves rejection preserves the entire row.
`balanceGateExact` proves the loop count and the resulting memory for
any circuit satisfying Lean's layout bounds. `balanceGateBank` identifies
the entire output array with the encoding of `WhirGateBalance.balanced`.
`capturedCross` uses that same array in the matrix calculation.

#### Replay accounting and wire checks

`replayCopiesBound` and `openedCopyBudget` have no collector state
correspondence premise. For any returning execution on an opened suffix
under the reservation contract, `ReplayCopies` records the answer vectors
passed to the collector. Their total length is at most the reply length
and their count is at most the number of commands debited. On success
both bounds are exact. Charging one unit per answer byte plus one per
debited command gives an upper bound of suffix length − 301 + initial
budget. The first 301 bytes are the first header and four roots. The
bound excludes the work of validating the frames, allocating memory
and executing the collector itself.

For any Rust byte slice, `validReplayExact` proves that `valid_replay`
accepts exactly the image of `encodeMany (splitBytes bs)`. It checks
the kind, label, both length fields and canonical chunk boundaries.
`replayRootsComplete` recovers the 256-byte root block of each encoded
record. In the reverse direction, `replayRootsSound` shows that every
successful `replay_roots` call yields the matching four encoded digests
and establishes the initial cursor invariant for the remaining answers.
The root block can be arbitrary. Verifying its cryptographic binding is
a separate operation.

The extracted `open_replay` checks the complete public prefix and copies
the root block into four fixed arrays. `openReplayTotal` proves rejection
or recovery in the original digest order for arbitrary byte slices.
`openBoundSound` derives `WhirHonestDecoderPublic.bound` and identifies
the exact replay suffix when the input encodes the parent transcript
and the expected prefix encodes the verifier's public envelope.
`openBoundComplete` gives the reverse direction for that layout.

`Packet::public_frames` reconstructs the registered profile prefix using
the two key root arrays, the registered pair, the claimed output, the
23 plan roots and the 2,048 canonical words of the final blind-rotation
accumulator. The accumulator precedes bias and key switching. The sender
can obtain it from `PublicKey::evaluate_with_accumulator` in one evaluation.
`PlanRequest::read_registered` rebuilds the prefix and passes it to
the extracted reader with the registered command limit. The caller is
responsible for supplying the correct accumulator and packet. This API
does not check that the accumulator follows from the input and key.

The service audit uses `V13PublicFixture.lean` to regenerate three fixed
sections from the Lean profile. The 981-byte `lead.bin` includes the
preamble, marker, frame header and setup fields through the first key
count. The 144-byte `middle.bin` separates the key vectors. The 1,089
bytes of `roles.bin` encode the 17 context digests and their count.
The integration test compares a complete 39,437-byte Lean fixture and
exercises the registered reader on changed inputs, roots and rows.

`publicBytesExact` proves the extracted Rust encoder emits exactly
39,437 bytes for arbitrary arrays of the registered widths.
`PublicValues` relates the three fixed sections, key roots, ciphertext
words, plan roots and accumulator to a typed header and body. Under
those conditions, `publicFramesExact` derives the length of the message
and equality to the Lean frame encoding. `registeredOpening` composes
this result with the extracted reader in both directions.

For traces with at most one such encoding per submission and none on
other events, `publicVolume` counts the emitted bytes, including work
on submissions rejected after encoding. `publicBudget` adds one unit
per byte to the service bill. With a bill of at most W and the established
check cap, `commandsWithPublic` bounds service commands plus emitted bytes
by 1,052,699 + W + 2,105,388 per successful installation + 39,437 per
submission. The coarser bound of 1,052,699 + 1,052,695 W still applies.
This accounting excludes allocator costs, temporary copies and CPU
instructions. The trace condition, adapter control flow, field
representation at the call site and the individual producer and
sampler implementations still require refinement.

`bodyRoundtrip`, `bodyRepack`, `fieldsRoundtrip` and `fieldsUnique`
relate the extracted Rust types to the Lean values under the stated
representation bounds. `profileSender` recovers fixed header parameters
for honest submissions. `acceptedFieldsFit` derives the proof vector
bounds from verifier acceptance. On a 64-bit target, `checkedPlan64`
proves honest reconstruction, acceptance and exact remaining command
budget given valid registration and a prior frame encoding that fits
in usize. `planRequestFault` connects accepted incorrect outputs to
the game failure event.

The byte readers and writers have tests. The typed proofs do not verify
their Rust control flow, allocation success or machine time. The design
still needs finite representations for the case, auxiliary memory,
encoded banks and seed, plus a concrete online verifier and honest sender.
The ROM bound applies to the interpreted kernel under the model
assumptions. It gives no security guarantee for
arbitrary implementations of the callback traits.

| Operation | Prepaid work | Commitment digests | SHAKE256 rate blocks for commitments |
| --- | ---: | ---: | ---: |
| Key initialization, once | 0 | 1,052,699 | 6,826,040 |
| New registration | 2 | 2,105,390 | 8,939,612 |
| Duplicate registration | 2 | 0 | 0 |
| Raw oracle read | 2 | 0 | 0 |
| Submission, including early rejection | 110,580,000,000,001 | 0 | 0 |

The last two columns count the six tree schedules and group bindings
only. A digest of an input of length m uses floor(m/136) + 1 padded
blocks for 64 bytes of output. Each submission permits up to
110,580,000,000,000 online commands. With prepaid budget W and I issued
packets, `commandBudget` bounds commitment digests plus raw calls plus
executed online commands by 1,052,699 + W + 2,105,388 I.
`slotsConserved` proves that I equals the decrease in vacant slots.
The bound in `capacity` therefore also holds with the configured slot
count in place of I. Limit the number of slots and raw input and
output sizes independently. The model does not price CPU cycles,
allocation, transform work or transport latency.

#### Fixed-budget error estimates

For a **fixed-budget error of 2⁻¹²⁸**, the following estimates apply.
At the same command allowance
q = 115,000,000,000,000, the earlier 80-bit proof charges about 46.71 bits for
a term linear in q. A single such term needs roughly 175 bits per
attempt to fit within 2⁻¹²⁸. Several terms share the total allowance.

| Contribution to the earlier 80-bit bound | Approximate negative log₂ at the allowance |
| --- | ---: |
| Authenticated chain, (q + 1) / 2¹²⁸ in `WhirBatchBridge.budget` | 81.29 |
| Ledger, q · 2³³ · n / p⁴ at n = 2⁹⁴ in `WhirLedgerCandidates.cost` | 82.29 |
| WHIR, q · `WhirCausalQueries.sumPrice 17` | 84.03 |
| WHIR with 18-bit grinding in place of 17 | 85.03 |

These are evaluations of individual proof terms using the Goldilocks
prime p. They give no lower bound on an adversary's success. The ledger
term can shrink when the actual circuit size is certified. A 128-bit
claim at this allowance also needs tighter authenticated-chain and WHIR
bounds or new parameters, followed by a fresh summation of all terms,
including the remaining q / 2¹⁶⁸ and q / 2¹⁷⁰ contributions. Increasing
the grinding setting by one bit only halves the WHIR term.

#### Which earlier oracle replies still matter for the public PBS claim?

Fix one public profile before preparation. It specifies the two lookup
setups, index, dimensions, grinding mode, profile digest and context.
The prover may choose the checked request, including its table, claim,
advice, layout, fields and installation flag, after seeing oracle
answers. The experiment checks one submission on that same oracle.

**WhirHonestJointSelection.sound** bounds the probability of a false
public PBS acceptance **and zero shared scalar bytes** by **7 / 2⁸³**.
This is a joint probability. Conditioning on zero overlap would require
accounting for the probability of that condition. The theorem counts
up to 2⁴⁶ retained preparation commands, which includes every run with
at most 2⁴² total commands. It counts reads and hashes outside the scalar
domain. It drops start markers and permits arbitrary finite preparation
inside that domain.

A shared scalar byte is an oracle position in the scalar domain read by
both preparation and the selected audit. The domain conservatively
includes every stream key for this profile with a zero-headed transcript
prefix and a label matching the later scalar frame test. A digest shares
positions with the first 64 bytes of its stream. Reads of disjoint
positions in the same stream create no overlap.

* `WhirHonestJointFrames` excludes all nonce and coset requests from
  this domain. The coset request encodes 8 times its count, so the low
  byte cannot equal the scalar field count 4.
* `WhirHonestJointTrials.machine` accounts for the four WHIR trials at
  first exposure on the combined history. Nonce and coset replies may
  influence the choice of request and be reused during verification.
* `WhirHonestJointRouting.priced` runs the prover unchanged and packs
  the selected collector into one read per distinct stream. The total
  allowance for preparation, collection and verification is
  181,000,000,000,000 commands. `WhirHonestJointPrice.full` verifies
  the numerical bound.
* `WhirHonestJointSelection.independent` replaces only the preparation
  scalar replies by an independent tape. The audit still sees the real
  oracle. Averaging over replacement tapes gives the baseline above.

For arbitrary overlap, `WhirHonestJointSelection.soundWithReuse`
suffices if the gain from sharing scalar replies is at most **2⁻⁸³**.
For each failing audit log, compare the probability of selecting it
when all its bytes are imposed with the probability when only its
non-scalar bytes are imposed. Weight each positive increase by the
log's original probability and sum. The uniform bound on this sum
**remains open**. The row guard cannot enforce this condition. A prover
can compute Fiat–Shamir challenges itself before choosing what to submit.
No Rust or wire-format changes are required for these results.

#### Separately installed package with unrestricted collection

`WhirHonestStreamInstalled.registered` bounds the probability that the
installed package accepts without certifying every registered PBS claim
at its returned parent by **2^-81**. The proof reconstructs the
installed assignment on the same oracle using `exactState`. It works
even when that assignment differs from the transcript selector's choice.
The public output bound follows from registration of the input claim.

The extra parent-root pass costs E ≤ 2^16 commands. The stream bound
2R + 14 + 2N + E + B still fits 110,580,000,000,000 on acceptance.
This covers all sampler retries. The dimension and stage length
restrictions in `smaller` and `tighter` are unnecessary for this result.

`WhirHonestStreamSelection.installedOutput` and `selectorOutput`
give **2^-81** each after the capacity check. On a shared oracle,
`either` bounds the probability that at least one of these two checks
accepts a wrong public output by **2^-80**. This union bound requires
no independence. For either unguarded audit, `integer` translates a
bound a / 2^b into the exact test count × 2^b ≤ a × 256^width for
its flagged logs.

The earlier retry-cutoff estimates remain available for comparison.

`WhirHonestWideInstalled.output` bounds the probability of incorrect
acceptance for the separately installed package by **2^-79**. It
removes the Q_inst ≤ 2^46 premise of the earlier window argument.
The proof uses the installed package's own transcript. It does not
require that the selector and installed package agree.

If the first group includes the gate row, the collector computes a
preliminary root before the final root. This costs E ≤ 2^16 extra
calls. Otherwise E = 0. With positive retry cutoff k, the collector has
allowance M(k) + E. The probability of exceeding this allowance is
at most (M(k) + E) × loss(k). The proof charges every overrun, including
one followed by acceptance. With k = 8 the accepted stage inequalities
give M(8) + E + B ≤ 17 × 2^44. `WhirHonestWideInstalled.precise`
retains **3 × 2^-81** before rounding to 2^-79.
For rL + rR ≤ 1,199,467,160,535, `WhirHonestWideInstalled.tighter`
gives **2^-81** using the smaller analysis window of 19 × 2^42.

`WhirHonestWideInstalled.threshold` gives the equivalent integer
inequality for the flagged logs of the installed audit. For checked
tables, `WhirHonestWideSelection.installedOutput` and
`WhirHonestWideSelection.selectorOutput` each give **2^-79** after
the capacity check, without a caller-supplied placement proof or a
stop at 2^46 calls. Each bound concerns one experiment and includes
acceptance in the event.

`WhirHonestWideRelease.output` also gives a size-dependent bound.
For each positive k, it uses the joint command count M(min(F, k)) + B,
keeps B for the linear challenge window and adds the collection tail
only if F > k. Since every k bounds the same event, the infimum of
these bounds is valid. The proof charges cache stability and digest
collisions once for reconstruction and all four fold checks. It keeps
the adaptive query, out-of-domain and sumcheck terms separate until
the final calculation.

### Remaining Rust correspondence

The script checks the enclosing call sites and closure bodies textually.
Lean models the closures. Extraction uses a reduced `Field` interface
with the Rust Goldilocks implementation of `canonicalized`. The
conversion proofs cover the base field only.
The registration theorem constructs readers for the supplied inputs.
The connection from the full Rust caller to those inputs remains open,
including the projection of stage fields, transcript replay and
the equation list used by the registry. The schedule projection is
textual. The generic reader still needs the matching plan. The scalar
inverse proof uses functional buffers and the Solinas multiplication
model for normalization. Rust memory access, SIMD dispatch, the link
from Rayon to the whole-chunk permutation and the refinement of the
Rust final-cube loops to the functional model remain open. The script checks
the enclosing call to `checked_lift_offsets`, callback wiring and uses
of the returned offsets textually. Matching these call sites,
the incoming cursor and the profile to the Lean inputs remains open.
The command bound `q ≤ 2^46` concerns the primary oracle machine. A count of
matrix queries does not measure that budget. The full Rust proof parser,
serde implementation and honest acceptance remain separate obligations.

### Timing cost for early seed queries

`WhirSeedTiming.late_bound` proves, for any `l ≤ 32`,

```text
law late ≤ q² / 2^256 + q² / 2^(8*l)
```

The first term covers naming a full seed in a PoW request before the
seed input has been touched. The second covers two distinct touched
inputs sharing their first `l` bytes. Both charges apply across all
four rounds and all nonces together. `WhirSeedTiming.domain` checks
the actual seed and query encodings at counts 106, 78, 47 and 34.
Taking `l = 32` works for arbitrary read offsets and lengths.

At `q ≤ 2^46`, `WhirSeedTiming.full32` bounds timing loss by
`2^-163`. No extra term for incomplete reads or missing scalar
observations remains. `WhirSeedTiming.sum_bound` adds the sum of
the prefix disagreement terms to this value. Under the conditional
disagreement bound above, `WhirSeedTiming.rate` bounds the reader
risk by `2^-163 + 4 * ε`. These are components of the extraction
bound. They do not certify a concrete end-to-end security level.

### Checked Goldilocks domain

`WhirConcreteDomain.machine` instantiates the generator for the
17-bit domain under either grinding profile. For the existing
`q ≤ 2^128` query limit it adds the following reader cost to the
other terms of `WhirReaderRisk.machine`.

```text
2 * q² / 2^256 + sum over slots x of WhirPrefixRisk.pair(x)
```

The theorem requires the registered stages, the two sources and the
machine link. It takes no separate generator, timing, reader or
conditional disagreement hypothesis. The sum still needs a useful
numerical bound before drawing a concrete security conclusion.

A local probe of `Goldilocks::get_ntt_root(17)` in a locked release
build returned `9306717745644682924`. The constructor in
`pcs/src/whir.rs` squares it once to get `12380578893860276750`.
Lean checks the first literal against the existing root tower, the
squaring, the exact order of the result, the half-power identity in
the extension field and the repeated squarings for later domains.
The native plan and cache returning this literal remain outside
the arithmetic proof.

The input types already fix the round counts, block widths and polynomial
sizes. The base rows, mask and extension blocks use positional lists.
`WhirProofProgram.positions`
and `WhirProofRounds.position` derive strict query ordering and the
required lengths from successful checks. At each requested position the
decoder returns the corresponding list entry without using its default.

The model uses mathematical field comparisons. Equivalence to Rust,
including parsing, rejection paths and the full sequence of oracle
observations, is a separate obligation.
The link from PCS output wires to the registered equations remains open.

### Quartic challenges and sumcheck

`WhirGoldFour` proves irreducibility of X⁴ − 7 over Goldilocks, constructs
the power basis and checks the cardinality against `goldExt4Size`. Its
`conditional_uniform` theorem uses the native field-vector collector.
For a finite byte budget the event probability is the uniform probability
times the probability of completing all requested coefficients. The
`eventual` bound allows arbitrary retries on that stream.

For each prefix, `schedule_search` lets the machine select a field phase,
a claim, two quadratic messages and up to N pairs of live blocks.
It checks the sent message's Boolean sum against the claim. At the first
positive read of the selected stream, the probability that a false claim
becomes correct at the sampled point or that unequal blocks collapse in
one folding layer is at most (2 + N) / |F|. The proof counts both events
on the same scalar. It includes block collisions when the claim is true.
With N at most 2¹⁹ in these schedules, the bound over Q observations is
Q × 2⁻²³⁶. The shared-oracle ledger below also covers an unqueried output.

### Shared SHAKE and prequeries

`WhirSharedMachine.simulation` translates a digest request to a read of
bytes 0 through 63 at the same full input. At every observation budget
the translated machine preserves the returned value or suspended state,
the original request tags and the observation count. A digest request or
a positive read at any offset exposes the input. Starts and empty reads
leave it unexposed.

`typed_schedule` covers the scalar request labeled
`WHIR sumcheck alpha v1`. The request binds the scalar kind, extension
kind, quartic basis table, modulus and four coefficients. Lean checks
the basis descriptor against multiplication in the quartic field. Fixed
request framing lets the proof recover the preceding transcript bytes
from the stream input. The event uses the scalar assembled from a
completed typed request, with no fixed cap on rejected draws.

For a fixed profile and a fixed function assigning one comparison to
each preceding transcript, a machine may select its output transcript
after Q mixed observations. The chance of a false checked claim becoming
correct or unequal blocks collapsing is at most (Q + 1) × 2⁻²³⁶ under
the schedule's block limit and nonzero inverse points. The proof charges
any queried input on its first exposure. The extra term covers an output
input that was never queried. This bound allows prequeries, partial reads
and digest probes, including multiple accesses to the same input.

### Candidate comparisons in the security ledger

`WhirCandidateLedger` combines the shared-SHAKE result with the classical
Protocol 13 and 14 error budgets. It enumerates every polynomial accepted
by each of two prefix-dependent predicates, each with at most 2³⁶ solutions.
The certificate constructor gets this cap from the domain sizes and
`WhirTaylor.gold_list`. For every received word at distinct evaluation
points, `all_listed` constructs a predicate using the configured
agreement fraction and message dimension. It proves slot coverage
for all 17 schedule entries. The final auxiliary constructor also has
the tighter bound of 163. No additional list completeness assumption
is needed. The candidate pair can be selected after the challenge.

The sums of the configured folding factors give 17 scalar checks for one
pass over the Protocol 13 schedules and 27 for Protocol 14. For positive Q,
the following inequality covers up to 32 such checks, each with its own
output transcript and one comparison per ordered candidate pair.

    32 × 2⁷² × (Q + 1) × 2⁻²³⁶ ≤ Q × 2⁻¹⁵⁸

Theorems `p13` and `p14` show that adding 2⁻¹⁵⁸ to the respective original
error budgets keeps both below the 2⁻¹²⁹ cutoff. This is a conservative
additional charge. It requires no independence between checks.
The `candidate_ledgers` test verifies the same arithmetic for the experimental
17-bit Protocol 13 schedule and the 122-query no-grinding schedule.
`checked_work` gives the conditional 128-bit work bound for a fixed
machine and initial state, including Q = 0 under the no-immediate-acceptance
condition. Its `Local` hypothesis asks for deterministic counts on each
negative prefix, excluding flips covered by the candidate events. Fresh
coordinates exclude all prior reads, including overlapping hash probes.

The concrete verifier still needs to identify the comparison data from
the preceding transcript and pair, map its executions to the modeled
checks, prove that actual losses are covered and discharge the residual
counts. The arithmetic alone does not justify changing default parameters.

### Remaining obligations

The earlier `WhirCandidateLedger` and `WhirMachinePrefixes.Checks`
approaches still require a false-claim invariant. The separate
`WhirFinishedAudit.verified` result above proves the two measured
circuit identities for its extended verifier. For canonical PBS, the
Lean compiler establishes registration. Applying the result to Rust
requires matching the actual layout to a registered circuit.
Rust serialization, acceptance and work accounting still need to be
connected to the Lean program. In particular, the extra checks need
a justification for the deployed verifier. A physical hash-call budget does not
automatically bound Q. The proofs assume ideal oracle outputs and
do not establish hiding, simulation or quantum security.

## Reproduction

From HasteBoots, run the same release build on each source revision. Use
`--pow17` only on the updated revision.

```sh
cargo build --locked --release -p vfhe --example native_whir_pbs_benchmark
export RAYON_NUM_THREADS=16
target/release/examples/native_whir_pbs_benchmark
target/release/examples/native_whir_pbs_benchmark --zk
target/release/examples/native_whir_pbs_benchmark --pow17
```

## Compatibility checks

The targeted Rust suites passed 124 PCS tests, 12 sumcheck tests and 11
packed WHIR integration tests. Four profiling tests were ignored. An
isolated comparison reused the seeded N=32, LWE=21 Goldilocks extension
degree four integration fixtures. All four Protocol 13 NAND input pairs
produced identical proof bytes across revisions and thread counts (1 and
16). For Protocol 14, fresh masks make the bytes vary even on a repeat of
the baseline. Both revisions decoded and verified the other revision's
proof for the (1, 1) fixture.

## Native measurements

These whole-program measurements predate the ranked query change.

Medians of five runs per configuration on an Intel Core i9-9900X, 16 Rayon
threads, native release builds, SHAKE256-512, N=1024, LWE=728, width 4,
106 initial queries. Baseline and updated execution order alternated by
trial. Each invocation produced a proof, decoded it and verified it.

| Protocol and build | Prove (s) | Role 0 opening (s) | Verify (s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: |
| 13 baseline | 2.65 | 1.01 | 0.04 | 2832.9 |
| 13 updated | 2.62 | 0.99 | 0.04 | 2808.2 |
| 13 updated with 17 bits | 2.62 | 0.98 | 0.05 | 2806.0 |
| 14 baseline | 3.27 | 1.17 | 0.08 | 3072.0 |
| 14 updated | 3.21 | 1.09 | 0.08 | 3041.1 |

Protocol 14 improved in all five pairs. Protocol 13 improved in three
pairs, tied in one and regressed in one. Its small median change is
inconclusive. The 17-bit option did not improve the median further.
These measurements cover the combined changes. They do not isolate the
effect of each optimization. Local raw results are in
`target/performance/round7-exploration/paired.csv` and `paired.log`.
