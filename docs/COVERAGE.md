# Mathematical scope and formal coverage

[Claim map](CLAIMS.md) · [Theorem index](THEOREMS.md) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

## How to read the audit

Start with the [claim map](CLAIMS.md) for the **numbered results**.
It records the status of every theorem, lemma, proposition and corollary
in the TeX manuscripts, including appendices. For each one compare the
quantifiers, initial data, allowed operations, cost convention and
conclusion with the linked Lean types. The labels have the following
meaning.

* **Lean** covers the statement in the indicated model, sometimes by
  equivalent integer inequalities, elementary substitutions or a
  combination of results. A paper may give a different proof.
* **Mixed** identifies an additional written deduction, a separate
  implementation argument, a change of model or a stronger statement
  than the one formalized.
* **Written** relies on the manuscript for the argument. These claims
  require review even after all scripts succeed.

The status of a paper's main theorem does not transfer automatically
to every intermediate estimate. Conversely, a more general written
lemma can have a narrower application proved directly in Lean.
The [claim ledger](../validation/claims.json) records the editorial
judgment. Mechanical checks locate the cited results, verify the import
closures and require all cited theorem and lemma names to appear in the
paper's full replay selection. They cannot establish that an informal
model is faithfully represented by a Lean type.

## Programs and certificates

* **[Deterministic gcd](../paper/seeded-gcd.pdf).** The fixed finite
  program, all-input correctness, reduced-size bound, Euclidean
  comparison, recursive refutation and transition estimates are in Lean.
  The [small instruction set](../ShortGCD/Primitive.lean) has no arithmetic
  constants. Execution fuel is a bound supplied to the semantics. It
  cannot be read by the program. The proofs include the cost of finding
  a starting interval. The [independent-row argument](../ShortGCD/Acceleration/Operands.lean)
  tracks the actual expression trees. The [reserve](../ShortGCD/Acceleration/Guard.lean)
  uses the paper's real prefix bounds. The [finite-set result](../ShortGCD/Acceleration/SparseList.lean)
  charges only new operations, and the [small-gap result](../ShortGCD/Acceleration/ClosePoints.lean)
  includes the unit endpoint. The [threshold estimate](../ShortGCD/Acceleration/OneThreshold.lean)
  applies to all contiguous parts. [OneLayer](../ShortGCD/Acceleration/OneLayer.lean)
  includes arbitrary initial clock indices and simultaneous operations.
  [Renewal](../ShortGCD/Acceleration/Renewal.lean) keeps every scaled copy
  synchronized. [FiniteControl](../ShortGCD/Acceleration/FiniteControl.lean)
  encodes the branch labels, and [LinearParameters](../ShortGCD/Acceleration/LinearParameters.lean)
  includes any fixed family of nonnegative linear combinations.
  [Initialization](../ShortGCD/Acceleration/Initialization.lean) proves the
  two phases with just one initial unary counter. The register statement
  for the full algorithm eliminates the unary counters.
  The appendix on simpler deterministic and randomized searches is
  written. Its probability calculation is separate from the deterministic
  theorem. The [guide](../paper/deterministic-proof.md) also discusses an
  alternate implementation and the distinct one-pass and two-pass
  streaming statements.
* **[Fixed-register nondeterminism](../paper/fixed-register-gcd.pdf).**
  One program works for all requested savings under minimum successful
  cost. Every converging computation returns the gcd. In the guarded
  version every branch terminates, and the fast bound still concerns a
  best branch. The transfer theorem includes the seven extra registers.
* **[Exact certificates](../paper/remainder-certificates.pdf).**
  The classification, comparison and program costs are pointwise. The
  program attaining a minimum may depend on the input. The
  [marking proof](../ShortGCD/Residues/Marking.lean) shows that forcing both
  inputs supplies its own zero test. [The note on decision costs](../paper/exact-certificates.md)
  spells out the distinction between the predicate requiring positive
  inputs and `Nat.Coprime`. Cost counts facts, with tests free.
* **[Fibonacci and Lucas pairs](../paper/lucas-gcd.pdf).** The bound
  includes the deterministic search and does not assume that the index
  or the common multiplier is given. The exact generation thresholds
  concern a single pair. Parallel rounds extend a set of available
  values. They charge no work for the other calls in that round.
* **[Search](../paper/remainder-search.pdf).** The promise is an upper
  bound on generation cost. Deterministic minimax and counting results
  include the zero-budget case where appropriate. The
  [randomized lower bound](../ShortGCD/Search/Tape/Random.lean) grants
  a success at the deadline and uses measurable outcomes on arbitrary
  probability spaces. The [optima](../ShortGCD/Search/Batch/Objectives.lean)
  require an actual correct return. A common bound on all truncated
  expectations represents a finite expected-cost bound. The formal
  model is a policy on the full history, with a proof translating
  [finite decision trees](../ShortGCD/Search/Batch/Correspondence.lean)
  into such policies. The [limiting constants](../ShortGCD/Search/Batch/Limits.lean)
  cover both observation models. The [leading constants](../paper/shared-subtrees.pdf) are
  a separate written development. The finite recurrence and symbolic
  Airy calculations provide checks of examples and expansions only.

## Generation, depth and lower bounds

* **[Packed divisors](../paper/packed-divisors.pdf).** The unrestricted
  upper bound, the reduced version and the single-graph counterexample
  are proved in Lean. All numbered claims have Lean counterparts,
  including the multiplier list for arbitrary real slopes, the
  fifteen-operation computation with five fixed constants and the
  disjoint pairs from arbitrary separated sets. The natural-number
  startup and descent statements give explicit call bounds. The counting result in
  Section 7 also has a formal proof via the sharper frequency charge.
  The direct proof using harmonic sums is given in the paper.
  The [distributional corollary](MOMENTS.md)
  counts only optimal productive hits for its lower estimate.
* **[Circuit transfer](../paper/parallel-arithmetic.pdf).** The
  [depth implication](../ShortGCD/Parallel/Depth.lean) is conditional
  on a lower bound for unrestricted generation. The proof uses
  one fixed circuit at a time and permits any valid answer to the
  [approximation problem](../ShortGCD/Parallel/Channels.lean).
  The [five-layer conversion](../ShortGCD/Parallel/Binary.lean),
  [integer program](../ShortGCD/Parallel/StraightLine.lean) and
  [Euclidean update bounds](../ShortGCD/Parallel/Continuants.lean)
  are formal. Every numbered result has a Lean proof. The
  [converse](../ShortGCD/TC/Converse.lean) includes separate proofs
  of [iterated multiplication](../ShortGCD/TC/Iterated.lean) and
  [division](../ShortGCD/TC/Division.lean). The
  [family comparison](../ShortGCD/TC/Families.lean) assumes the same
  circuit width bound for all inputs of a length. Bit-time accounting
  and conversion from ordinary circuit conventions to rows are
  written deductions. The simulations allow nonuniform constants.
* **[Parallel Bézout coefficients](../paper/parallel-bezout.pdf).**
  All numbered results have Lean proofs. A [single table](../ShortGCD/Bezout/Tables.lean)
  covers all relevant moduli and linear forms simultaneously. The
  [signed output](../ShortGCD/Bezout/Report.lean) includes a success
  bit for every setting of the random bits. The proof treats zero
  and empty inputs and checks [both binary layouts](../ShortGCD/Bezout/Layout.lean).
  The [width and depth estimates](../ShortGCD/Bezout/Main.lean) apply
  to nonuniform circuits, with the table either hardwired or supplied
  as variable bits. Probability here is counting on finite sets.
  The claims do not include a deterministic table generation time.
* **[Multiplier steps](../paper/multiplier-steps.pdf).** The [Pivot
  library](../ShortGCD/Pivot/) proves the finite bounds for an adaptive
  path and a prescribed sequence, the two lists giving short paths,
  and the variant that first changes the divisor. The asymptotic
  orders follow in the text from inequalities in binary lengths.
  The procedure counts a multiplication, remainder and cancellation
  together as one step. Its backward argument allows arbitrary decoders
  satisfying the recovery conditions. It does not bound unrestricted
  computations with access to old operands.
* **[Histories and divisor ranks](../paper/quotient-chains.pdf).**
  The product bound charges one compatible pair of descriptions.
  The formal proof counts distinct syntactic expressions even with
  unlimited repetitions. It covers the factorial estimate, the
  asymptotic budgets for general and exponential families, and the
  tradeoff on all competing programs at once. The latter is stated
  in natural units in [Profile](../ShortGCD/Counting/Profile.lean).
  The weighted forward and backward bounds cannot yield
  the proposed unrestricted per-graph power saving. The last-operation
  claim for shifted primes is formal. The size estimate for that family
  is a separate written use of [prime distribution results](SOURCES.md#arithmetic-and-storage).
* **[Relative slopes](../paper/lower-bounds.pdf).** The formal proofs
  include the finite exceptional count and uniform per-denominator
  consequence, the adaptive moment estimate, backward substitution and
  the width bound with cumulative losses. The last two theorems in
  [the recent-values development](../ShortGCD/Recent) use integer
  remainders and give logarithmic cost for descent to the gcd outside
  a power-saving exceptional set. This requires strict descent and the
  three most recent values. Three unrestricted registers can retain
  older values. The Lean parameter `w` counts slots other than the
  divisor. Its logarithms in this development are natural.
* **[Six moves](../paper/six-moves.pdf).** The interval restriction,
  move costs, strict positivity, arbitrary target sets of the indicated
  size and conditioning on coprimality are part of the statements.
  The transfer to real quotient crossings is for general fixed graphs.
  The capacity estimate used with it is for the six moves. The grid
  argument applies to composite as well as prime first inputs.
* **[Two registers](../paper/two-register-generation.pdf).** The
  almost-all result concerns schedules on two live slots even with free
  input reloads. The path equivalence is formalized for every positive
  target below the smaller input and every set of protected inputs.
  The individual separations distinguish zero reloads, one last read,
  unlimited reads, a third register and unrestricted parallel closure.
* **[Register hierarchy](../paper/register-hierarchy.pdf).** The
  construction controls every schedule through a finite horizon. It
  realizes exact minima for all the widths on the same input. A
  capacity counts live numbers and permits overwriting an operand.
  Neither the symbolic table nor the CRT realization gives a lower
  bound on every unrestricted graph at a fixed bit length.
* **[Closure and lookup](../paper/closure-and-lookup.pdf).** These
  stages allow additional integer operations and constants. The Pell
  lower bound applies even to the full integer closure. The lookup
  construction charges arithmetic depth with free tests and selection.
  The formal syntax allows nested conditionals in operands and tests.
  The embedding preserves the depth of the constructed tables.
  Statements about a single term for a given finite square allow the
  term to depend on the square. The paper explains how to pass from
  the integer inequalities to numerical limiting coefficients.

## Expressiveness

* **[Recursion](../paper/recursion-over-remainders.pdf).** The explicit
  separation, its Boolean and selector versions, the numerical space
  theorem and unary elimination are formalized. The comparison between
  the book's full pointed vocabulary and the finite syntax in Lean is
  made in the paper.
* **[Marked trees](../paper/marked-trees.pdf).** The domain is a total
  pointed structure with exactly one mark per tree. The lower bound is
  for deterministic programs in the specified syntax and includes the
  saved-register stack. The manuscript describes how to compile the
  register expressions of the book into that syntax.

## Supplements and evidence

The [foundations note](FOUNDATIONS.md) describes the earlier
certificate models, refutations, finite program family and examples.
The general theorem identifying a best uniform process is cited
externally. The [moment note](MOMENTS.md) distinguishes the valid
conditional reduction from the false distributional bound. The other
Markdown notes are reading aids and extended arguments. Their prose,
unnumbered computations, historical comments and open questions have
no blanket Lean status. The checks are deterministic at the recorded
settings. Numerical searches do not certify universal quantifiers.

The local verification covers the pinned Lean sources, the exported
terms and their dependencies, the recorded computational outputs and
the integrity of the documentation. It cannot establish priority or
novelty, substitute for mathematical peer review, or verify the output
of every possible Lean toolchain or typesetting engine.
