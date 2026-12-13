# Provenance and scope of the extraction

[Research overview](../README.md) · [Foundations](FOUNDATIONS.md) · [Coverage](COVERAGE.md)

## Relationship to the historical project

This repository starts a separate local history for the research following
Jason Davies's [The Euclidean algorithm is not optimal among uniform processes](https://hexagonmath.org/2610.00604v1).
The historical [`v1.0` tree](https://github.com/jasondavies/euclid-uniform-processes/tree/v1.0)
and its manuscript, comparator configuration and verification record
belong to `euclid-uniform-processes`.

| Reference in the original repository | Object |
| --- | --- |
| Annotated tag `v1.0` | `1c0ab420f3013d02eba5caaa004ac4c6bee95e4c` |
| Commit referenced by that tag | `2548681524c7d0d606fa3a4cff00b495157e948f` |
| HEAD when the working sources were copied | `cc274d761e8ae20d2ccbfb522033cab6c0f6bd29` |

The starting material included **uncommitted work** in addition to that
HEAD. Those object IDs do not identify the new manuscripts or their Lean
proofs. The new repository contains its own complete sources, pinned
dependency manifest, generated indexes, checks and expected results.
It has no submodule or build dependency on the historical repository.

The [historical verification record](https://palomar-registry.org/entry?id=PALOMAR-2026-10-23-000012&version=2)
cited in the preprint applies to that earlier work. No third-party
certification is claimed for this extraction. The new verification
uses [Lake and proof exports](VERIFICATION.md).

## Material included

* The entire `ShortGCD` library from the working sources, with a new
  root and additional proofs. The namespace is retained so theorems and
  saved proof scripts remain recognizable. Some declarations have been
  strengthened or moved. [Theorem index](THEOREMS.md) and
  [direct imports](DEPENDENCIES.md#direct-imports) describe this version.
* Nine later manuscripts on deterministic gcd, packed divisors,
  fixed-register nondeterminism, certificates, Lucas inputs, search,
  shared subtrees, recursion and marked trees. Each was edited and
  rebuilt for this project. The historical uniform-process paper is
  cited separately.
* Seven revised reading and research notes in [paper](../paper/).
  The notes retain alternate arguments and give context for estimates
  that have since been sharpened.
* The certificate planner and benchmark, earlier computational checks
  and additional independent checks for new results. Expected results
  are in [validation](../validation/). The project-wide driver replaces
  the earlier release-specific instructions.

## Consolidation of research

| Paper or supplement | Source of the development |
| --- | --- |
| [Deterministic gcd](../paper/seeded-gcd.pdf) | The extracted version includes exact [coefficient rows](../ShortGCD/Acceleration/Coefficients.lean), [operand and work bounds](../ShortGCD/Acceleration/Operands.lean) and a [real-logarithm proof](../ShortGCD/Acceleration/OneThreshold.lean) of the one-threshold estimate. The [clock](../ShortGCD/Deterministic/Grid.lean) permits arbitrary terminal indices. [Setup](../ShortGCD/Acceleration/Initialization.lean) generates the fuel from one counter. |
| [Search under randomization](../paper/remainder-search.pdf) | Section 6 now has stronger finite inequalities and a formal treatment of measurable tapes and finite decision trees in [Tape](../ShortGCD/Search/Tape/) and [Batch](../ShortGCD/Search/Batch/). |
| [Circuit transfer](../paper/parallel-arithmetic.pdf) | A residue circuit construction, an integer program simulation and a conditional depth bound in [Parallel](../ShortGCD/Parallel/). The [TC](../ShortGCD/TC/) library supplies the converse and the family equivalence. The shared [descent](../ShortGCD/Packed/Contraction.lean) and [recurrence](../ShortGCD/Packed/Recurrence.lean) accept both shortening rules. |
| [Parallel Bézout coefficients](../paper/parallel-bezout.pdf) | [Bezout](../ShortGCD/Bezout/) extends the cancellation argument to linear forms and proves a many-input circuit bound and a signed certificate. The gate construction uses the same library as the circuit transfer. |
| [Multiplier steps](../paper/multiplier-steps.pdf) | A new two-value model derived from the cancellation in packed divisors. [Pivot](../ShortGCD/Pivot/) develops the reverse count, an upper construction preserving coprimality and matching hit bounds. |
| [Relative slopes](../paper/lower-bounds.pdf) | The grid and relative-slope files, extended with an adaptive moment estimate and a formalization of backward substitution, cumulative losses and recency in [Recent](../ShortGCD/Recent). |
| [Closure and lookup](../paper/closure-and-lookup.pdf) | Earlier radix construction extended by a faster recurrence and a Pell lower bound in [Depth](../ShortGCD/Depth/). |
| [Register hierarchy](../paper/register-hierarchy.pdf) | The partial forest and size development completed with a numerical realization and exact cost transfer in [Hierarchy](../ShortGCD/Hierarchy/). |
| [Six moves](../paper/six-moves.pdf) | The exploratory quotient transfer, six-move capacity and grid arguments reorganized in [Modulus](../ShortGCD/Modulus/), including composite first inputs. |
| [Quotient histories](../paper/quotient-chains.pdf) | The chain note and harmonic count extended to a common cut, rank costs, a factorial bound for distinct expressions and a simultaneous quantitative obstruction in [Counting](../ShortGCD/Counting/). |
| [Two-register generation](../paper/two-register-generation.pdf) | The two- and three-register examples extended with a path characterization, an almost-all lower bound, prescribed widths and a bounded-quotient construction in [TwoSlots](../ShortGCD/TwoSlots/). |
| [Discrete moments](MOMENTS.md) | Local slope and Pierce calculations and a finite version of the majority reduction, together with the weighted obstruction from packed divisors in [Supplement](../ShortGCD/Supplement/). |

The selection is a research edition. The earlier project retains its
exploratory workspaces, superseded prototypes, scratch traces, local
build products and the Palomar challenge with its intentionally
incomplete statements. None is needed to verify this library.
Experimental claims that are used here have reproducible checks in
the [target catalog](../validation/catalog.json).

## Authorship and review

The [Main Conjecture paper](../paper/seeded-gcd.pdf) and
[packed-divisors paper](../paper/packed-divisors.pdf) use the
[Jason Davies](https://orcid.org/0009-0009-2264-445X) byline.
The [Main Conjecture disclosure](../submission/hexagon/seeded-gcd.md)
describes the role of GPT-6.3-Astra through Codex in the mathematical
development, Lean proofs and writing. The contributor reports that
no part has been checked and understood by a human. The
[packed-divisors disclosure](../submission/hexagon/packed-divisors.md)
is separate. Each form sheet reproduces the corresponding manuscript's
provenance statement.

The remaining manuscripts are AI-assisted drafts for independent review
and use the project name. The earlier preprint's authorship declaration
and registry comparison apply to that preprint alone. The dates on the
manuscripts identify this research edition. Checks run here do not
establish human understanding, peer review or acceptance.

The original code license is retained in [LICENSE](../LICENSE). External
papers and books are cited through links and bibliographies.
