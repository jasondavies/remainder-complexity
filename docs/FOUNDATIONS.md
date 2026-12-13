# Foundations and the uniform-process construction

[Research overview](../README.md) · [Theorem index](THEOREMS.md) · [Sources](SOURCES.md) · [Verification](VERIFICATION.md)

The common Lean library includes the results underlying Jason Davies's
[October 2026 preprint](https://hexagonmath.org/2610.00604v1). The
[historical release](https://github.com/jasondavies/euclid-uniform-processes/tree/v1.0)
documents the earlier comparison project. This note identifies the
definitions and proofs used by the subsequent papers.

## Three costs

A derivation starts with $a,b\in\mathbb N$ and has no other initial
values. A step adjoins $x\bmod y$ with both operands available and $y>0$.
All values persist. The [set formulation](../ShortGCD/Derivation.lean)
counts steps even when the value is already available.
[Composition.lean](../ShortGCD/Composition.lean) defines $G(a,b)$ by
minimizing the cost of obtaining $\gcd(a,b)$. The value to minimize exists
because Euclid suffices. Dividing the inputs by their common gcd, when
positive, does not change this cost. Scaling multiplies each remainder
by the same factor. On coprime pairs $G$ equals $D$, the minimum length
of a [list derivation of one](../ShortGCD/RemainderList.lean).
A zero value of the formal infimum $D$ on a noncoprime pair carries no
claim about generating one there.

A certificate fixes finitely many remainder facts and test results.
Every homomorphism preserving them must respect the answer at the
specified input. Cost counts remainder facts. The book's generated
partial substructures appear in [BookCertificates.lean](../ShortGCD/BookCertificates.lean).
The three equality theorems `Book.callsGcd_eq`, `Book.callsRemGcd_eq`
and `Book.callsCoprimeness_eq` link them to the fact-based definitions.
The book's coprimeness predicate requires two positive inputs. The
[exact certificate paper](../paper/remainder-certificates.pdf) and
[decision note](../paper/exact-certificates.md) give the pointwise
formulas, including inputs equal to zero.

A program must also find the operands. For nondeterministic programs
the cost considered here is the minimum on convergent runs and all
convergent answers must be correct. For the
[deterministic result](../paper/seeded-gcd.pdf) there is a single run
for each initial state and the bound counts every instruction. This
distinction is important for the conjectures.

## Prefix argument

For a Euclidean prefix $r_0,\ldots,r_h$ of a reduced pair, a modulus
$m$ with $2a<m r_h$ has at most three prefix entries in any one
residue class. [The prefix lemma](../ShortGCD/Prefix.lean#L213)
uses the recurrence, bounds and adjacent coprimality explicitly.
A prefix of length $3k+1$ therefore supplies more than $k$ distinct
residues. A close pair gives a contraction in at most three calls
after the prefix is available. Positive divisors are essential when
converting close residues to a small remainder. See
[Contraction.lean](../ShortGCD/Contraction.lean) for the cases.

The [asymptotic argument](../ShortGCD/SharpBound.lean) controls the
overhead of the prefix and of recovering the gcd after contractions.
For every $\varepsilon>0$ and all sufficiently large $a$, uniformly
in $0\le b\le a$,

$$
G(a,b)\le(3+\varepsilon)\frac{\log_2 a}{\log_2\log_2 a}.
$$

[SharpCertificates.lean](../ShortGCD/SharpCertificates.lean) proves
the corresponding estimate for all three intrinsic costs on positive
inputs. The leading coefficient belongs to this derivation argument.
[Packed divisors](../paper/packed-divisors.pdf) now gives a smaller
order for $G$.

## What the historical refutations establish

[Conjecture.lean](../ShortGCD/Conjecture.lean) contains explicit
negations of the intrinsic lower bounds. Compare
[Conjecture 3.4 in the 2012 notes](https://www.math.ucla.edu/~ynm/nadalb.pdf#page=19)
and [formula (4F-5) in the book](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=157).

* `not_conjecture_3_4_literal` rules out a positive rational coefficient
  with the required inequality at infinitely many first inputs.
* `not_main_conjecture_4F5` and `not_main_conjecture_4F5_Neps` show
  that for any fixed $K>0$ the inequality $2\log_2\max(a,b)\le K H(a,b)$
  can hold on only finitely many pairs for the indicated gcd
  certificate cost $H$. The literal version also rules out sets on
  which the cost is unbounded.

Passing from certificate minima to a best uniform process uses the
book's Theorem 4F.1 as an external result. The later deterministic
refutation constructs a fixed finite program directly. Its
[recursive statement](../ShortGCD/Acceleration/Main.lean) quantifies
over deterministic programs with a finite signature and allows internal
calls anywhere in an expression. It does not use Theorem 4F.1.

## Further results in the library

* [AlmostAll.lean](../ShortGCD/AlmostAll.lean) counts pairs
  $2\le b<a\le X$ admitting a short derivation of one.
  For each $0<\varepsilon\le1$ the number with cost at most
  $(1-\varepsilon)\log_2\log_2 X$ is $o(X^2)$.
  [LowerBounds.lean](../ShortGCD/LowerBounds.lean) transfers this to
  positive coprime decision inputs. The [relative slopes paper](../paper/lower-bounds.pdf)
  strengthens the generation result separately at each large $a$.
* Fix $p\ge1$. A nondeterministic program using $3\cdot2^p+6$
  registers achieves any leading coefficient strictly above $3/p$
  in front of $\log_2 a$ for all large $a$ and $1\le b\le a$.
  See [the bound](../ShortGCD/TailAsymptotic.lean),
  [the register machine](../ShortGCD/TailSource.lean) and
  [the recursive compilation](../ShortGCD/TailRecursive.lean).
  Here the program can depend on $p$. The
  [fixed-register paper](../paper/fixed-register-gcd.pdf) obtains
  arbitrarily small coefficients with one program.
* [ClosureDepth.lean](../ShortGCD/ClosureDepth.lean) contains the
  earlier sequential upper bound on parallel closure depth.
  [The depth paper](../paper/closure-and-lookup.pdf) gives
  double-logarithmic upper and lower bounds in that model.

## Computations

Run `./scripts/check.sh foundations` and `./scripts/replay.sh foundations`.
[The planner](../remainder_only_certificate.py) uses unrestricted Python
arithmetic to choose a list of legal remainders. The method `verify` replays
those facts and checks the output against Python's gcd. The list length
measures generation cost. Planning time is excluded. The implementation
uses convenient finite parameters and omits the all-zero input.
Its `euclid_count` stops when the gcd first becomes available, one call
before the final exact division on distinct positive inputs.

* [Examples](../validation/examples.jsonl) and the [benchmark](../validation/benchmark_certificates.json)
  use a fixed random seed. The latter records input hashes and the
  sampling rule for random pairs and consecutive Fibonacci numbers.
* [Certificate replay](../scripts/check_certificates.py) checks the
  witness construction, including small inputs.
* [The prefix enumeration](../scripts/check_prefix_lemma.py) checks
  254,722,179 instances and includes a control dropping the modulus
  condition. The [record](../validation/prefix_lemma.txt) contains
  850,826 instances attaining the bound three and no failure under the
  hypothesis. The general lemma is proved independently in Lean.
