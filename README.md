# Remainder complexity

**How much work is needed to compute a greatest common divisor when the only arithmetic operation is remainder?**

[Main Conjecture paper](paper/seeded-gcd.pdf) · [Hexagon submissions](submission/hexagon/README.md) · [Packed divisors](paper/packed-divisors.pdf) · [Circuit transfer](paper/parallel-arithmetic.pdf) · [Verification](docs/VERIFICATION.md) · [Claim map](docs/CLAIMS.md) · [Theorem index](docs/THEOREMS.md) · [Dependencies](docs/DEPENDENCIES.md)

This repository contains 18 research manuscripts, a shared Lean 4 library
and reproducible computations. The two lead papers have local
[submission notes](submission/hexagon/README.md). The other
manuscripts are drafts for independent review.
[Coverage](docs/COVERAGE.md) distinguishes results proved in Lean,
arguments completed in the text and results that have a written proof only.
[Sources](docs/SOURCES.md) gives the editions, problem numbers and
bibliographic checks. [Provenance](docs/PROVENANCE.md) records the
relationship to the earlier uniform-process project and the use of AI.

## Two different upper bounds

**A deterministic algorithm.** The [Main Conjecture](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=8)
asks for a positive logarithmic lower bound on infinitely many inputs
for every gcd algorithm in the specified model. The
[deterministic paper](paper/seeded-gcd.pdf) gives a counterexample.
One fixed finite program computes the gcd on all natural inputs in either
order. For positive inputs write $g=\gcd(a,b)$ and let $L$ be the bit
length of $\min(a,b)/g$. The worst-case **instruction count** is

$$
O\left(\frac{L}{\log_2(2+L)}\right).
$$

This includes choosing operands, failed trials, tests and halting. The
program gets no size parameter. For $a>b\ge1$ the count is $o(\log a)$
uniformly in $b$, so no fixed positive multiple of $\log a$ can be
exceeded on infinitely many such pairs. Each instruction costs one
regardless of operand size. The constants in this existence proof are large.

For a short statement start with [Primitive.FastGCD](ShortGCD/Primitive.lean).
There are just three instructions, a partial remainder assignment,
a branch on zero and a return. Scratch registers may initially be
undefined. Read [the proof](ShortGCD/Acceleration/Primitive.lean),
[the recursive refutation](ShortGCD/Acceleration/Main.lean) and
[the transition bounds](ShortGCD/Acceleration/Transitions.lean).
The [proof guide](paper/deterministic-proof.md) explains how one program
attains all the rates at once. For the main selection result, see
[bounded operands](ShortGCD/Acceleration/Operands.lean) and
[the threshold estimate for real logarithms](ShortGCD/Acceleration/OneThreshold.lean).
[Initialization and descent](ShortGCD/Acceleration/Initialization.lean) gives
the intermediate guarantee when the opening list and the speed are supplied.

**Unrestricted generation.** Let $G(a,b)$ be the least number of remainder
calls needed to generate $g$. Each call can use any two earlier values
with a positive divisor. The only initial values are $a,b$ and an input
can already be the answer. The choice of calls may depend on the pair.
[Packed divisors](paper/packed-divisors.pdf) proves the stronger bound

$$
G(a,b)=O\left(\frac{L\log\log L}{(\log L)^2}\right)
\qquad (L\to\infty).
$$

The proof finds coefficients with a large common factor and recovers
that factor by evaluating two polynomials on packed integers. The
[factor calculation](ShortGCD/Packed/Elementary.lean) takes 15 elementary
integer operations with five fixed constants. The
[descent](ShortGCD/Packed/Packets.lean) implements the arithmetic by
remainders. See the [integer rate inequalities](ShortGCD/Packed/Rate.lean)
and [formal coverage](docs/CLAIMS.md) of all 13 numbered results.
The cost of finding the short derivation in one deterministic program
at this rate remains open.

## What the counts tell us

For every sufficiently large $N$ a single graph with
$k=O(N\log\log N/(\log N)^2)$ calls is **optimal** on
$2^{2N-o(N)}$ coprime pairs $2^{N-1}\le b<a<2^N$. Every call there
produces a new positive value. Consequently a per-graph hit bound

$$
2^{(2-\delta)N+O(k\log(k+2))}, \qquad \delta>0,
$$

is false. The [Lean proof](ShortGCD/Packed/Hits.lean) counts the
graphs including both operand indices. Even when one chooses an
arbitrary probability distribution on the coprime pairs, some graph
is optimal on mass $2^{-o(N)}$ or more. The [moment supplement](docs/MOMENTS.md)
gives the consequence for distributional lower-bound arguments.

The [joint count](paper/quotient-chains.pdf) uses a forward history
and a backward description by divisor ranks on the same cut. Let
$s$ count distinct compound remainder expressions, ignoring repeated
evaluations. For any $0 < c < \varepsilon < 2$, almost every input
in the box avoids **all** strict hits of joint cost at most
$2^{(2-\varepsilon)N}$ with $s \le cN/\log_2 N$. The exception
has a power saving. Theorem 4.3 gives one exceptional set for all
costs and all expression budgets at once. On some short successful
graphs every description is expensive.

The [relative slope argument](paper/lower-bounds.pdf) gives an
unrestricted lower bound. For every sufficiently large
$a$, almost every $1\le b<a$ requires more than
$(5/\log_2(5/2)-\varepsilon)\log_2\log_2 a$ calls, for each fixed
$\varepsilon>0$. **A matching unrestricted lower bound remains open.**
The stronger restricted results below specify which operand choices
or storage rules they use.

**A consequence of a matching lower bound.** The
[circuit paper](paper/parallel-arithmetic.pdf) relates unrestricted
generation to a dyadic approximation problem. Given $0\le X<2^{2m}$,
find $0\le p\le2^m$, $1\le q\le2^m$ with $|qX-p2^{2m}|\le2^m$.
The [Euclidean algorithm](ShortGCD/Parallel/Continuants.lean) solves
this in polynomial time. A matching lower bound for unrestricted
generation at arbitrarily large lengths would imply a depth bound of
$\Omega(m\log\log m/(\log m)^2)$ at arbitrarily large precisions,
even for polynomial-size nonuniform threshold circuits.
The [Lean transfer](ShortGCD/Parallel/Depth.lean) includes this
quantifier and the stronger eventual version. Independently, a
[fixed integer program](ShortGCD/Parallel/StraightLine.lean) can
simulate a depth-$t$ circuit in $9(t+6)$ operations using
polynomially many bits per word and nonuniform constants. The
[converse](ShortGCD/TC/Converse.lean) translates a $k$-operation
program into a circuit of depth $349(k+1)+1$ with width polynomial
in $k$, the input length and the bit bound. Thus constant-length
integer programs with polynomial bit bounds characterize
[nonuniform $\mathrm{TC}^0$](ShortGCD/TC/Families.lean).

**Many integers and signed certificates.** The
[parallel Bézout paper](paper/parallel-bezout.pdf) gives a
nonuniform threshold circuit for any number $m$ of $n$-bit integers.
It computes their gcd and Bézout coefficients of magnitude at most
$1+m2^n$, with polynomial size and depth $O(n\log\log n/(\log n)^2)$
independent of $m$. A [random table](ShortGCD/Bezout/Circuit.lean)
works on all inputs of these dimensions at once with probability at
least $1-2^{-s}$, using polynomially many random bits in $n,m,s$.
Every failure is detected. The proof includes the
[fixed circuit and integer program](ShortGCD/Bezout/Main.lean).

**A matching bound for multiplier steps.** In a related model the state
is just two numbers. A step chooses a positive multiplier $A$ from a
fixed list and replaces $(x,y)$ by
$(y, (Ax\bmod y)/\gcd(A,\lfloor Ax/y\rfloor))$ when the result is
positive. One step costs one, including the cancellation. The
[multiplier paper](paper/multiplier-steps.pdf) proves that on coprime
$N$-bit pairs a polynomial list of multipliers of polynomial bit length
gives optimal worst-case length $\Theta(N\log\log N/(\log N)^2)$.
Even with input-dependent choices almost every pair needs this order of
steps. Among sequences of this order, the largest hit set of a fixed
sequence has size $2^{2N-\Theta(N\log\log N/\log N)}$.
The [formal bounds](ShortGCD/Pivot/Matching.lean) use a weighted count
of predecessors. Unrestricted generation can reuse any earlier value,
so the lower bound here leaves that question open.

## Manuscripts

Each TeX source contains its own bibliography and builds in isolation.
Use the [per-paper commands](docs/VERIFICATION.md#per-paper-commands)
to check a single development.

| Paper | Main question or result |
| --- | --- |
| [The Euclidean Algorithm Is Not Optimal Among Its Peers](paper/seeded-gcd.pdf) · [TeX](paper/seeded-gcd.tex) | One algorithm including unsuccessful searches, tested against the Main Conjecture. |
| [Shorter remainder derivations by extracting small prime factors](paper/packed-divisors.pdf) · [TeX](paper/packed-divisors.tex) | The shorter unrestricted upper bound, large hit sets and arbitrary input weights. |
| [Euclidean steps with multipliers and cancellation](paper/multiplier-steps.pdf) · [TeX](paper/multiplier-steps.tex) | Matching step and hit bounds when the state is a pair and the multiplier comes from a fixed list. |
| [Threshold circuits, integer division and short remainder derivations](paper/parallel-arithmetic.pdf) · [TeX](paper/parallel-arithmetic.tex) | A two-way simulation with integer programs and a conditional circuit depth lower bound. |
| [Parallel Bézout coefficients for many integers](paper/parallel-bezout.pdf) · [TeX](paper/parallel-bezout.tex) | A reusable table, signed certificates and threshold depth independent of arity. |
| [Sublogarithmic gcd with a fixed number of registers](paper/fixed-register-gcd.pdf) · [TeX](paper/fixed-register-gcd.tex) | One nondeterministic program under minimum convergent cost, including an all-branches-terminate variant. |
| [The exact cost of certifying a greatest common divisor](paper/remainder-certificates.pdf) · [TeX](paper/remainder-certificates.tex) | Pointwise classification, equality with decision costs and exact register effects. |
| [A deterministic remainder algorithm for Fibonacci and Lucas pairs](paper/lucas-gcd.pdf) · [TeX](paper/lucas-gcd.tex) | Logarithmic time in the index and sharp generation thresholds on Fibonacci pairs. |
| [The cost of finding a short remainder computation](paper/remainder-search.pdf) · [TeX](paper/remainder-search.tex) | Exact comparison cost, a factor approaching two for zero tests, and both randomized minimax constants. |
| [Leading constants for trees with shared subtrees](paper/shared-subtrees.pdf) · [TeX](paper/shared-subtrees.tex) | Airy asymptotics for the search counts. Written proof with symbolic checks. |
| [Recursion is stronger than iteration over remainders](paper/recursion-over-remainders.pdf) · [TeX](paper/recursion-over-remainders.tex) | Separation already for binary input, with an exact space bound for the example. |
| [Searching for a mark with one register](paper/marked-trees.pdf) · [TeX](paper/marked-trees.tex) | One-register nondeterminism and the precise languages of deterministically searchable addresses. |
| [An exact register hierarchy for generating a gcd](paper/register-hierarchy.pdf) · [TeX](paper/register-hierarchy.tex) | Simultaneous exact minima on either side of each register threshold. |
| [Counting short remainder derivations by relative slopes](paper/lower-bounds.pdf) · [TeX](paper/lower-bounds.tex) | A lower bound on each large grid, an adaptive moment estimate and a logarithmic bound for descent using the three latest values. |
| [Double-logarithmic depth for gcd and finite tables](paper/closure-and-lookup.pdf) · [TeX](paper/closure-and-lookup.tex) | Matching orders of growth for parallel closure and the arithmetic depth of one gcd table. |
| [A square-root logarithmic lower bound for six remainder moves](paper/six-moves.pdf) · [TeX](paper/six-moves.tex) | A lower bound for two fixed inputs and one changing modulus. |
| [Counting remainder programs by histories and divisor ranks](paper/quotient-chains.pdf) · [TeX](paper/quotient-chains.tex) | A factorial count of expression sets, a simultaneous cost bound for arbitrary cuts and examples with expensive descriptions. |
| [Two-register remainder generation with and without reloads](paper/two-register-generation.pdf) · [TeX](paper/two-register-generation.tex) | An almost-all lower bound with reloading, and exact examples of how much a reload saves. |

## Reading the library

All Lean names are under `ShortGCD`. [ShortGCD.lean](ShortGCD.lean)
imports the whole development. The [theorem index](docs/THEOREMS.md)
links to every explicit theorem and lemma, including private helpers.
The [claim map](docs/CLAIMS.md) gives the PDF page, TeX statement and
verification status for each numbered result. The [dependency map](docs/DEPENDENCIES.md)
lists the verification roots and all direct module imports.

The mathematical dependencies are easier to follow by question.

* **Can the gcd be generated?** The [foundations](docs/FOUNDATIONS.md)
  define derivations, certificates, programs and the earlier prefix
  construction. The deterministic and fixed-register papers develop
  arithmetic on differences. Packed divisors uses that arithmetic for
  generation. The weighted and joint counting obstructions use its
  resulting cover by short graphs. The multiplier paper uses its
  prime selection and covering lemmas in a different model.
* **Can a program certify or find it?** [Exact certificates](paper/exact-certificates.md)
  explains the role of tests for one. For $a>b>0$ and $\ell$ Euclidean
  divisions through the last exact division, the zero-test certificate
  costs $\min(\ell,G+2)$. [Optimal paths](paper/optimal-paths.md)
  discusses where Euclid attains the pointwise minimum. Search counts
  all possible computations of a given size. The [randomized result](ShortGCD/Search/Batch/Limits.lean)
  shows that a single fair bit halves the leading expected cost relative
  to the deterministic worst case. The tree paper studies the asymptotics
  of the counts separately.
* **Which resources matter?** The hierarchy and two-register papers count
  generation under live storage constraints. The recursion and marked-tree
  papers address Problems x2G.6 and x2G.4 in the
  [book](https://doi.org/10.1017/9781108234238). Arithmetic depth for finite
  tables uses a different collection of primitives and a maximum over
  parallel computations. The [radix note](paper/closure-and-lookup.md)
  supplies an introductory construction.
* **What do lower bounds require?** The notes on [relative slopes](paper/remainder-lower-bound.md),
  [three recent values](paper/three-recent-values.md) and [quotient chains](paper/quotient-chains.md)
  give further estimates, examples and limitations of the counts.
  The papers state the current theorems and their precise hypotheses.

## Reproduction

With [elan](https://lean-lang.org/install/), Bash, Git, Python 3.10+
and pdfLaTeX installed, run

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements-checks.txt
lake exe cache get
./scripts/check.sh
./scripts/replay.sh
```

For the central results alone, after setting up Lean and the dependencies,

```sh
./scripts/check.sh seeded-gcd --only lean
./scripts/check.sh packed-divisors --only lean
./scripts/replay.sh seeded-gcd --highlights
./scripts/replay.sh packed-divisors
```

The full check audits every project constant, checks the selected axiom
transcript, rebuilds the indexes in memory, reruns the computational checks
and compiles the papers. The replay command additionally checks the
selected exported proofs with the Lean kernel, NanoDa and con-ron.
See [verification](docs/VERIFICATION.md) for exact PDF comparison,
standalone checkout tests, prerequisites and the scope of each check.

## License

[Apache License 2.0](LICENSE). The historical research release remains
in its [original repository](https://github.com/jasondavies/euclid-uniform-processes/tree/v1.0).
