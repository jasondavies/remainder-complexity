# Sources and citation audit

[Research overview](../README.md) · [Claim map](CLAIMS.md) · [Provenance](PROVENANCE.md)

This guide gives the editions and precise uses of the external results.
The bibliographies in the individual manuscripts are self-contained.
The local checks compare labels, cross-references and cited keys with the
TeX and compile each manuscript in isolation. External references were
reviewed separately. The offline suite does not depend on the continued
availability of a URL.

## Complexity models and historical claims

* Lou van den Dries and Yiannis N. Moschovakis,
  [Is the Euclidean Algorithm Optimal Among Its Peers?](https://doi.org/10.2178/bsl/1102022663),
  *Bulletin of Symbolic Logic* 10 (2004), 390–418. The title of the deterministic paper answers the question
  on [p. 390](https://www.math.ucla.edu/~ynm/papers/bslnote.pdf#page=1).
  Page 391 sets the remainder at zero and p. 394 defines the conditional.
  The fixed-register paper also cites this article.
* Yiannis N. Moschovakis, [Absolute lower bounds for uniform processes](https://www.math.ucla.edu/~ynm/nadalb.pdf#page=19),
  draft of 25 January 2012, Conjecture 3.4. The quantifier is over a
  positive rational coefficient and infinitely many first inputs.
  See the [foundations note](FOUNDATIONS.md).
* Yiannis N. Moschovakis, [Abstract Recursion and Intrinsic Complexity](https://doi.org/10.1017/9781108234238),
  Lecture Notes in Logic 48, Cambridge University Press and ASL, 2019.
  The [publisher's introduction](https://assets.cambridge.org/97811084/15583/excerpt/9781108415583_excerpt.pdf#page=2)
  and the [author-hosted text](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf)
  give the formulation. The printed pages in the latter have a six-page
  offset in the PDF viewer.

| Location in the book | Use in this project |
| --- | --- |
| [p. 2](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=8), [p. 4](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=10), [p. 188](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=194) | The Main Conjecture, the role of determinism and the discussion following Corollary 6C.7. |
| [Chapter 2, pp. 60–61](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=66) and [Table 1, p. 75](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=81) | Recursive equations, evaluation and the two-stack machine. |
| [p. 82](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=88) and [pp. 90–91](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=96) | Nondeterministic cost, input maps, finite register programs and their expressiveness. |
| [pp. 85–86](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=91) and [p. 89](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=95) | Pratt's algorithm and Problems x2E.17–19 on successive Fibonacci numbers. This attribution is through the book. |
| [p. 98](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=104) and [p. 99](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=105) | x2G.3 concerns a partial predicate. The marked-tree paper treats x2G.4 on a total pointed structure. The recursion paper treats x2G.6 on the pointed Euclidean structure. |
| [Sections 4C–4F](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=142), [pp. 149–151](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=155) | Generated partial structures, the homomorphism test, Theorem 4F.1 and formulas (4F-3)–(4F-5). The best-uniform-process theorem is used only for the historical interpretation. |

* Lou van den Dries and Yiannis N. Moschovakis,
  [Arithmetic Complexity](https://doi.org/10.1145/1459010.1459012),
  *ACM Transactions on Computational Logic* 10(1), Article 2 (2009).
  The [author-hosted paper](https://www.math.ucla.edu/~ynm/papers/ac.pdf)
  gives [Theorem 3.1](https://www.math.ucla.edu/~ynm/papers/ac.pdf#page=6),
  the open problem at the end of Section 3 and the
  [arithmetic depth conventions in Section 5](https://www.math.ucla.edu/~ynm/papers/ac.pdf#page=20).
  The depth paper proves its stronger lower bound directly.
* Jason Davies, [The Euclidean algorithm is not optimal among uniform processes](https://hexagonmath.org/2610.00604v1),
  October 2026, version 1. Source for the prefix argument, the earlier
  derivation bound, certificate consequences and program family.
  The identifiers for the historical repository and Palomar comparison
  are those in the preprint and the local Git history. The historical
  registry comparison was not rerun in this project.

* Nader H. Bshouty, [Euclidean GCD algorithm is not optimal](https://doi.org/10.11575/PRISM/30475),
  Research Report 1989-376-38, University of Calgary, 1989.
  The comparison of machine models follows the
  [earlier paper, p. 2](https://hexagonmath.org/pdf/2610.00604v1#page=2).
  No proof in this repository uses a result from the report.

## Formal verification and submission metadata

* Leonardo de Moura and Sebastian Ullrich, [The Lean 4 theorem prover and programming language](https://doi.org/10.1007/978-3-030-79876-5_37),
  CADE 28, LNCS 12699, pp. 625–635 (2021), and the mathlib Community,
  [The Lean mathematical library](https://doi.org/10.1145/3372885.3373824),
  CPP 2020, pp. 367–381 ([preprint](https://arxiv.org/abs/1910.09336)).
  The two manuscripts cite these for the proof system and library.
  The exact versions are pinned in [lean-toolchain](../lean-toolchain)
  and [lake-manifest.json](../lake-manifest.json).
* [MSC 2020](https://msc2020.org/MSC_2020.pdf) gives the classifications
  03D15, 11A05, 11Y16 and 68Q17. See [Hexagon's deposit guidance](https://hexagonmath.org/about)
  for contributor identification and file formats. The contributor
  link follows [the earlier public record](https://hexagonmath.org/2610.00604v1).

## Arithmetic and storage

* Paul W. Beame, Stephen A. Cook and H. James Hoover,
  [Log depth circuits for division and related problems](https://homes.cs.washington.edu/~beame/papers/division.pdf),
  *SIAM Journal on Computing* 15(4), 994–1003 (1986). See
  pp. 995–997 for the geometric expansion of a reciprocal, residue
  arithmetic and discrete logarithm tables for many factors. The
  [reverse simulation](../ShortGCD/TC/) uses a shifted dividend, a
  separate zero test at each prime and explicit row bounds.

* William Hesse, Eric Allender and David A. Mix Barrington,
  [Uniform constant-depth threshold circuits for division and iterated multiplication](https://doi.org/10.1016/S0022-0000(02)00025-9),
  *Journal of Computer and System Sciences* 65(4), 695–716 (2002).
  The [author version](https://www.cs.rutgers.edu/~allender/papers/division.pdf)
  gives residue conversion in Theorem 4.1 and division and iterated
  multiplication in first-order logic with majority in Corollary 6.3.
  These are points of comparison. The circuit paper proves the
  nonuniform constructions it needs in both directions, including a
  five-layer conversion for the specific residue gates used here.

* Katharina Lürwer-Brüggemeier and Martin Ziegler,
  [On Faster Integer Calculations using Non-Arithmetic Primitives](https://arxiv.org/pdf/0709.0624),
  Section 2.1, [Algorithm 3, Corollary 4 and Scholium 5](https://arxiv.org/pdf/0709.0624#page=3).
  They give constant-time evaluation on a finite domain with stored
  constants and credit a proof to Bshouty. Their algorithm extracts a
  coefficient from a product. The packed-divisors and circuit papers
  reduce the packed value modulo the difference of base and argument.
  They bound the sizes of the constants for their particular polynomials.
* Sidi Mohamed Sedjelmaci, [Arithmetic of Remainders and Δ-GCD algorithm](https://lipn.univ-paris13.fr/~sedjelmaci/issac13.pdf),
  author-hosted manuscript dated 12 January 2013. Section 2 and
  Proposition 2.1 give a basis for multiples reduced modulo an odd
  divisor. The multiplier-steps paper cites this for the choice of
  operation before cancellation.
* Jonathan P. Sorenson, [A Randomized Sublinear Time Parallel GCD Algorithm for the EREW PRAM](https://arxiv.org/pdf/0907.0718),
  Sections 2–4. The packed-divisors and multiplier-steps papers compare his
  sampling of multiples and removal of small prime factors. The PRAM
  time estimate concerns its own computation model. In particular,
  Section 3.2.1 already gives an iteration bound of order
  $n\log\log n/(\log n)^2$ at polynomial smoothness. The
  [many-input paper](../paper/parallel-bezout.pdf) distinguishes this
  from its threshold depth bound.
* Gene Cooperman, Sandra Feisel, Joachim von zur Gathen and George Havas,
  [GCD of Many Integers](https://www.ccs.neu.edu/home/gene/papers/cocoon99.pdf),
  COCOON 1999, LNCS 1627, 310–317. The extended abstract reduces many
  inputs to pairs using random linear combinations.
* Joachim von zur Gathen and Igor E. Shparlinski,
  [GCD of Random Linear Combinations](https://cosec.bit.uni-bonn.de/fileadmin/user_upload/publications/pubs/gatshp06.pdf),
  *Algorithmica* 46(1), 137–148 (2006). The authors analyze the
  probability that two random linear forms have the desired gcd.
  The argument here samples a single form at a changing modulus.
* Sidi Mohamed Sedjelmaci,
  [A parallel extended GCD algorithm](https://doi.org/10.1016/j.jda.2006.12.009),
  *Journal of Discrete Algorithms* 6 (2008), 526–538.
  [Theorem 20 and its proof](https://lipn.fr/~sedjelmaci/JDA08.pdf#page=12)
  give the two-input CRCW PRAM time and processor bounds including
  recovery of Bézout coefficients. The parallel Bézout paper measures
  threshold depth with a number of inputs that can grow.
* S. M. Sedjelmaci,
  [Two fast parallel GCD algorithms of many integers](https://doi.org/10.1145/3087604.3087610),
  ISSAC 2017. The [author copy](https://lipn.univ-paris13.fr/~sedjelmaci/Sed17.pdf)
  gives a CRCW PRAM bound for a range of arities and discusses
  extended gcd in Section 6.1.
* H. W. Lenstra Jr. and Carl Pomerance,
  [Primality testing with Gaussian periods](https://math.dartmouth.edu/~carlp/aks040111.pdf#page=35),
  version of 1 April 2011. Section 11 states the prime number theorem
  for a fixed reduced residue class and [Lemma 11.1](https://math.dartmouth.edu/~carlp/aks040111.pdf#page=36)
  gives the Brun–Titchmarsh bound for $x>q$. Both apply in the written
  density argument for shifted primes in the quotient-chains paper.
  The Lean last-operation restriction needs neither asymptotic result.
* Ravi Sethi, [Complete Register Allocation Problems](https://doi.org/10.1137/0204020),
  *SIAM Journal on Computing* 4 (1975), 226–248. Background on register
  allocation. The hierarchy proof constructs and analyzes its own
  finite computation graphs.
* Jakob Nordström,
  [New Wine into Old Wineskins](https://jakobnordstrom.se/docs/publications/PebblingSurveyTMP.pdf),
  survey draft dated 25 March 2015. See Section 2,
  [Proposition 2.5](https://jakobnordstrom.se/docs/publications/PebblingSurveyTMP.pdf#page=10)
  on sliding and [Theorem 4.1](https://jakobnordstrom.se/docs/publications/PebblingSurveyTMP.pdf#page=14)
  on complete binary trees. The proofs here specify whether an operation
  may overwrite an operand and whether the inputs can be read again.

## Enumeration and Airy estimates

* Andrew Szymczak, [OEIS A255841](https://oeis.org/A255841), 2015.
  The search paper identifies the tree sequence, gives its own
  correspondence and checks the small cases independently.
* Andrew Elvey Price, Wenjie Fang and Michael Wallner,
  [Compacted binary trees admit a stretched exponential](https://doi.org/10.1016/j.jcta.2020.105306),
  *Journal of Combinatorial Theory A* 177 (2021), 105306.
  The [preprint](https://arxiv.org/abs/1908.11181) gives the
  earlier order bounds in Theorem 1.1. [Lemma 4.5](https://arxiv.org/pdf/1908.11181v3#page=24)
  compares continuation weights divided by height plus one at admissible
  heights of the same parity.
* The same authors, [Asymptotics of Minimal Deterministic Finite Automata Recognizing a Finite Binary Language](https://doi.org/10.4230/LIPIcs.AofA.2020.11),
  AofA 2020, LIPIcs 159, article 11. Source for the finite-language
  automaton comparison in the tree paper.
* [Asymptotics of Relaxed k-Ary Trees](https://doi.org/10.4230/LIPIcs.AofA.2024.15),
  Manosij Ghosh Dastidar and Michael Wallner, AofA 2024, LIPIcs 302, article 15.
  The [preprint, equation (11)](https://arxiv.org/pdf/2404.08415#page=10)
  states the higher-arity continuation inequality. The project paper
  supplies the proof in its own normalization.
* F. W. J. Olver, *Airy and Related Functions*, NIST Digital Library of
  Mathematical Functions, [asymptotic expansions](https://dlmf.nist.gov/9.7)
  and [zeros](https://dlmf.nist.gov/9.9). These are the analytic inputs
  to the written proof. The symbolic script only checks coefficients
  after imposing the Airy differential equation.

## Cross-references inside the project

The packed-divisors paper invokes Sections 3–6 of the
[deterministic construction](../paper/seeded-gcd.pdf#page=9).
Section 8 of that paper is the Euclidean optimality comparison used by
[the certificate paper](../paper/remainder-certificates.pdf).
The [histories paper](../paper/quotient-chains.pdf) refines Section 7
of [packed divisors](../paper/packed-divisors.pdf).
The direction of logical dependence is important. Only the earlier
upper bound and graph cover enter the obstruction in the histories
paper. The packed-divisors theorem is independent of the refinement.
The [multiplier paper](../paper/multiplier-steps.pdf) gives the prime
selection, covering and coprime-pair arguments from packed divisors in
full. Their proofs are shared in Lean. The update in this paper counts
cancellation as part of one step.
The [circuit transfer](../paper/parallel-arithmetic.pdf) uses
Lemma 2.3 and Sections 4–6 of [packed divisors](../paper/packed-divisors.pdf).
Section 6 of the circuit paper specifies the changes of parameters
and the replacement shortening rule. Both the simulation by integer
operations and the transfer to remainders use the arithmetic identity
in its Lemma 3.1. Only the latter needs the clock and the startup
argument. Section 5 gives the converse for integer operations.
The [parallel Bézout paper](../paper/parallel-bezout.pdf) reuses
the prime density argument and the two-factor cancellation rule.
Its explicit circuit bounds apply Lemmas 5.2–5.5 of the circuit
paper. The integer program corollary uses Theorem 1.3 of that paper.
The [search paper](../paper/remainder-search.pdf) proves the
finite cost formula without using the leading constants in the
[tree paper](../paper/shared-subtrees.pdf).
