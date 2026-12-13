# One deterministic gcd program at every rate

Read the [research draft](seeded-gcd.pdf) alongside the proofs in
[Acceleration](../ShortGCD/Acceleration/) and
[Deterministic](../ShortGCD/Deterministic/). This guide was prepared
with AI assistance for independent review.

## What is proved

The [Main Conjecture on p. 2](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=8)
of Moschovakis's *Abstract Recursion and Intrinsic Complexity* asks for
infinitely many pairs $a>b\ge1$ on which the number of remainder
calls exceeds $r\log_2 a$, for some $r>0$ depending on the algorithm.
The book discusses the deterministic case on
[pp. 4](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=10)
and [188](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=194).

[`Acceleration.counterexample`](../ShortGCD/Acceleration/Main.lean)
gives a fixed finite deterministic register program $P$ over remainder
and the zero test. It computes the gcd on all natural inputs in either
order. Let $t(a,b)$ be the least bound on **all** instructions including
the halt, uniform over the initial contents of registers other than the
two inputs. The definition in [Deterministic/Rate](../ShortGCD/Deterministic/Rate.lean)
uses an infimum. The proof gives termination within that infimum.
On every input $t(a,b)=O(1+\ell)$ where $\ell$ counts divisions by
ordinary Euclid, larger argument first.

For $a,b>0$ put $u=\min(a,b)/\gcd(a,b)$. There are absolute integers
$B,C>0$ such that for every $p\in\mathbb N$ and integer $v\ge u$,
with $L=\lfloor\log_2 v\rfloor+1$,

$$
  2^{p\max(0,t(a,b)-2^{C(p+1)})}\le u,\qquad
  (\lfloor\log_2 L\rfloor+1)t(a,b)\le BL .
$$

The [proof](../ShortGCD/Acceleration/Rate.lean) chooses the program
first, then quantifies over the speed and inputs. This gives
$O(L/\log L)$ for $v=u$. Taking $v=a$ gives $t(a,b)=o(\log_2 a)$
uniformly in $b>0$. Thus every fixed $r>0$ leaves only finitely many
pairs $a>b\ge1$ even reaching $r\log_2 a$. The cost in the conjecture
counts just remainder calls, at most one per instruction.

[`Recursive.not_main_conjecture`](../ShortGCD/Acceleration/Main.lean)
uses a finite collection of internal function symbols, one body per
symbol, a two-variable head and the call-by-value evaluation relation
[`Eval`](../ShortGCD/Recursive.lean). Internal calls can occur anywhere
in this formulation. The counterexample is tail recursive. The proof
also bounds **all transitions** of the two-stack machine, as explained
[below](#counting-the-recursive-machine-transitions).

The proof has two versions of the local search. The one in
`Acceleration` gives the displayed bounds. The [earlier search](#an-alternative-initialization)
also suffices to negate the proposed lower bound, via
[`Deterministic.not_main_conjecture`](../ShortGCD/Deterministic/Main.lean)
in the register model. Both use the same scheduler, fast calculation
and compilation to register instructions. The prefix and random
sampling results in the appendix of the paper are written proofs.

### Three instructions suffice

For a short formal statement, read [Primitive.lean](../ShortGCD/Primitive.lean).
It imports just Mathlib. A program is a table of fixed size. Its only
instructions are a remainder assignment followed by a jump, a zero
test with two destinations, and a halt returning a register. Reading
an undefined register or taking a remainder with zero divisor fails.
The fuel in `run` is an external upper bound. No instruction can see it.
[`Acceleration.primitive_counterexample`](../ShortGCD/Acceleration/Primitive.lean)
proves `Primitive.FastGCD` in this model.

[`NoCopies.compile`](../ShortGCD/NoCopies.lean) works for any deterministic
register program with the usual input tuple $(a,b,a,\ldots,a)$. Each
label keeps a map from the $k$ register names to the $k$ physical
slots. Initially all names refer to slot 0 except name 1, which
refers to slot 1. The invariant `Holds` says every named slot contains
the correct value. Several names can refer to one slot.

* To copy, change the destination's name in the next label. A zero
  test on the source jumps there for either outcome.
* For a remainder assignment, the other names occupy at most $k-1$
  slots. Choose an available slot when constructing the table.
  Both operands are read before the result is written.
* A halt returning a remainder uses a remainder assignment and
  one extra halt.

The compiler needs at most $(n+1)k^k+1$ lines for a source table with
$n+1$ lines. The resulting program takes at most $t(a,b)+1$ instructions
for arbitrary work slots, even if they start undefined. On positive
inputs this changes the constant in the bit length bound by at most
a factor of two. To cover zero arguments as well, the proof uses
$2\max(B,K)$ with $K$ from the Euclidean division bound.

## How to read the algorithm

After sorting the inputs, handle zero or equality directly and take one
Euclidean step. Write $e_0=\min(a,b)$, $e_1=\max(a,b)\bmod e_0$,
and $e_{i+2}=e_i\bmod e_{i+1}$ up to the first zero. Every consecutive
pair has gcd $g$. The program runs the following stages, beginning at
$H=0$. Put $n_r=2^r-8$ for $r\ge4$.

```text
Run Euclid for up to 4·2^H steps. If it finishes, return the gcd.
For h = H, H−1, …, 1
    Begin at i = 2^(H+1) − 2^(h+1).
    Give the whole path a fixed constant times 2^h steps.
        Begin with no offer.
        For r = h, h−1, …, 5
            Try the local search for 2^(h−r) steps.
            If 2r ≤ h, retain the better of the completed offers.
            Use the remainder test to move to a child interval.
        Try the saved offer, including cleanup.
    Check the tentative answer against the two inputs of this path.
    Return any positive answer passing both divisibility tests.
    Otherwise advance the outer pair by 2^h divisions.
Double the stage budget and repeat.
```

This is the control logic on useful paths. The Lean composition can
also compute both alternatives before selecting the result, as in the
first Euclidean test. The total cost bound allows this work. A path of
height below five is allowed to time out without finding an offer.

The indices and powers describe the calculation. The only integer
operations on the input data are implemented by copying, zero tests and
remainders. A path with no useful offer may do arbitrary work up to its
deadline. It cannot falsify the answer. The program never needs a
measurement of $u$, a digit of the input continued fraction, or a
target $p$.

### Selecting one reliable path

For the proof only, fix $p\ge1$ and consider $H$ with $u\le 2^{p2^H}$.
Suppose the ordinary run has not finished. Say a window $[i,k]$ is
safe when $g e_i<e_k^2$. Every subwindow of a safe window is safe.

At level $r+1$ the current interval has length $2m+8$ with $m=n_r$.
Set $j=i+m+2$, $k=i+2m+8$. Pass the dividend $e_i$ successively
through the divisors $e_j,e_{j+1},\ldots,e_k$. On a final zero keep
$[i,i+m]$, and otherwise keep $[j,j+m]$. On a safe interval this
reduces $\log_2(e_i/e_k)$ to at most half its former value plus one.
The proof in [GreedyProbe.lean](../ShortGCD/GreedyProbe.lean) follows
an integer coefficient through pairs of reductions. Section 2 of the
[paper](seeded-gcd.pdf#page=3) gives the details. [Bisect.lean](../ShortGCD/Deterministic/Bisect.lean)
implements the scan in linear time using a constant number of registers.

If the outer window is unsafe, then $e_k/g\le\sqrt{e_i/g}$. The next
outer start lies eight positions beyond $k$. Hence the bound
$e_i\le 2^{p2^h}g$ survives the move to height $h-1$. This cannot
continue down to any fixed height $b$ once $p2^b<2^H$. The remaining
Euclidean tail beyond $2^{H+1}$ has more than $2\cdot2^H$ divisions,
and every two divisions at least halve a positive remainder.
[Select.lean](../ShortGCD/Deterministic/Select.lean) therefore supplies
a path of height $h\ge b$ on which

$$
 e_i\le 2^{p2^h}g,\qquad
 e_t\le 4\cdot2^{p2^r}e_{t+n_r}\quad(4\le r\le h)
$$

at its outer start $i$ and every selected position $t$ at level $r$.
The first bound pays for the final calculation. The second supplies
the local data and makes the selected certificate trustworthy.

### Generating the opening list

[Acceleration/Sampling](../ShortGCD/Acceleration/Sampling.lean) gives
the initialization theorem used here. Let $e$ be the decreasing positive
Euclidean walk, $g$ its gcd, and $n=2^r-8$. Fix $H>0$. When
$p\ge1$, $r\ge C_H p$, and $e_i\le 4\cdot 2^{p 2^r}e_{i+n}$,
`window_seeds` supplies $x>y\ge e_{i+n}$ and
$\gcd(x,y)\le 2^{\mathrm{testBits}(r)}g$. It gives expressions
for all $jx$ with $1\le j\le H$ and $y+jx$ with $0\le j\le H$.
Leaves are entries from the indicated interval, every divisor is
positive, and the tree depths are bounded in terms of $H$ alone.

The formal argument works with differences of integer binary
logarithms. [Threshold](../ShortGCD/Acceleration/Threshold.lean)
selects a cut controlling the size of the edges on both sides.
The normalized residues to its left yield the list either through
[reflection and differences](../ShortGCD/Acceleration/Sparse.lean)
or by [magnifying very small gaps](../ShortGCD/Acceleration/Tiny.lean).
When both constructions fail,
[Charge](../ShortGCD/Acceleration/Charge.lean) bounds logarithmic
decrease between successive carries. The iteration in Section 7 of
the [paper](seeded-gcd.pdf) combines this mass estimate with a count
of large edges. [Reserve](../ShortGCD/Acceleration/Reserve.lean)
ensures that the positive outputs of the chosen expressions stay
above the final Euclidean entry.

#### The independent-row version

The theorem [`bounded_operands`](../ShortGCD/Acceleration/Operands.lean)
proves the selection proposition directly with real logarithms. It
bounds every operand occurrence, with repetitions, and every gate
in the whole list by $(2H+1)2^{3H+10}$ in total for each count.
The list has $2H+1$ entries of depth at most $3H+10$. Its two
distinguished rows are the actual rows of those trees.

* [Coefficients](../ShortGCD/Acceleration/Coefficients.lean) records
  the minus sign in the determinant at each change of consecutive pair.
  [Formula](../ShortGCD/Acceleration/Formula.lean) tracks the
  remainders as well as their integer linear forms.
* [Guard](../ShortGCD/Acceleration/Guard.lean) proves the reserve for
  every nonzero generated row, including a final difference.
  [Independent](../ShortGCD/Acceleration/Independent.lean) uses the
  strict bound $y/\gcd(x,y) > B$ when $B$ bounds the height of the
  row for $y$. Proportionality would force both coefficients of that
  row to be divisible by $y/\gcd(x,y)$, making them zero.
* [SparseList](../ShortGCD/Acceleration/SparseList.lean) counts the
  new trees using the available points as leaves. It substitutes their
  original expressions before checking independence.
  [ClosePoints](../ShortGCD/Acceleration/ClosePoints.lean) handles
  nearby residues or a residue near the unit.
* [LogMass](../ShortGCD/Acceleration/LogMass.lean) compares actual
  logarithmic lengths with differences of floors. Only the endpoint
  errors remain in the total. [OneThreshold](../ShortGCD/Acceleration/OneThreshold.lean)
  works at twice the scale parameter to absorb rounding errors on long
  edges and recover the factor $1+3/\lambda$ throughout the stated range.

[Local/Trees](../ShortGCD/Acceleration/Local/Trees.lean) gives each
remainder expression a unary code. At depth zero there are $n+1$
possibilities, one for each position. At each further depth replace
the code count $M$ by $n+1+M^2$. Since $H$ and the depth are fixed,
the number of lists is polynomial in $2^r$. Recomputing each leaf
from $A=e_t,B=e_{t+1}$ also fits that time. The program can search
all lists with a fixed number of counters and data registers.

### Checking all offers of sufficient speed

[Local/Verify](../ShortGCD/Acceleration/Local/Verify.lean) tests the
two proposed entries $x,y$ and $z=e_{t+n_r}$ for $x>y\ge z$ and
$y>0$. On a reliable interval we have $A\le Rz$ with
$R=2^{(r+1)2^r+2}$. Every expression giving a value at least $z$
can be written as an integer row on $A,B$ of height at most
$2^{b_r}$ for $b_r=(r+1)((r+1)2^r+3)$. The Euclidean rows are
bounded by telescoping. In any productive remainder both operands
are at least the result, so all quotients in the tree are at most
$R$. A call at divisor zero is a copy in the intermediate language.

Try $2b_r+1$ divisions of Euclid on $x,y$. If they suffice, try
$\gcd(B,\gcd(A,\gcd(x,y)))$ with $8b_r+6$ divisions for each
cleanup. A completed cleanup is correct since $g$ divides $x,y$.
The bound from `window_seeds` ensures a success if its pair
takes this route. If the initial run times out, then
$y>2^{b_r}\gcd(x,y)$ by halving every two steps. Proportional
rows would force both coefficients of the row for $y$ to be
divisible by $y/\gcd(x,y)$. Thus the determinant is nonzero,
and it bounds $\gcd(x,y)/g$ by $2^{2b_r+1}$. This makes the same
short cleanup sufficient once the fast calculation supplies the gcd.

Here is an example of how the long case permits checking a sum.
To test $U=x+y$ with $U\le Rx$, use $U>x$, $U\bmod x=y$ and
$U\bmod y=x\bmod y$. They give $U=qx+y$ and
$y/\gcd(x,y)\mid(q-1)$. Since $1\le q\le R<y/\gcd(x,y)$,
one has $q=1$. Iterating this check certifies the sequence
$(j+1)x+y$. Comparing adjacent entries also certifies pure multiples
of $x$. These are exactly the two types of entries the calculation
needs. See [Verify.lean](../ShortGCD/Deterministic/Verify.lean) and
[Local/Select](../ShortGCD/Acceleration/Local/Select.lean).

### Turning the list into a computation

The local routine in [Local/Schedule](../ShortGCD/Acceleration/Local/Schedule.lean)
reports score $q_r=\lfloor r/F\rfloor$ for a fixed $F$, and uses speed
$d=2^{60}q_r$ when $q_r>0$. The global choice of $F$ ensures that
$q_r\ge p$ implies $r\ge C_Hp$. It also ensures the setup budget
$2^{C_0(d+1)}$ and block parameter $n$ are at most $2^r$. There are
two parts to the setup.

1. **Integer parameters.** [Binary/Setup](../ShortGCD/Acceleration/Binary/Setup.lean)
   constructs the table, clock and initial word coefficients on an
   auxiliary machine using integers, addition, truncated subtraction
   and tests. Even when the numbers themselves are doubly exponential
   in $d$, their **bit lengths** and the running time are $2^{O(d)}$.
   [Division](../ShortGCD/Acceleration/Binary/Division.lean) uses
   doubling and subtraction. [Congruences](../ShortGCD/Acceleration/Binary/Congruences.lean)
   and [Archive](../ShortGCD/Acceleration/Binary/Archive.lean) compute
   the Chinese remainder encoding with modular inverses.
2. **Simulation by remainders.** With fixed $H$ and $R_0<H$, use
   the list $(x,2x,\ldots,Hx,R_0x+y)$. A
   [unimodular reduction](../ShortGCD/Acceleration/Packet/Renew.lean)
   shrinks $x$ sufficiently to generate many scaled copies of the new
   list. It preserves the gcd. If the first combination vanishes
   the other gives the gcd immediately. Otherwise a common multiplier
   $c$ and multipliers $c+u_i$ represent the auxiliary registers $u_i$.
   [Multipliers](../ShortGCD/Acceleration/Packet/Multipliers.lean)
   and [Circuit](../ShortGCD/Acceleration/Packet/Circuit.lean)
   implement each transition on those offsets. The allowed scale
   grows by a fixed factor at each step. [Driver](../ShortGCD/Acceleration/Packet/Driver.lean)
   proves the simulation for any fixed auxiliary routine on a unary
   input with a unary deadline. [Attach](../ShortGCD/Acceleration/Packet/Attach.lean)
   supplies the one mixed entry. [`Packet.prepare`](../ShortGCD/Acceleration/Packet/Prepare.lean)
   returns the gcd or the complete set of initial registers for a pair
   with that same gcd and no larger first coordinate.

The [full local routine](../ShortGCD/Acceleration/Local/Search.lean)
takes at most $2^{C_1(r+1)}$ steps even on unreliable data. On a
reliable path take $k_0=Fp+5$. If $h\ge 2k_0+C_1(k_0+1)$ this
level is eligible and completes within the $2^{h-k_0}$ deadline.
The retained score is then at least $p$, so whichever level supplied
it is reliable. This is how the proof obtains a sufficient stage
height **linear in $p$**.

### The fast calculation

The fixed-speed theorem used by both programs is [`Words.Start.engine_slots`](../ShortGCD/Deterministic/Engine.lean).
Its inputs are the actual prepared register entries. If
$x\le 2^{dq}\gcd(x,y)$, the cost is $O(n+q)$ with an absolute
constant, for every valid choice of parameters. The integer $q$ is
a proof variable. One block costs $O(n)$ and either finishes or
reduces the leading argument by a factor greater than $2^{dn}$.
The package, including the arithmetic table, is regenerated at the
new scale. The number of registers is independent of $d,n$.

For an overview of the arithmetic see Sections 3–5 of the
[paper](seeded-gcd.pdf). Three points matter for the formal proof.

1. A displacement denotes a difference of nearby physical values.
   It can be far smaller than their common scale. Two nearby divisors
   can keep the same quotient, making the corresponding remainders
   differ by that quotient times their separation.
   [Signals](../ShortGCD/Deterministic/Signals.lean),
   [Probe](../ShortGCD/Deterministic/Probe.lean) and
   [Gates](../ShortGCD/Deterministic/Gates.lean) prove that the
   operations and the decisions controlling them are simultaneous
   finite circuits. The rounding correction uses observable comparisons.
2. [Table](../ShortGCD/Deterministic/Table.lean) and
   [Round](../ShortGCD/Deterministic/Round.lean) use two integer
   rows with determinant of absolute value one to preserve the gcd
   and obtain a short combination. The normalization and
   [division](../ShortGCD/Deterministic/Division.lean) loops have a
   linear combined budget within a block.
3. At a large drop in scale, the quotient can exceed a whole word.
   [Sample](../ShortGCD/Deterministic/Sample.lean) and
   [Decode](../ShortGCD/Deterministic/Decode.lean) obtain the needed
   information without assuming a quotient bound. [Transfer](../ShortGCD/Deterministic/Transfer.lean)
   constructs the next opening registers. The parameters stay fixed across the transfer.

On the reliable path, $x\le A\le e_i$ and $g\mid\gcd(x,y)$, so we can
take $q=2^h$ when $d\ge p$. After obtaining $m=\gcd(x,y)$ compute
$\gcd(B,\gcd(A,m))=g$. The restriction $2r\le h$ gives
$8b_r+6\le62\cdot2^h$ for the cleanup allowance.
[Execute.lean](../ShortGCD/Deterministic/Execute.lean) combines all of
this, including the early termination case.

## Why the estimates survive compilation

For a fixed path of height $h$, the two geometric sums of $2^r$ and
$2^{h-r}$ over levels are both $O(2^h)$. [Node](../ShortGCD/Deterministic/Node.lean)
implements one step and [Path](../ShortGCD/Deterministic/Path.lean)
proves the telescoping estimate and the invariant on the best offer.
[Guard](../ShortGCD/Deterministic/Guard.lean) proves a useful
property even outside the invariant. All computed data are multiples of
the gcd. Any positive value dividing both inputs must therefore be the
gcd, including a value read from a timed-out computation.
[Sweep](../ShortGCD/Deterministic/Sweep.lean) pays for the paths and
the jumps between them, for a total of $O(2^H)$ in a stage.
[Stages](../ShortGCD/Deterministic/Stages.lean) adds ordinary Euclid,
and [Race](../ShortGCD/Deterministic/Race.lean) accounts for all
earlier stages by a final geometric sum.

The intermediate language in [Expr](../ShortGCD/Deterministic/Expr.lean)
has real-valued data expressions for reasoning about displacements and
a separate type for counters. Data operations are zero, copy, remainder,
comparison and conditional selection. There is **no conversion** from a
counter to an input datum. [Process](../ShortGCD/Deterministic/Process.lean)
composes finite circuits and charges repeated transitions.
An encoding may omit mathematical parameters used in the proof, so
proving a transition requires expressing its output from the visible
registers alone.

[Meters](../ShortGCD/Deterministic/Meters.lean) represents counter $c$
by positions $i$ and $i+c$ in an ordinary Euclidean sequence, storing
a consecutive pair at each position. Increment advances the upper
position, and positive decrement advances the lower one. A separate
Euclidean computation handles any input too short to support the
required positions. The alternative at zero divisor in an intermediate
expression is a copy, implemented by branching before division.
Comparison can be reduced to guarded remainders and zero tests.
[Blocks](../ShortGCD/Deterministic/Blocks.lean) and
[Compile](../ShortGCD/Deterministic/Compile.lean) give a finite program
with exactly one command on each nonhalting line. All the repeated
circuits have fixed size. The compilation overhead is independent of
the operands, level, and target speed.

In particular there is an absolute $D$ such that, for each positive
$q$, there is $M_q$ with

$$
 H\ge M_q,\quad u\le 2^{q2^H}\quad\Longrightarrow\quad
 t(a,b)\le D(2^H+1).
$$

Given $p$, choose $q=2Dp+1$ and take the least such $H$.
If $H=M_q$, use $C_p=D(2^{M_q}+1)$. Otherwise
$2^{q2^{H-1}}<u$, and $p\max(0,t-C_p)\le q2^{H-1}$.
This proves the integer estimate. No part of the parameter choice
enters the program. The linear bound in $\ell$ follows by stopping the
analysis when the ordinary run fits the stage.

For the search in `Acceleration`, $M_q$ can be taken linear in
$q+1$. Thus $C_p\le2^{C(p+1)}$. Let $j=\lfloor(\log_2 L)/(C+1)\rfloor$
and choose $p=j+1$. Then
$\lfloor\log_2 L\rfloor+1\le(C+1)p$ and
$p\,2^{C(p+1)}\le2^{j+C(j+2)}\le2^{2C}L$. The bound follows with
$B=(C+1)(2^{2C}+1)$ in [`Acceleration.logarithmic`](../ShortGCD/Acceleration/Rate.lean).

## Counting the recursive machine transitions

The [translation](../ShortGCD/RegisterRecursion.lean) makes a
function of $k$ registers for each line. A call to the next line
passes the registers as arguments, with just the assigned argument
replaced when applicable. All calls are in tail position. The
[recursive machine](../ShortGCD/Recursive.lean) uses the transition
rules of [Table 1 on p. 75](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=81).
The combined stack length is at most $2k+4$ on every reachable state.

For a register run with $n$ instructions including the halt, $c$
remainders and $d$ zero tests, [`Register.Run.timing`](../ShortGCD/TransitionCount.lean)
gives the exact count

$$
    (k+2)n+3c+5d+1\le (k+7)n .
$$

Entering each line costs one composition, $k$ variable passes
and one internal call. A remainder expression adds three
transitions over the cost of a variable. A conditional adds the
branch setup, the composition, pass and external call for the
zero test, and the choice of branch. The final return adds one
pass. Each instruction uses at most one test or remainder and the
halt has no test. [`Machine.Timed.complete`](../ShortGCD/TransitionCount.lean)
shows that with one body per symbol any prefix can finish using the
remaining budget of a complete run. [`Acceleration.all_transitions`](../ShortGCD/Acceleration/Transitions.lean)
applies this to the gcd program. There is no uncharged traversal
of an argument list hidden in the asymptotic bound.

## An alternative initialization

The separate [`Deterministic.counterexample`](../ShortGCD/Deterministic/Main.lean)
proves the same conclusion with $C_p$ finite for each $p$.
Its quantitative refinement
[`Deterministic.quantitative_counterexample`](../ShortGCD/Deterministic/Quantitative.lean)
bounds $C_p$. Put $T(0)=1$ and
$T(i+1)=2^{T(i)}$. At speed $p=2^j$ one can take
$C_p=T(C(j+1))$ for an absolute integer $C>0$. Accordingly there are
absolute $B,K>0$ such that, **for every integer $v\ge u$**, the bit
length $L=\lfloor\log_2 v\rfloor+1$ satisfies

$$
   2^{\lfloor(\log^*L)/K\rfloor}\ t(a,b)\le B L,
   \qquad \log^*L=\min\{r:L\le T(r)\}.
$$

### The earlier search

The input to a local search consists of $e_t,e_{t+1},z=e_{t+n_r}$
and the level $r$. It enumerates a bounded set of descriptions. Each
description proposes a speed $d\le r$, a block length $n\le r$,
an integer table and an offset in the first half of the window.
At that offset write the consecutive pair as $A,B$. Short sequences
of remainder instructions on 22 slots propose two values $x>y>0$
and the initial entries for a fast computation. A variable number of
sequences can be encoded in counters and replayed individually.

Two facts about this search are separate.

* **Existence.** For any fixed $p,d$, every sufficiently high level
  with the displayed local ratio bound admits an offer of speed at least
  $d$. [Window.lean](../ShortGCD/Deterministic/Window.lean) finds
  an offset where every forward prefix has bounded average logarithmic
  decrease. If arbitrarily long such segments failed to supply the
  requested finite list of forms, a normalized subsequence would
  converge to an infinite positive Euclidean sequence. The limit ratio
  is irrational and satisfies the bounded-average hypothesis of
  [FixedLimit.lean](../ShortGCD/FixedLimit.lean).
  That theorem supplies the forms at the limit. [Lift.lean](../ShortGCD/Deterministic/Lift.lean)
  transfers the finite computations back to the integer inputs, including
  the lower bounds on the divisors. [Supply.lean](../ShortGCD/Deterministic/Supply.lean)
  encodes them within the search bounds.
* **Soundness.** For a winning offer of speed at least $p$ one has
  $r\ge p$, so $A\le Rz$ with $R=2^{(r+1)2^r+2}$. This inequality is
  used only in the proof. Each positive divisor in a program proposing
  $x,y$ is checked to be at least $z$, so the coefficients of its
  linear forms in $A,B$ have magnitude at most $(R+1)^r$. Put
  $b_r=(r+1)((r+1)2^r+3)$. Try at most $2b_r+1$ divisions of
  Euclid on $x,y$. If this suffices, try both final gcd calculations
  directly, checking that they finish within their cutoffs. Otherwise,
  the rows for $x,y$ must be independent and $R\gcd(x,y)<y$.
  The determinant bounds the extra common factor
  $\gcd(x,y)/g$, making cleanup cheap in the long case as well.

[Trial.lean](../ShortGCD/Deterministic/Trial.lean) proves there is
one search routine and a time bound $T(r)$ independent of the sizes
of $A,B,z$. The proof needs only finiteness at each fixed $r$.
Choose one level $r_0\ge5$ sufficient for speed $p$. For all
sufficiently large $h$, both $2r_0\le h$ and $T(r_0)\le2^{h-r_0}$.
The program therefore retains an offer of speed at least $p$ on
the reliable path. It might come from a different level, which is
why the soundness proof covers **every** eligible offer of sufficient
speed there.

### Making the alternative bound effective

The compactness argument in [Window](../ShortGCD/Deterministic/Window.lean)
suffices for the Main Conjecture. The quantitative proof replaces the
use of compactness by a finite construction. The input to this argument
is the positive segment beginning at the offset selected by
`Window.offset`. Every prefix satisfies $e_0\le 2^{pi}e_i$ for a
known $p$ depending linearly on the speed under consideration.
For $d_i$ the bit length of $e_i\mathbin{\mathrm{div}}e_{i+1}$,
multiplication of $2^{d_i}e_{i+1}\le 2e_i$ gives
$\sum_{i<n}d_i\le (p+1)n$.

### Paying for unusually large digits

Let $H$ bound all the coefficients needed for the initialization.
Start at $K_0=2(p+1)+H$. For a prospective threshold $K$ use
$k=4K$, $R=2^{300k}$, $Q=2^{R^2}$ and window width
$m=(10000k^2)^{10Q+20}$. The next threshold is
$K'=K+100(m+2)K(K+1)$. Use $10^8 t$ such bands, with
$2^t>2(p+1)$, and take $N$ equal to the last threshold.

At least half the positions have $d_i<K_0$. Sum **bit lengths**,
starting with those below $K_0$. If each new band added more than
$10^{-8}$ of the accumulated mass, that mass would double every
$10^8$ bands, exceeding $(p+1)N$. This is the step that lets the
number of bands grow only logarithmically in $p$. See
[Band](../ShortGCD/Deterministic/Band.lean).

For the resulting band $[K,K')$, a digit in this band spoils nearby
positions measured in accumulated bit length. Its total charge is at
most $20000d_i$, proved in [Weight](../ShortGCD/Deterministic/Weight.lean)
by clipping the cumulative sum to an interval of that length. Unspoiled
digits below $K$ supply credit. Other digits below $K'$ incur their
bit length in penalty, and each digit at least $K'$ incurs $(m+2)K$.
The latter total is at most $N/100$ by the choice of $K'$.

[Mass](../ShortGCD/Deterministic/Mass.lean) chooses a position $h$
where every interval starting or ending there has penalty at most
credit. On each side, jumping over intervals witnessing failure
bounds the total excluded credit by the total penalty. In the first
$m$ positions in either direction no digit reaches $K'$. The resulting
two lists have prefix mass at most $kn$ through position $n-1$.
Every prefix of length $n\ge k$ has at least $n/k$ safe sites. At
a safe site, a digit in any interval containing that site has size
at most $k$ plus $1/10000$ of the interval mass. This is
[`two_sided`](../ShortGCD/Deterministic/Light.lean). The proof charges the entire
spoiled region before selecting the cut.

### From a cut to actual register commands

* Put $V_i=e_{h+i}$, $U=V_2$, and reduce earlier values modulo $U$.
  [Residue](../ShortGCD/Deterministic/Residue.lean) uses a two-coordinate
  descent to bound the spacing of the residues.
  [Carry](../ShortGCD/Deterministic/Carry.lean) uses the last positive
  carry before a safe site to give a residue at least $U/2^{4k}$.
  [Boxes](../ShortGCD/Deterministic/Boxes.lean) finds three such values
  in one of $Q$ intervals. Write them as $C,C+x,C+y$ with $0<y<x$.
* [Determinant](../ShortGCD/Deterministic/Determinant.lean) and
  [Cluster](../ShortGCD/Deterministic/Cluster.lean) give $Qx<U$,
  $U\le 2^m y$ and
  $\gcd(x,y)\le 2^{1+k(m+1)}g$. The coefficients on $V_1$ of the
  three residues grow so rapidly that collinearity would amplify
  the first gap beyond the entire interval of length $U$.
* While $C\ge V_R$, take $V_{i+3}<C\le V_{i+2}$ and use the first
  forward safe index at or after $i$. Its distance in bit mass gives
  a local exponent $D\le k^2R$ and $T=2^D$.
  [LocalHeight](../ShortGCD/Deterministic/LocalHeight.lean) separates
  small combinations of the three values $V_i,V_{i+1},V_{i+2}$.
  [Approximation](../ShortGCD/Deterministic/Approximation.lean)
  eliminates $C$ between two close rational approximations. Each
  of two tests can thereby exclude at most one candidate.
* For the survivor $A=qC+H'$ and $C=bH'+C'$, the new center $C'$
  is below $C/2$ and both $C'$ and $H'-C'$ are at least $C/T^{41}$.
  The multiplier $M=qb$ is at most $T^{12}$. On steps crossing any
  safe index $D\le 3k$. Each such step crosses at most $301k$ safe
  indices. [Repetition](../ShortGCD/Deterministic/Repetition.lean)
  shows that one $M\le 2^{36k}$ occurs at least $2k$ times.
* [Transport](../ShortGCD/Deterministic/Transport.lean) checks the
  exact identity
  $$(C+d)\bmod(A\bmod(C+f))=C'+d+Mf.$$
  Use $f=0,x,y$. By retaining both shifts and accumulating a third
  displacement, [Delivery](../ShortGCD/Deterministic/Delivery.lean)
  builds $iMx+jMy$ for any requested $i,j\le k$. One final reduction
  modulo the last center removes that center. Recomputing each operand
  from the inputs keeps the live values within 22 registers.

The guard for positive divisors uses the endpoint of the full segment.
When its length is at least $3N+2$, halving every two steps makes the
endpoint sufficiently small. [FiniteSeeds](../ShortGCD/Deterministic/FiniteSeeds.lean)
gives explicit quadratic bounds in $N$ for the command words and
the logarithm of the cleanup factor. [Startup](../ShortGCD/Deterministic/Startup.lean)
therefore supplies a sufficient level in the actual search.

### From the search level to iterated logarithms

[Growth](../ShortGCD/Deterministic/Growth.lean) tracks height above a
tower of twos. Taking a sum, product or power of quantities bounded
by one tower adds a constant number of levels. The table size,
the CRT integer and the opening coefficients have this property
as functions of speed, proved in [Magnitude](../ShortGCD/Deterministic/Magnitude.lean).
The full search time has the same property as a function of its level
by [`Level.elementary_search`](../ShortGCD/Deterministic/Trial.lean).
This includes the loops on unary counters.

For target $2D\,2^j+1$ with compiler overhead $D$, the initial
threshold has height $O(j+1)$. Each new band adds a constant number
of levels, and there are $O(j+1)$ bands. All subsequent bounds add
only a constant number of levels. The resulting $C_{2^j}$ is at
most $T(C(j+1))$ for a fixed $C\ge1$.
[IteratedLog](../ShortGCD/Deterministic/IteratedLog.lean) chooses
$j=\lfloor(\log^* L)/(2C+4)\rfloor$. When $j>0$,
$2^j T(C(j+1))\le T(C(j+1)+3)<L$. For $j=0$, the additive term
is a constant. This proves the displayed estimate with $K=2C+4$ and
$B=T(C)+1$. All choices in this section are for the proof alone.

## Streams of arbitrary length

[Section 9](seeded-gcd.pdf#page=28) uses the [three-instruction
theorem](#three-instructions-suffice). A [stream](../ShortGCD/Streaming.lean)
begins with an entry in slot 0. A read stores the next entry in a
specified slot, or returns a designated slot at end of input. Every
read counts, including the one that returns the answer. The only
other instructions are remainder and branch on zero.

1. [`Streaming.fold`](../ShortGCD/Streaming/Program.lean) converts
   any binary operation with the scratch-space guarantee into a left
   fold. Each halt serves as the next read. The result slot becomes
   register 0 by an exchange of names in the finite control. The
   time is at most one plus the sum of the binary time bounds.
2. Let $a$ be the first positive entry, $g$ the final gcd and
   $L=\operatorname{bits}(a/g)$. Take $L=1$ for all zeros.
   Each update after the first positive entry can use the ratio of
   the old gcd to the new gcd as its majorant. These ratios telescope.
   [`Streaming.telescope`](../ShortGCD/Streaming/Cost.lean) bounds the
   total bit length, charging one bit for each earlier update. With
   $s=1+\lfloor L/n\rfloor$, `Rate.total` bounds the total cost times
   $\operatorname{bits}(s)$ by $2B(L+n)$, where $B$ is the constant
   from `Primitive.FastGCD`. This gives $O(n+L/\log(2+L/n))$.
3. For [two passes](../ShortGCD/Streaming/TwoPass.lean), first find
   the least positive entry or zero if none exists. Three slots and
   at most seven instructions per additional entry suffice. Use the
   result as the accumulator and scan the entire stream again. The
   same order of growth holds with $a$ the least positive entry.
   [Acceleration/Streaming](../ShortGCD/Acceleration/Streaming.lean)
   applies both constructions to the fixed binary gcd program.

### When does the least entry suffice in one pass?

Fix a length $n$ known to the finite control. With $k\ge n$ registers
[`Streaming.in_place`](../ShortGCD/Streaming/Capacity.lean) takes at
most $8(n-1)+4\lfloor\log_2 u\rfloor+2$ instructions, where $u$ is
the least positive entry divided by $g$, or 1 on an all-zero input.
The [table](../ShortGCD/Streaming/InPlace.lean) keeps a distinguished
entry $x$. On reading $y>0$ it replaces $x$ by $x\bmod y$ and keeps
$y$. If the remainder vanishes, $y$ becomes the distinguished entry.
This preserves all common divisors. At the end $0<x\le ug$ unless
every input is zero. Each subsequent pair of Euclidean divisions
either frees a slot or at least halves $x$.

For $k<n$ there is no time bound even on positive streams ending in 1
if the program must answer correctly on all positive streams of length
$n$. The proof has three steps.

1. [Forms](../ShortGCD/Streaming/Forms.lean) and
   [Cell](../ShortGCD/Streaming/Cell.lean) construct a box of prefixes
   on which **all** remainder terms of depth at most $h$ are linear,
   with constant zero-test answers. There is no restriction on the
   number of terms at a given depth.
2. [Collision](../ShortGCD/Streaming/Collision.lean) gives a single
   prefix $X$ of $m=n-1$ multiples of $d$. For **any** choice of
   fewer than $m$ retained terms there is a perturbation $Y$ inside
   the box with identical retained values and a different gcd after
   appending $d$. The proof counts tuples on a grid and takes the
   difference of two perturbations with equal tuples.
3. [Prefix](../ShortGCD/Streaming/Prefix.lean) replays the actual
   program on $Y$. The last read overwrites a slot, so only $k-1$
   old values must agree. If at most $h$ remainders were used before
   that read, the program would have identical states on $(X,d)$ and
   $(Y,d)$ just after the read. [Lower](../ShortGCD/Streaming/Lower.lean)
   concludes that more than $h$ calls are necessary **before** the
   final entry, even on $(X,1)$. Taking $h$ of order $\log\log A$
   keeps all entries at most $A$ for every sufficiently large $A$.

[`Streaming.capacity`](../ShortGCD/Streaming/Capacity.lean) combines
the two directions. A correct program running in bounded time when
the last entry is 1 exists exactly when the length fits in the registers.

## Fibonacci and Lucas pairs

The [companion paper](lucas-gcd.pdf) gives a shorter algorithm for
the pairs $gP_N=g(U_N,U_{N-1})$ with $U_0=0$, $U_1=1$,
$U_{i+2}=cU_{i+1}+U_i$, and $g,c,N\ge1$. It extends
[Pratt's nondeterministic Fibonacci bound](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=95)
to a deterministic program with a fixed number of registers and
a constant independent of the repeated quotient $c$.

1. [Probe](../ShortGCD/Lucas/Probe.lean) uses the reflection
   identity modulo $U_m$ to test whether a jump of even gap $k$
   can safely go from $P_n,P_{n-k}$ to $P_{n-2k}$.
   [Strides](../ShortGCD/Lucas/Strides.lean) keeps four pairs at
   offsets $0,v,u,u+v$. The gaps start at $(4,2)$ and grow to
   $(u+v,u)$ after four successful tests. On failure the first
   jump supplies a term with positive index at most $u+v+2$.
2. [Projection](../ShortGCD/Lucas/Projection.lean) uses two adjacent
   residues to get a sequence term of bounded index regardless of
   the signs in the reflection formula. [Fold](../ShortGCD/Lucas/Fold.lean)
   takes the smaller of two projections. A gap $u+v$ gives a new
   index bound $u+2$. Reflecting once more recovers the preceding
   gaps $(v,u-v)$. No stack or index register is needed.
3. [Search](../ShortGCD/Lucas/Search.lean) proves the invariants
   and [Circuit](../ShortGCD/Lucas/Circuit.lean) implements the search
   in at most $4\operatorname{bits}(N)$ passes plus initialization
   and output. [Restart](../ShortGCD/Lucas/Restart.lean) repeats it
   at Euclidean positions $0,1,3,7,\ldots$ with a second Euclidean
   walk to measure the budget.
4. [Combine](../ShortGCD/Deterministic/Combine.lean) checks the
   current outputs of two searches by divisibility on every tick.
   All expressions preserve common divisors. Neither search needs
   a reliable halt signal. [Upper](../ShortGCD/Lucas/Upper.lean)
   shows that the gcd is offered within $3(j+4\operatorname{bits}(N))$
   ticks whenever the sorted pair reaches $gP_N$ at position $j$.
   [Main](../ShortGCD/Lucas/Main.lean) gives this bound up to a
   constant factor alongside the two general bounds, for both the
   three-instruction table and the tail-recursive machine.

For the lower bound, [Band](../ShortGCD/Lucas/Band.lean) bounds a
signed coefficient in every available value after each parallel
round. Put $p_d=\lceil2^{d+1}/3\rceil$. When $N>p_d$ the least
positive value after $d$ rounds is $gU_{N-p_d}$.
[Attainment](../ShortGCD/Lucas/Attainment.lean) reaches it using
just $d$ serial calls or fewer. [Cover](../ShortGCD/Lucas/Cover.lean)
and [Optimal](../ShortGCD/Lucas/Optimal.lean) give the exact
Fibonacci threshold $N\le p_d+2$ for generation in $d$ calls.
When $N\ge3$ the [exact zero-test cost](../ShortGCD/Lucas/Certificates.lean)
is $\min(N-2,G+2)$ by the formula below. For general inputs with Euclidean
quotients at most $Q$, [QuotientDepth](../ShortGCD/QuotientDepth.lean)
bounds every positive result $x$ of $d$ parallel rounds by
$\max(a,b)\le (Q+3)^{2^d}x$.

## The exact price of certification

For $a>b>0$ write $G$ for the fewest remainder calls to generate
the gcd $g$. The [companion paper](remainder-certificates.pdf)
proves that the fewest facts certifying it with zero tests is
$\min(\ell,G+2)$. Euclid gives one bound. The other comes from
taking a shortest generation and checking $a\bmod g=b\bmod g=0$.

1. The [realization lemma](../ShortGCD/Residues/Realize.lean)
   assigns increasing images by the Chinese remainder theorem.
   It allows a [test for sufficiency](../ShortGCD/Residues/Closure.lean)
   when there is only one strict exact division.
2. A certificate with at most $G+1$ facts must devote $G$ of them
   to distinct new positive outputs. The remaining fact must be a
   strict exact division. Propagating divisibility from that fact
   forces the [whole Euclidean path](../ShortGCD/Residues/Rigidity.lean).
   The lower bound survives [free comparisons](../ShortGCD/Residues/Comparison.lean).
3. On a chosen input the [program construction](../ShortGCD/Residues/Optimal.lean)
   attains the intrinsic cost with at most $\max(2,H_0-1)$ registers.
   It saves the first remainder $r$ and finishes by taking the gcd
   of the candidate with $r$ and then with $b$. This guarantees
   correctness even if the candidate was wrong.
4. With only two registers the [replay argument](../ShortGCD/TwoRegisters.lean)
   rules out every productive first move except the Euclidean one.
   [Exact instruction counts](../ShortGCD/TwoRegisterOptimal.lean)
   require totality. The [third register](../ShortGCD/RegisterSeparation.lean)
   already permits an unbounded speedup.

## Searching for a short computation

The [search paper](remainder-search.pdf) studies the cost of finding
the gcd on all inputs with $G\le h$. Each program may depend on $h$.
A single [family of CRT tables](../ShortGCD/Search/Diagram.lean)
realizes the two lower bounds. Every strict remainder produces a new
formal pair, with one [possible exception](../ShortGCD/Search/Free.lean)
at which the answer is the gcd. The exception has
[generation cost](../ShortGCD/Search/Cost.lean) equal to the number
of distinct non-input subterms of its code.

1. Write $M_h$ for the number of terms of exact size $h$ and $W_h$
   for the cumulative count excluding inputs. Any set closed under
   taking operands that contains all terms of size $h$ must contain
   [every earlier term](../ShortGCD/Search/Count.lean). The
   [factorial bounds](../ShortGCD/Search/Graphs.lean) follow by
   counting addressings of the subterms.
2. With free comparisons an [adaptive strategy](../ShortGCD/Search/Query.lean)
   must generate all $W_h$ terms on a path where the exception is
   hidden. Evaluating one symmetric remainder per term and selecting
   the least positive value [attains this bound](../ShortGCD/Search/Minimax.lean).
3. With only the zero test, even after generating the answer the
   program need not have identified it. A [tag](../ShortGCD/Search/Tags.lean)
   follows the dividend of each strict remainder. Until a tag first
   occurs on a divisor we can [replace every value carrying that tag](../ShortGCD/Search/Probe.lean)
   by the gcd. This gives a [second charge](../ShortGCD/Search/Recursive.lean)
   of $M_h$ on the recursive machine.
4. A matching program to leading order [sorts](../ShortGCD/Search/Sort.lean)
   only terms of size at most $h-2$. At the [final level](../ShortGCD/Search/FinalLayer.lean)
   all operand orders are then known. Each term costs at most one
   remainder to produce and one to [test against the current candidate](../ShortGCD/Search/Select.lean).
   The [compiler](../ShortGCD/Search/Programs.lean) gives a total
   program at each cutoff. The [limiting ratio](../ShortGCD/Search/Ratio.lean)
   is two.

Section 6 of the search paper determines the leading expected cost and
least hard budget under randomization, also allowing errors. The
[measurable tape lower bounds](../ShortGCD/Search/Tape/Random.lean)
and [both limits](../ShortGCD/Search/Batch/Limits.lean) are formal.
Run `python3 scripts/check_random_search.py` for finite examples.
The separate written proof in
[Leading constants for trees with shared subtrees](shared-subtrees.pdf)
identifies the asymptotic equivalent for $M_h$ and $W_h$. Run
`python3 scripts/check_search.py` to compare two independent counts.
With SymPy installed, `python3 scripts/check_airy.py` checks the
Taylor coefficients in the analytic proof.

## Checking the proof

The key definitions for an independent review are
[`Register.Program` and `Program.Returns`](../ShortGCD/RegisterProgram.lean),
[`Register.All`](../ShortGCD/TotalGuess.lean),
[`Program.Deterministic`](../ShortGCD/Deterministic/Blocks.lean)
and the two definitions
[`Deterministic.MainConjecture`](../ShortGCD/Deterministic/Main.lean)
and [`Recursive.MainConjecture`](../ShortGCD/Acceleration/Main.lean).
They specify the model and the statement being refuted.
[Tail.lean](../ShortGCD/Deterministic/Tail.lean) transfers the result
to the recursive machine. The code uses one body per symbol and both
stacks together have length at most $2k+4$ at every reachable state,
where $k$ is the fixed number of registers.

From the project root, verify the deterministic paper and replay
the selected proofs with their dependencies.

```sh
./scripts/check.sh seeded-gcd
./scripts/replay.sh seeded-gcd
```

For the other results discussed here, use the corresponding
[per-paper commands](../docs/VERIFICATION.md). Running
`./scripts/check.sh` builds the entire library, audits all project
constants and checks every paper and computational transcript.

These checks address proof validity relative to the formal
definitions. Identifying those definitions with the
[book's model](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=96)
remains a mathematical reading for reviewers.
