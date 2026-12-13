# Discrete moments and finite decision trees

[Packed divisors](../paper/packed-divisors.pdf) · [Theorem index](THEOREMS.md) · [Verification](VERIFICATION.md)

A decision procedure that separates coprime pairs from their doubles
has to generate one on each coprime pair. Could a negative moment bound
force this to take many calls? There is a finite reduction. The proposed
growth hypothesis on the moment fails for every distribution on the
coprime square at the lengths in the packed-divisors theorem.

## From a tree to one scheme

In [Majority.lean](../ShortGCD/Supplement/Majority.lean), a finite tree
starts with $[a,b]$, appends remainders, tests stored values for zero or
one and returns a Boolean. Only the remainder calls are counted. Reads
outside the array return zero and $x\bmod 0=x$. This totalization allows
one to run a fixed scheme on every input after following just one branch
of the tree.

Let $W$ be a nonempty finite set of pairs $a>b\ge2$. Require the output
on $(a,b)$ to differ from that on $(2a,2b)$ for each pair in $W$. A
coprimeness test on $W$ and its doubles must do this when $W$ consists
of coprime pairs. Correctness on other inputs plays no role.

* [Scaling](../ShortGCD/Supplement/Majority.lean#L75) preserves every
  zero test. Until a one is seen the two executions also agree at
  every test for one. Separation thus forces a hit on the smaller input.
* [The majority argument](../ShortGCD/Supplement/Majority.lean#L214)
  keeps the zero pattern of all registers constant on the surviving set.
  At a new remainder choose the larger of the zero and nonzero classes.
  A zero test is now determined. Follow the false branch of a one test
  since discarded control paths with a true answer have already hit.
  Such inputs stay in the surviving set, and the witness one persists.
  Stop when the survivors have all hit.
* [The conclusion](../ShortGCD/Supplement/Majority.lean#L307) gives,
  if each original run costs at most $k$, a **single** scheme $S$ of
  length $j\le k$ that generates one on at least $2^{-j}|W|$ inputs.
  The two original registers cannot be the witness here.

For a new register value $v$ define $H_\sigma(a,v)=(a/v)^\sigma$
for $v>0$ and zero for $v=0$. If $a\ge M>0$ and $\sigma\ge0$, each hit
contributes at least $M^\sigma$. If the mean of $H_\sigma$ on $W$ were
at most $B^k$ at every new register of every scheme of length at most $k$,
the fraction of hits of the selected scheme would be at most
$k B^k/M^\sigma$ for $B>0$. Thus $2^k k B^k<M^\sigma$ would force a
branch longer than $k$. This is the
[conditional moment reduction](../ShortGCD/Supplement/Majority.lean#L425).

## A uniform obstruction

Write $P_n$ for the coprime pairs $2^{n-1}\le b<a<2^n$, $n\ge4$.
Set $L(n)=1+\lfloor\log_2 n\rfloor$, $K=\mathrm{sizeCost}(2^n)$
and $D=9(K+2)L(n)$. Let $w$ be any nonnegative real weight with
positive total on $P_n$. It may vanish off a single pair.

Each pair admits a shortest, productive graph of length at most $K$,
and the [code count](../ShortGCD/Packed/Graphs.lean) is at most
$(K+2)^{3K}\le2^D$. The [weighted cover](../ShortGCD/Supplement/Obstruction.lean#L99)
gives one graph whose productive, shortest hits carry at least $2^{-D}$
of the weight. Its operand references are converted from newest-first
indices into the chronological scheme $S$ by the
[register correspondence](../ShortGCD/Supplement/Obstruction.lean#L34).
On these hits its final value $v_S$ is exactly one. Hence simultaneously
for all $\sigma\ge0$,

$$
\frac{\sum_{p=(a,b)\in P_n} w(p) H_\sigma(a,v_S(p))}
     {\sum_{p\in P_n}w(p)}
\ \ge\ 2^{\sigma(n-1)-D}.
$$

The [finite statement](../ShortGCD/Supplement/Obstruction.lean#L134)
clears the denominator. The argument still works if every illegal
execution contributes zero. The lower estimate only used legal hits.
Since $D=o(n)$, for every fixed $\sigma>0$ and natural number $A$,
[obstruction](../ShortGCD/Supplement/Obstruction.lean#L194) gives, for
every sufficiently large $n$ and **every** such weight, a scheme of
length $1\le j\le K$ whose mean strictly exceeds
$2^{A(j+2)L(j+2)}$. The width threshold is independent of the weight.
In particular the moment hypothesis cannot hold at budget $K$ for
a fixed $B>0$ and fixed $\sigma>0$. This result concerns all schemes
up to the specified budget. It leaves smaller budgets and restricted
classes of schemes open.

## Related local facts

[Local.lean](../ShortGCD/Supplement/Local.lean) proves the following
statements in the same namespace, `ShortGCD.Moments`.

* Two remainders and zero tests suffice for strict order or equality
  of positive inputs. For example $x<y$ iff $x\bmod y$ is nonzero and
  divisible by $x$.
* A symbolic path replaces $(x,y)$ by $(y,x\bmod y)$ or $(x,x\bmod y)$.
  Start its slopes at $(0,1)$, take each quotient $q_i\ge1$ and require
  $q_i\ge2$ after the second kind of move. Then $\prod_i q_i\le
  2^j |d_y|$ after $j$ moves. The quotient constraints are necessary
  on a positive path. Sufficiency for realizing a symbolic trajectory
  is unnecessary.
* Put $T(x)=1-\lfloor1/x\rfloor x$. For $\lambda>1$ with
  $\lambda+\lambda^{-1}=M$ an integer at least three,
  $T^{2r}(\lambda^{-1})=\lambda^{-3^r}$. Indeed, for
  $z=\lambda^{-d}$, $d\ge1$, the integer $t=z+z^{-1}$ is a power
  trace. Successive quotients $t-1,t+1$ give $z-z^2,z^3$.
  This calculation concerns real Pierce iteration. The
  [Lucas paper](../paper/lucas-gcd.pdf) gives a separate algorithm on
  integer pairs.
* [Endpoint estimates](../ShortGCD/Supplement/Local.lean#L332)
  bound the closed forms for affine intervals under the displayed
  endpoint, slope and sign hypotheses. They do not assert that all
  intervals in an arbitrary graph satisfy those hypotheses. They do
  not sum the estimates over histories.

A contrasting integer example is [the lcm witness](../ShortGCD/Supplement/Majority.lean#L500).
For $k\ge1$, take $a=\mathrm{lcm}(3,\ldots,k+2)-1$ and $b=k+2$.
These inputs are coprime and $k$ steps of $y\mapsto a\bmod y$ reduce
$b$ by exactly $k$. For $k=1$ the first input is smaller than the second.

Run `./scripts/check.sh moments` and `./scripts/replay.sh moments`.
The [finite checks](../scripts/check_moments.py) use integer signs in
quadratic fields, exhaustive mixed paths, an lcm progression and four
weightings of small squares. The [expected output](../validation/moments.txt)
reports peak masses among the selected shortest graphs, one witness
chosen per input before weighting. The Lean proofs use no enumeration.
