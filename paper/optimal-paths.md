# Where Euclid is exactly optimal

The [Main Conjecture](deterministic-proof.md) uses the size of the
larger input in its proposed lower bound. A different question is
whether one can always save a factor over Euclid's **actual number of
divisions** when that number is large. The answer is no. In fact, for
every prescribed number of divisions there is a single input on which
all correct programs must pay for every one of them.

This AI-assisted note accompanies the proofs in
[OptimalPaths.lean](../ShortGCD/OptimalPaths.lean) and
[RecursiveCertificate.lean](../ShortGCD/RecursiveCertificate.lean).

The [general classification](remainder-certificates.pdf) gives the
cost with zero tests on any $a>b>0$ as $\min(\ell,G+2)$, where $G$
is the generation cost. The construction here forces $G=\ell-1$
even with unlimited parallelism.

## Exact costs

Let $\ell$ count Euclidean divisions, including the final division with
zero remainder. Fix any integers $\ell\ge1$ and $g\ge1$. Set

$$
 q_i=2^{2^i},\qquad
 v_{\ell+1}=0,\quad v_\ell=g,\qquad
 v_i=q_i v_{i+1}+v_{i+2}\quad(i=\ell-1,\ldots,0).
$$

Take $a=v_0$ and $b=v_1$. They have gcd $g$ and Euclidean length
$\ell$. Their exact costs are as follows. The last three rows use the
book's intrinsic complexities, counting remainder facts in generated
certificates.

| Quantity | $g=1$ | $g>1$ |
| --- | --- | --- |
| Minimum calls to generate $g$ | $\ell-1$ | $\ell-1$ |
| Minimum parallel rounds to generate $g$ | $\ell-1$ | $\ell-1$ |
| Gcd with zero tests | $\ell$ | $\ell$ |
| Gcd with zero tests and one tests | $\ell-1$ | $\ell$ |
| Coprimeness with both tests | $\ell-1$ | $\ell$ |

Every converging run of any correct recursive gcd program over remainder
and the zero test takes at least $\ell$ remainder calls on this input.
The program may use nondeterminism, arbitrarily deep recursion and any
number of function symbols. Ordinary Euclid attains the bound.

Taking $g=2$ gives a set on which Euclid is optimal with factor one
and the three intrinsic costs are unbounded. Thus the weak optimality
conditions [(4F-3) and (4F-4) on pp. 150–151](https://www.math.ucla.edu/~ynm/lectures/aricplace/c-aric.pdf#page=156)
of Moschovakis's *Abstract Recursion and Intrinsic Complexity* hold.
The distinction from the stronger (4F-5) is visible in the input sizes.
Since $q_i\le v_i/v_{i+1}<q_i+1$ and
$\prod_{i<\ell}(q_i+1)=2^{2^\ell}-1$, we have

$$
 2^\ell-1\le\log_2(a/g)<2^\ell .
$$

In particular the division count here is of order $\log\log(a/g)$.

## A parallel lower bound

Start with $S_0=\{a,b\}$ and at every round retain all earlier values
and adjoin $x\bmod y$ for **every** $x,y$ already present with $y>0$.
For $0\le i<\ell$ we claim

$$
                    \min(S_i\setminus\{0\})=v_{i+1}.
$$

For example, with $\ell=4$ and $g=1$, the inputs are $37385,16644$.
The new positive values in successive rounds are $\{4097\}$,
$\{256,512\}$ and $\{1,4,9,260\}$. A sequential algorithm can obtain
the minima $4097,256,1$ by following Euclid.

For the proof, the Euclidean path produces $v_{i+1}$ by round $i$.
For the reverse inequality, we maintain the stronger invariant that
every $x\in S_i$ is at most $a$, that $x>0$ implies $x\ge v_{i+1}$,
and that there is a representation

$$
   x=u_x v_i+w_x v_{i+1},\qquad
   u_x,w_x\in\mathbb Z,\qquad 0\le u_x v_{i+1}\le x .
$$

The invariant holds initially by taking the two coordinate vectors.
Suppose $i+1<\ell$. Write a new remainder as $z=x-Qy$, where $Qy\le x$.
This also covers an old value by taking $Q=0$. On changing to the
next Euclidean pair the representation becomes

$$
   z=U v_{i+1}+W v_{i+2},\qquad W=u_x-Q u_y .
$$

Both $u_x v_{i+1}$ and $Q u_y v_{i+1}$ belong to $[0,x]$, so

$$
 |W|\le a/v_{i+1}<\prod_{j=0}^i(q_j+1)=q_{i+1}-1 .
$$

In particular $(|W|+1)v_{i+2}\le v_{i+1}$. This implies $U\ge0$,
since $U\le-1$ would give $z<0$. If $U=0$, any positive $z$ is at
least $v_{i+2}$. If $U\ge1$, then

$$
 z\ge (U-1)v_{i+1}+v_{i+2}\ge U v_{i+2}.
$$

This proves the invariant. The proof only needs the gap inequalities
$a<\lfloor v_{i+1}/v_{i+2}\rfloor v_{i+1}$ for the rounds in question.
The Lean theorem `least_after_rounds` uses this general hypothesis.

Thus the gcd first appears at parallel round $\ell-1$. Every
sequential derivation of length $i$ is contained in $S_i$, so the
generation cost is exactly $\ell-1$ as well.

## Why the final division matters

For distinct positive inputs the [certificate gap theorem](exact-certificates.md)
says that certifying the gcd without one tests requires at least one
more remainder fact than generating it. This gives a lower bound of
$\ell$. The Euclidean path, including the final equation with output
zero and a zero test on that output, certifies the gcd using $\ell$
facts. Under every homomorphism the image of the last divisor is the
gcd of the images of the inputs, by applying the gcd recurrence along
the path. The two remaining rows of the table follow from the same
certificate theorem.

Finally, here is the passage to programs. In any successful evaluation
collect all the distinct remainder equations, including those used to
evaluate arguments, conditions and recursive calls. At most one new
fact appears per charged call. Every operand and result is generated
from the two inputs. Record the zero test at each generated value,
including the inputs. If a map respects these facts, then on the
images of the inputs the program can follow the same body choices and
conditional branches. Induction on the evaluation gives the image of
the original answer at exactly the original cost. Both input images
are positive, so even partial correctness on positive inputs forces
this image to be their gcd. The collected facts therefore form a
certificate. This proves the program lower bound without invoking an
external optimal-process theorem.

The Lean theorem `Evaluation.diagram` establishes this replay property
for arbitrary evaluations. `Evaluation.exact_optimality` states the
simultaneous lower bound for the two-stack recursive machine and
finite register programs. Run `./scripts/check.sh seeded-gcd` for this evaluation theorem
and `./scripts/check.sh lucas-gcd` for the Fibonacci and parallel
bounds. The [verification guide](../docs/VERIFICATION.md) describes
the independent replays.
