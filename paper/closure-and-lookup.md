# A simpler radix construction for closure depth

This companion to [Double-logarithmic depth for gcd and finite tables](closure-and-lookup.pdf) gives the first, simpler bounds using repeated squaring. The paper improves the constants and proves a quantitative lower bound in Lean. The starting point is the closure corollary in [Davies, October 2026](https://hexagonmath.org/2610.00604v1). The upper bounds are proved in [SmallDepth.lean](../ShortGCD/SmallDepth.lean) and [Lookup.lean](../ShortGCD/Lookup.lean). The lower bound invoked below is Theorem 3.1 of van den Dries and Moschovakis, [*Arithmetic Complexity*](https://www.math.ucla.edu/~ynm/papers/ac.pdf#page=6).

## The result

Write $S_j(a,b)$ for the integer closure stages of van den Dries and Moschovakis, starting from $0,1,a,b$ and adjoining sums, differences, integer quotients and remainders in parallel. Write $g(a,b)$ for the first stage containing the gcd. Set

$$
K(a)=\lfloor\log_2\lfloor\log_2 a\rfloor\rfloor
\quad (a\ge2),\qquad K(0)=K(1)=0.
$$

For every positive $a$ and arbitrary natural $b$,

* **Every divisor of $a$** belongs to $S_{3K(a)+3}(a,b)$. In particular $g(a,b)\le3K(a)+3$.
* **Every integer from 0 through $a$** belongs to $S_{4K(a)+6}(a,b)$.

Only $0,1,a$, addition and integer quotient are used. The expression witnessing membership may depend on the target integer. To obtain the gcd, we select the divisor using both inputs in advance. The chosen expression reads only $a$.

Van den Dries and Moschovakis show that $g(x+1,y)>\frac16\log_2\log_2 x$ for positive Pell solutions $x^2-2y^2=1$ with $y>2$. Consecutive solutions grow by a bounded factor, by multiplication by $3+2\sqrt2$. Taking the largest such $x+1\le N$ gives

$$
\max_{1\le b\le a\le N}g(a,b)=\Theta(\log\log N).
$$

The same order holds with just addition and integer quotient alongside the inputs and constants. Restricting operations preserves the lower bound, and the proof below uses only these operations.

## Constructing small products

Write $u\div v=\lfloor u/v\rfloor$ for positive $v$. If $0<n$ and $n^2\le a$, then $q=a\div n\ge n$ and $a=nq+r$ with $0\le r<n\le q$. Thus $a\div q=n$. Since successive divisions combine, for positive $x,y$ with $(xy)^2\le a$,

$$
a\div((a\div x)\div y)=xy.
$$

This gives the effect of a multiplication in three levels. The asymmetric placement of the two arguments saves a level in radix expansion.

Let $B_i=2^{2^i}$, so $B_{i+1}=B_i^2$. Two simultaneous bounds suffice.

1. A term of depth at most $3i+1$ gives $B_i$ whenever $B_i^2\le a$. Start with $1+1$ and use the product identity to square.
2. For each $0\le n\le B_i$ there is a single term of depth at most $3i+2$ giving $n$ on **all** inputs $a\ge n^2$. At level zero this is immediate. To reach $i+1$ we need only handle $B_i<n\le B_i^2$. Write $n=B_i q+r$ with $1\le q\le B_i$ and $0\le r<B_i$. Use
   $$
   (a\div((a\div B_i)\div q))+r.
   $$
   Here the symbols $B_i,q,r$ stand for previously constructed expressions. The first quotient and the expression for $q$ are both ready at depth $3i+2$. Two more quotients and the addition give depth $3(i+1)+2$. The product $B_iq\le n$ satisfies the square condition.

For $k=K(a)$ one has $a<B_{k+1}=B_k^2$. Every integer up to $\sqrt a$ is therefore available at depth $3k+2$. For $d\mid a$ at least one of $d$ and $a/d$ is this small. One final division suffices.

For example, take $a=221$ and $b=91$. To produce their gcd, $13$, use $4=2^2$, $3=2+1$, and then $221\div((221\div4)\div3)+1=221\div18+1=13$. All products here can be replaced by the identity above.

## Filling the interval

We can remove one summand $\lfloor a/2\rfloor$ from the desired $n$ if $n\ge\lfloor a/2\rfloor$, leaving $(n_{\rm rem}-1)B_0\le a$. For a residual $n\ge1$ with $(n-1)B_i\le a$, stop if $(n-1)^2\le a$, since adding one to the small term for $n-1$ suffices. Otherwise set

$$
d=\lfloor a/n\rfloor+1,\qquad r=n-\lfloor a/d\rfloor .
$$

Here $1\le r\le n$, $(d-1)^2\le a$ and $d\ge B_i$. The last inequality follows from $B_i\le n-1$ and $n(B_i-1)\le(n-1)B_i\le a$. Also

$$
(r-1)d=nd-(\lfloor a/d\rfloor+1)d<nd-a\le n,
$$

so $(r-1)B_{i+1}\le(n-1)B_i\le a$. Thus use the summand $a\div d$ and continue with $r$. After at most $k+1$ such steps the residual is at most one. Every summand has depth at most $3k+4$, since $d-1$ is small. Including the possible first summand, at most $k+2$ additions suffice. The residual computations choose the term offline and introduce no subtraction into it.

## A single term for a finite table

In [Section 5 of *Arithmetic Complexity*](https://www.math.ucla.edu/~ynm/papers/ac.pdf#page=20), arithmetic depth takes a maximum across equality tests and conditionals. Under this convention, on any finite set of tuples with coordinates in $[1,N]$ the following bounds hold.

| Target | Arithmetic depth |
| --- | --- |
| Any function valued between zero and the largest coordinate | $4K(N)+6$ |
| Any function selecting a divisor of a coordinate, including gcd | $3K(N)+4$ |
| Any predicate with output 0 or 1 | $3K(N)+4$ |

A pointwise expression for each output is already available. To select one, it suffices to separate any two different tuples. Choose a coordinate where they differ and write $n$ for the smaller value. Set $s=\lfloor\sqrt n\rfloor$, $n=sq+r$ with $0\le r<s$, and $u=s-1-r$. Use the test

$$
(X+u)\div s=q.
$$

The quantities $s,u$ have expressions that work for every $X\ge n$. So does $q\le s+2$, by adding at most two to $\min(s,q)$. The test holds at $n$ and fails at every larger integer. Its arithmetic depth is at most $3K(N)+4$. Recursively split the finite set using such a test until each part is a singleton, then use the appropriate output term. The test need not behave in any particular way on smaller inputs. The Lean syntax uses the source convention $x\div0=x$ to make all tests total. Zero coordinates are also allowed in the formal theorems, where zero is separated directly.

The Pell lower bound applies to the arithmetic depth of a gcd table as well. On any input the selected leaf supplies an arithmetic expression in the closure at that depth. Consequently the optimal arithmetic depth of a gcd table on $[1,N]^2$ is also $\Theta(\log\log N)$.

The lookup tree can be very large and can use many tests along a path. Neither finite-table arithmetic depth nor closure depth bounds the sequential cost of a single program using only remainder and a zero test. The [fixed-register construction](fixed-register-gcd.pdf) obtains a sublogarithmic sequential bound for one nondeterministic program using a separate implementation of finite tables by remainders.
