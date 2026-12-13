# A logarithmic lower bound with three recent values

The [paper on relative slopes](lower-bounds.pdf) includes the three-value argument and its generalization to a fixed number of live values. This note also discusses the limits of counting entire computation graphs. See the [paper on histories and divisor ranks](quotient-chains.pdf) for a stronger theorem at arbitrary cuts and [packed divisors](packed-divisors.pdf) for the failure of a universal power saving, even allowing $2^{O(k\log(k+2))}$.

Consider a decreasing sequence $V_0=a>V_1=b>\cdots>V_{k+1}>0$.
For $1\le i\le k$, form $V_{i+1}$ by taking the remainder of **any two of the last three values** through $V_i$ (both inputs at the first step). The choices may depend arbitrarily on the input. For instance, after $r=a\bmod b$ one may use $a\bmod r$.

**Theorem.** There are absolute constants $c,\delta>0$ such that for every sufficiently large $a$, for all but $O(a^{1-\delta})$ integers $1\le b<a$, every such sequence reaching $\gcd(a,b)$ has at least $c\log_2 a$ calls. Ordinary Euclid is allowed, so the order of growth is sharp.

In fact there is a constant $C$ such that for any $B\ge0$, outside $O(a\,2^{-B})$ exceptions, **every** such sequence, of **any** length $k$, satisfies

$$
\log_2(a/V_{k+1})\le C(k+B+1).
\tag{1}
$$

Thus even the search for a small positive intermediate value has a limit. A [separate argument below](#a-necessary-condition-that-also-covers-unbounded-stacks) gives a necessary condition for short computations with arbitrary recursion. These are written proofs. The [finite checks](../scripts/check_recent_values.py) test the algebra of the three-value argument. The [fixed-register construction](fixed-register-gcd.pdf) satisfies the sufficient condition for a nondeterministic counterexample at the end of this note. Its short computations use more general paths.

## A more general bound

Normalize values by $a$ and put $t=b/a$. Use $W\ge2$ slots, initially containing $1,t$ and possibly empty slots. A step uses live rows to form

$$
z_i=x_i-q_i y_i,\qquad q_i=\lfloor x_i/y_i\rfloor\ge1,\qquad 0<z_i<y_i.
$$

It keeps the result and any subset of the old rows that fits. A row is an occurrence, with free reuse while live. Write $U_i$ for the second largest value among the **old rows retained after** step $i$, taking $U_i=0$ if fewer than two survive. Set

$$
A_i=\max(1,U_i/y_i),\qquad L_j=\sum_{i=1}^j\log(q_i A_i).
$$

All logs below are base two. Let $m_i$ be the least value seen through step $i$, including the inputs and discarded rows, and $\ell_i=\log(1/m_i)$. Fix $0\le\eta<1/(W-1)$ and put

$$
E_k=\max\big(\{0\}\cup\{L_j-(2+\eta)\ell_{j-1}:1\le j\le k\}\big).
$$

**General bound.** With constants depending only on $W,\eta$, for every $a\ge2$ and $B\ge0$, outside $O_{W,\eta}(a\,2^{-B})$ choices of $b$, every trace as above satisfies

$$
\ell_k\le C_{W,\eta}(k+E_k+B+1).
\tag{2}
$$

In particular, $E_k=O(k)$ suffices for a logarithmic lower bound. The condition concerns the sizes of integers and the operands retained. One need not estimate any slopes to apply it.

For (1), keep the last three rows. At most one survivor exceeds $y_i$, so $A_i=1$. The two-step overlap gives

$$
L_j\le\sum_{i=1}^j\log\frac{V_{\max(0,i-2)}}{V_i}
\le 2\log(a/V_j)=2\ell_{j-1}.
$$

Indeed each adjacent log ratio occurs at most twice. Thus $E_k=0$ with $\eta=0$. To deduce the gcd theorem, exclude the $O(a^{2/3})$ inputs with reduced denominator $a/\gcd(a,b)\le a^{1/3}$ by summing the possible numerators over those denominators. Elsewhere reaching the gcd forces $\ell_k\ge(\log a)/3$. Take $B$ a sufficiently small fixed multiple of $\log a$ in (1).

## Two estimates on the grid

Write each row as $v=c_v+d_v t$ with integral coefficients using the quotients of the trace. Put $D_v=|d_v|$. Every row in $(0,1)$ has $D_v\ge1$. Let $P_i$ be the largest $D_v/v$ seen through step $i$, including discarded rows. In particular $P_0=1/t$.

First fix $0<\tau<1$. Outside $O_\tau(a\,2^{-B})$ grid points **all** integral affine forms taking values $0<v<1$ satisfy $D_v\ge 2^{-B}v^{-(1-\tau)}$. For fixed signed slope $d\ne0$, failure requires

$$
0<\{db/a\}< (2^{-B}/|d|)^{1/(1-\tau)}.
$$

For any $0<h\le1$ at most $ah$ points have fractional part strictly between $0$ and $h$. The nonzero fractions occur at spacing $\gcd(d,a)/a$ with multiplicity $\gcd(d,a)$. The sum over $d$ converges. Applying the result to the minimum gives

$$
\log P_i\ge (2-\tau)\ell_i-B.
\tag{3}
$$

Second, stop at the first $i$ with $P_i\ge a$, possibly zero, or at the end. As in [Sections 5–6 of the slope estimates](remainder-lower-bound.md#5-a-stronger-bound-when-slopes-do-not-fall-too-far), write

$$
Q_i=\min(P_i,a),\quad R_i=\max(P_{i-1},D_{z_i}/y_i),\quad
s_i=\log(R_i/P_{i-1}),\quad e_i=\log^+(Q_i/R_i).
$$

For counting only we may insert a step just before any original call, using its divisor $y$ and a fixed integral combination $X$ of the **other** live rows. Its result $X-qy$ must lie in $(0,y)$, so the integer $q$ is uniquely determined, possibly nonpositive. The result enters the historical peak and leaves the original slots unchanged.

For any fixed sequence of $n$ original and inserted steps, and $0<\sigma<1$, the moment estimate (7) there gives

$$
\frac1a\sum_b 2^{\sigma(\log Q_0+\sum e_i)}\le C_\sigma^{n+1},
\tag{4}
$$

summing on valid inputs and including calls through stopping. Here are the changes to that proof. The cutoff can be $a$ since the grid count $a/(4H)+1\le2a/H$ holds for all bins $H\le a$. For exponent $\sigma$ the initial dyadic sum is bounded by a constant times $\sum_H H^{\sigma-1}$. At a continuing parent, with $R_*$ the minimum of $R$ there, the child sum per piece and quotient when $R_*\le a$ is bounded by a constant times

$$
\sum_{J\ge R_*/2,\ J\ {\rm dyadic}}\frac1J
\max(1,(2J/R_*)^\sigma)=O_\sigma(1/R_*).
$$

If $R_*>a$ all points stop with zero new $e$. The determinant and quotient comparisons hold for every fixed affine $X$ as in Section 6.

Choose $d>W-1$. For a vector $c$ of inserted coefficients put $N(c)=\max(1,\sum|c_v|)$. Weight the sequence by the product of $N(c)^{-d}$ over insertions. The sum of these weights for $k$ original calls is at most $C_{W,d}^{k+1}$. Indeed there are boundedly many slot choices per call, and $\sum_{c\in\mathbb Z^{W-1}}N(c)^{-d}<\infty$ by dyadic summation. By (4), Markov's inequality and a union bound, outside $O(a\,2^{-B})$ inputs, simultaneously for every $k$ and all such sequences,

$$
\sigma(\log Q_0+\sum e_i)
\le C'(k+1)+B+d\sum_{\rm insertions}\log N(c).
\tag{5}
$$

Take $C'$ large enough to absorb the exponential factors from (4) with $n\le 2k$ and from the weight sum, leaving a summable factor $2^{-k}$. This includes the original sequences with no insertions.

## Combining forward growth with backward substitution

On the original trace define

$$
g_i=3+\log(q_i A_i)-s_i,\qquad \Gamma_j=\sum_{i=1}^j g_i.
$$

Since $D_{z_i}\le P_{i-1}(x_i+q_i y_i)$, we have $2^{s_i}\le 2q_i+1\le3q_i$, so $g_i>0$. Forward growth through stopping satisfies

$$
\log Q_j+\Gamma_j\le L_j+3j+\log Q_0+\sum_{i=1}^j e_i.
\tag{6}
$$

This follows by summing $\log Q_i-\log Q_{i-1}\le s_i+e_i$.

We now prove that, at **every** prefix $n$ strictly before a crossing, including the end if there is no crossing,

$$
\sigma\ell_n\le d\Gamma_n+O_{W,d,\sigma}(n+B+1).
\tag{7}
$$

If $w=m_n<t$, take its first occurrence $h$. Let $r\le h$ be the last call through $h$ with $P_{r-1}m_{r-1}\le D_w$. There is one since $P_0m_0=1$. Work backward from the single row $w$, eliminating calls $h,h-1,\ldots,r+1$ by substituting their definitions. At the cut just after call $i$, write

$$
w=\alpha z_i+\sum_{v\ {\rm surviving}} c_v v,\qquad
S=|\alpha|+\sum_v|c_v|.
$$

This is an identity of affine forms. Substituting $x_i-q_i y_i$ gives a new coefficient norm $S'\le S+q_i|\alpha|$. The crucial inequality is

$$
1+S'\le 2^{g_i}(1+S).
\tag{8}
$$

To see it, abbreviate $P=P_{i-1}$, $y=y_i$, $A=A_i$. At most one survivor exceeds $Ay$. The value identity bounds the absolute contribution of that row by $w+|\alpha|z_i+\sum_{\rm others}|c_v|v$. Since $w<y$ by first occurrence and $z_i<y$, this gives

$$
\sum_v |c_v|v\le (1+2S)Ay.
$$

Taking signed slopes and using $D_w<Pm_{i-1}\le Py$ by the choice of $r$ now gives

$$
|\alpha|D_{z_i}\le D_w+P\sum_v|c_v|v\le 2(1+S)PAy.
$$

If $s_i>0$, divide by $D_{z_i}=2^{s_i}Py$ to get
$|\alpha|\le 2(1+S)A\,2^{-s_i}$. This last bound also holds when $s_i=0$ since $|\alpha|\le S$. Consequently

$$
1+S'\le(1+S)(1+2q_i A\,2^{-s_i})
\le (1+S)8q_i A\,2^{-s_i},
$$

using $2^{s_i}\le3q_i$. This proves (8). The use of the value identity here matters when the dividend itself has a large slope.

At call $r$ substitute the dividend and collect **all** multiples of $y_r$ separately. This leaves

$$
w=X-qy_r,\qquad \log N(c(X))\le 1+\sum_{i=r+1}^h g_i,
$$

since the norm starts at one and collecting coefficients off $y_r$ does not increase it. As $0<w<m_{r-1}\le y_r$, this gives a valid inserted step just before $r$. Its $R$ is at most $D_w/m_{r-1}$ by the choice of $r$. Its relative slope $D_w/w$ already occurs in the prefix, hence is below the cutoff. Its $e$ is at least $\log(m_{r-1}/w)$.

Repeat with the prefix ending at $r-1$ until the minimum is $t$. The intervals $[r,h]$ are disjoint. In forward order every inserted row occurs in the original computation before the next insertion, so the pre-insertion peaks agree with the originals. Thus $\log Q_0$ plus the inserted $e$'s is at least $\ell_n$, and the sum of the vector log norms is at most $n+\Gamma_n$. Applying (5) proves (7), also when $m_n=t$.

## Finishing the proof

Choose $\sigma<1$ sufficiently close to one, $d>W-1$ sufficiently close to $W-1$, and $\tau>0$ sufficiently small that $(d/\sigma)(\eta+\tau)<1$. Work off the exceptional sets for (3) and (5). Let $j$ be the stopping index for a trace of length $k$. Always $\ell_k\le\log Q_j$. Indeed every positive value is at least $1/a$, and without crossing $P_k\ge1/m_k$. For $j=0$ use (5) directly.

For $j\ge1$ put $\ell=\ell_{j-1}$ and $H=k+B+1$. By (3), (5), (6) and the definition of $E_k$,

$$
(2-\tau)\ell-B\le\log P_{j-1}\le\log Q_j
\le (2+\eta)\ell + E_k-\Gamma_j+O(H).
$$

Therefore $\Gamma_j\le(\eta+\tau)\ell+E_k+O(H)$. On the other hand, (7) gives $\ell\le(d/\sigma)\Gamma_j+O(H)$. Absorbing the term in $\ell$ gives $\ell=O(E_k+H)$, and the upper bound on $\log Q_j$ proves (2).

## Repeated use of older dividends

Even two slots can keep $a$ and repeatedly replace $v$ by $a\bmod v$. Here $A_i=1$ but the same dividend can be used across many successive decreases. For example take $T_i=i(i+1)/2$, $a=2^{T_n}$ and

$$
b=a\sum_{i=1}^n(-1)^{i-1}2^{-T_i}.
$$

The successive divisors normalized by $a$ are
$t_i=\sum_{h=i}^n(-1)^{h-i}2^{T_{i-1}-T_h}$. They satisfy $t_i=2^{-i}(1-t_{i+1})$ with $t_{n+1}=0$ and $0<t_{i+1}<t_i$ for $i<n$, by the alternating bounds. Hence the first $n-1$ positive calls have quotients $2^i$. Here $L_{n-1}=T_{n-1}$ while $\ell_{n-2}=n-1+O(1)$. The sequence need not reach the gcd. It shows why bounding $E_k$ by a constant times the length for every trace cannot work.

For a fixed choice of operands, each step forces $y_i\mid x_i-z_i$ in the original integer units. Our original counting target was a bound of $C_A^{k+1}p^{1-\delta_A}$ on the number of inputs $(p,b)$ producing $1$ per normalized cost-$k$ scheme of fixed arity $A$, on a common infinite sequence of primes. The next argument explains why that would imply a logarithmic lower bound and hence why it fails for sufficiently large fixed arity.

### Why the counting target would suffice

Fix $A\ge2$. Unroll a convergent numeric computation, discard the tests and keep the selected branches. Allow projections, binary remainders and simultaneous substitutions with at most $A$ arguments. In a substitution the arguments are evaluated once and their results are the new environment for the body. Cost counts all the argument and body remainders. This covers a program of maximum function arity $A$ even with an unbounded call stack.

Normalize from the leaves. Replace a substitution whose body is a projection by the selected argument. If all arguments are projections, rename the free input positions in the body. This preserves every convergent result at no greater cost. Every remaining substitution has at least two positive-cost children, the body and at least one argument. Deleting variable leaves gives a tree with at most $k-1$ substitutions for $k\ge1$ remainder nodes, by summing outdegrees minus one. Restoring leaves gives $O_A(k+1)$ nodes with finitely many labels and bounded degrees. Preorder encoding now gives at most $D_A^{k+1}$ schemes. Consequently the proposed bound, summed up to $k=c_A\log p$ for small enough $c_A>0$, would leave $o(p)$ hits. Every other $b$ would force a longer computation, since $\gcd(p,b)=1$.

Conversely, the [single program](../ShortGCD/ReducedCost.lean) covers every $1\le b<p$ with cost $o(\log p)$, uniformly as the prime $p$ grows. The resulting number of schemes is $p^{o(1)}$. Some one scheme therefore has $p^{1-o(1)}$ hits. This rules out the target even with bounded storage.

### A necessary condition that also covers unbounded stacks

On a two-dimensional set of inputs there is a useful reduction without any bound on the number of live values. Let $\mathcal F_k$ be **any** family of at most $D^{k+1}$ fixed schemes with $k$ remainder calls on two inputs, including the normalized schemes just described. For an evaluation set

$$
F=\prod_{i:\ z_i>0}\max(1,q_i).
$$

A zero result need not contribute its quotient. No hypothesis is made about the order or size of the remainders.

**Proposition.** For $0<\varepsilon<1$ and $B\ge0$, outside $O_{\varepsilon,D}(N^2 2^{-B})$ coprime pairs $1\le b<a\le N$, every evaluation in every $\mathcal F_k$ with positive integer output $w$ satisfies

$$
(2-\varepsilon)\log(a/w)\le \log F+C_{\varepsilon,D}(k+B+1).
\tag{9}
$$

For example, fix $\varepsilon>0$ small. Outside $O_{\varepsilon,D}(N^{2-\delta})$ coprime pairs with $N/2<a\le N$ for some $\delta>0$, any such computation producing $1$ in at most $c_{\varepsilon,D}\log N$ calls must have $F\ge N^{2-\varepsilon}$. Apply (9) with $\varepsilon/2$ and take $B$ and the cost bound to be sufficiently small multiples of $\log N$.

**Proof.** Put $\tau=\varepsilon/3$. Apply the grid regularity behind (3) separately for each $a\le N$, discarding $O_\tau(N^2 2^{-B})$ pairs in total. Every surviving normalized output $v=w/a$ strictly below one has $D_v\ge2^{-B}v^{-(1-\tau)}$.

Fix a scheme and a history specifying a zero symbol at every zero output and the nonnegative integer quotient at every positive output. This determines a single affine output row. Indeed one can assign the identically zero form to every zero output and propagate all the other forms using the specified quotients, including through substitutions. For this fixed row and $0<h\le1$, all surviving hits with $0<v<h$ lie in an interval in $t$ of length at most

$$
h/D_v\le 2^B h^{2-\tau}.
$$

A constant row has no such hits. Distinct reduced fractions with denominators at most $N$ are separated by at least $N^{-2}$ by cross multiplication. If $h\le1/N$ there are no hits. Otherwise the extra point in the interval count is absorbed and the number of hits is at most $2N^2 2^B h^{2-\tau}$.

Choose $h$ separately for each history by

$$
h^{2-\tau}=2^{-2B-C(k+1)}F^{-(1+\tau)}.
$$

For each scheme the sum of $F^{-(1+\tau)}$ over all histories is at most $(2+\sum_{q\ge1}q^{-1-\tau})^k$, counting the zero symbol and quotient zero separately. Taking $C$ sufficiently large makes the union bound over schemes, histories and lengths at most $O(N^2 2^{-B})$. Elsewhere $v\ge h$. Taking logs and using $(2-\tau)/(1+\tau)\ge2-\varepsilon$ proves (9).

This proof uses the spacing of **distinct reduced fractions**. It gives a result across the box, whereas (1) holds separately at every first input.

For outputs $1$ and $2$, the [forward and backward counts](quotient-chains.md) strengthen this necessary condition. In particular, one chain of dependent calls must already have a large product.

### Why large products cannot be discarded

To see why a proposed refinement also fails, suppose for each fixed arity $A$ there are some $\varepsilon,\delta>0$ and $C>1$ such that for infinitely many common $N$, **each** normalized scheme of cost $k$ has at most

$$
C^{k+1}N^{2-\delta}
$$

coprime hits with $N/2<a\le N$, output $1$ and $F\ge N^{2-\varepsilon}$. Only $k\le c\log N$ for some $c>0$ matters. Indeed (9) covers the smaller products, and summing the proposed count over the exponentially many schemes still gives $o(N^2)$ after decreasing $c$. There are $\Omega(N^2)$ coprime pairs in the range. For example, of the $3N^2/8+O(N)$ pairs in the range, at most $\sum_{d=2}^N(3N^2/(8d^2)+O(N/d))$ have a common divisor larger than one, and $\sum_{d\ge2}1/d^2<1$.

This contradicts the [fixed-register construction](fixed-register-gcd.pdf), which succeeds on all the pairs with uniformly sublogarithmic cost. The short successful computations on almost all coprime pairs in this range must therefore have the large products in (9). The single chain $r_{i+1}=a\bmod r_i$, $r_0=b$, remains a special case of interest. A backward step from $r_{i+1}$ chooses a divisor $r_i>r_{i+1}$ of $a-r_{i+1}$.

### Choosing inputs to exclude an old dividend at the last step

We can exclude the single chain by restricting the box to

$$
a=p+1,\qquad p\ \text{prime},\qquad 1<b<p,\qquad \gcd(a,b)=1.
$$

**No computation on these pairs can first produce $1$ by taking the remainder of $a$ by a generated value.** The divisor would have to exceed one and divide $a-1=p$, hence equal $p$. Every generated value other than $a$ is at most $b$. This excludes the entire fixed-dividend chain regardless of length, even if seeded by other calls. In a mixed computation the final operation first producing $1$ must use a smaller dividend. Earlier uses of $a$ are still unrestricted.

The restricted family is large enough to keep the power savings in (9). For each fixed $0<\rho<1$ there are infinitely many dyadic $N$ with at least $N^{1-\rho}$ primes in $[N/2,N)$. Otherwise $\sum_p 1/p$ would converge by dyadic summation, contradicting the divergence of the harmonic series since $\sum_{n\le x}1/n\le\prod_{p\le x}(1-1/p)^{-1}$. Also $\varphi(a)\gg_\rho a^{1-\rho}$ by the product formula, using $1-1/r\ge r^{-\rho}$ for all sufficiently large prime factors $r$. Thus the restricted family contains $\gg_\rho N^{2-2\rho}$ pairs on these scales, after removing the two excluded endpoints per prime.

Even on this family the proposed large-product count would contradict the upper bound. Choose $\rho$ small compared with both power savings, then the cost coefficient small enough to absorb the scheme count. There must be short computations with a final dividend $b$ or an intermediate row, with the large product already present.

### A sufficient condition for sublogarithmic cost

For the nondeterministic convention that charges the least cost of a convergent computation, the following condition refutes the Main Conjecture under that convention. The [fixed-register proof](../ShortGCD/ReducedCost.lean) establishes the condition in `FixedRegister.pair_rates`. For the deterministic result see [the seeded algorithm](seeded-gcd.pdf). There is one fixed $A$ such that for every integer $p>0$ there is $R\ge1$ with the following property. On every pair $x>y>0$ with $x/\gcd(x,y)\ge R$, some scheme of that arity and cost $k$ produces a value $w$ with

$$
0<w\le x\,2^{-p(k+1)}.
$$

To see the amplification, keep the originals $a,b$ in caller frames, put $g=\gcd(a,b)$ and start with candidate $m=a$. Every generated value is a multiple of $g$. While $m>R^2 g$, choose $X$ from $a,b$ with $\gcd(X,m)\le\sqrt{gm}$. Such a choice exists because $\gcd(a,m)\gcd(b,m)\le gm$ by the gcd-lcm identity. Then $X\bmod m>0$ and the pair $(m,X\bmod m)$ qualifies. Spend one call forming this residue and $k$ calls making $w$, then use $w$ as the new candidate. The total cost of these stages is at most $\log(a/g)/p$ by telescoping. Compute $\gcd(b,\gcd(a,m))$ by Euclid in at most $2R^2$ more calls, since positive values in each descent decrease by at least $g$.

All the choices are available to one finite nondeterministic source. For each arity up to $A$ it can return an argument, take the remainder of two recursively generated results, or recursively generate a tuple and continue on it. The stage can pass $m$ once to a binary continuation with the chosen original, and return its result to the caller. The bounds $p,R$ select paths externally. Verification needs two final divisibility tests by remainder and a positive candidate, with divergence on failure. Every accepted result is the gcd, and ordinary Euclid ensures a convergent path. The fixed source therefore has cost at most $\log(a/g)/p+2R^2+2$ for every $p$, hence $o(\log a)$.

Bound (1) rules out this route using only the decreasing three-value paths as the short schemes. Take $B$ a large constant so that some $b$ survives on each sufficiently large prime grid, then $p>C(B+1)$. The same reasoning applies to (2) with any fixed bound $E_k\le C_0(k+1)$.
