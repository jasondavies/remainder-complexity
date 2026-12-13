# Counting short remainder computations in both directions

The [fixed-register construction](fixed-register-gcd.pdf) gives short computations of $1$ on every coprime input. The [earlier counting argument](three-recent-values.md#a-necessary-condition-that-also-covers-unbounded-stacks) shows that on almost all such inputs the product of the positive quotients must be large. We give two further restrictions on those computations.

* **Forward.** On almost all coprime pairs up to $N$, a short computation must have quotient product at least $N^{2-\varepsilon}$ on **one chain of dependent calls**. Even on this chain we can cap the charge for a quotient by the number of choices left by the operands' histories.
* **Backward.** Consider any two values computed by a prefix and then used alone to reach $1$ or $2$ by repeatedly replacing either value by the remainder. The prefix and the suffix have to satisfy a joint lower bound. In the suffix, retaining the divisor is free in this bound. Retaining the dividend costs the rank of one divisor of a known integer in a short interval. This can be small even when the quotient is very large.

Both statements allow arbitrary recursive computation before the cut. [Section 5](#5-all-computation-graphs-via-last-uses) extends the backward argument to a whole computation graph. It gives a logarithmic lower bound for a restricted class with **no bound on storage or on the product of all its quotients**. The extra factors come from calls where both operands are used again.

This note keeps the original harmonic proofs with [finite checks](../scripts/check_quotient_chains.py). The [paper on histories and divisor ranks](quotient-chains.pdf) gives finite estimates and a stronger joint theorem with a [Lean proof](../ShortGCD/Counting/Traversal.lean). The notation differs. Here $N$ bounds the inputs themselves. In the paper $N$ is the bit length and $X=2^N$ bounds the inputs. Lean also verifies the arithmetic restrictions in [Section 1](#1-a-family-where-the-last-operation-is-restricted).

## 1. A family where the last operation is restricted

Let $p,q$ be primes and take

$$
a=p+1,\quad b=2q+1,\quad 2q+1<p<3q,\quad \gcd(a,b)=1.
\tag{1}
$$

Every generated value other than $a,b$ is at most $r=a\bmod b=p-2q<q$. Indeed the first new positive value must be $r$, and every later productive call involving a new value has result below it. Copies and zeros preserve the bound.

A last step $a\bmod y=1$ would require $y>1$ dividing $p$, hence $y=p$, which is unavailable. For $b\bmod y=1$, the divisor is neither input and $y\mid 2q$. Since $1<y<q$, necessarily $y=2$. Thus **at the first occurrence of either $1$ or $2$, a result of $1$ requires a computed dividend**. If the first result is $2$ and an input is the dividend, its divisor must divide $p-1$ or $2q-1$, respectively. The latter two possibilities remain.

See [ShiftedPrimes.lean](../ShortGCD/ShiftedPrimes.lean), especially `Shifted.last_original`. It works with every earlier result available. The more general `Shifted.small_divisor` shows that $(mq+1)\bmod y=1$ with $0<y<q$ forces $y\mid m$.

**Size of the family.** There are $\gg N^2/(\log N)^2$ pairs (1) with $N/2<a\le N$ for all sufficiently large $N$. Take $0.80N<p<0.85N$ and $0.30N<q<0.35N$. These intervals ensure the strict inequalities in (1). We use the prime number theorem for fixed arithmetic progressions and the Brun–Titchmarsh inequality as stated in [Lenstra and Pomerance, Section 11 and Lemma 11.1](https://math.dartmouth.edu/~carlp/aks040111.pdf#page=35).

There are asymptotically $0.05^2 N^2/(\ln N)^2$ prime pairs before the coprimality test. No common factor is even. For each fixed odd prime $s$, a common factor $s$ requires $p\equiv-1$ and $q\equiv-1/2$ modulo $s$, giving a limiting fraction $1/(s-1)^2$. Their sum is bounded above by $\frac14\sum_{j\ge1}j^{-2}<1/2$. To justify the tail, for $K<s\le\sqrt N$ Brun–Titchmarsh bounds each of the two counts by $4N/((s-1)\ln N)$. Thus the fraction excluded here is $O(1/K)$. For $\sqrt N<s\le N$, counting all integers in the two classes gives $O(\sum_{s>\sqrt N}^{N}(N/s+1)^2)=O(N^{3/2})$ pairs. Choose $K$ large and then let $N$ grow. This proves the size claim without assuming any prime tuple conjecture.

## 2. Counting histories on a single dependency chain

Use the ordered grid $\mathcal G_N$ of coprime pairs $1\le b<a\le N$, ordered by $t=b/a$. The argument also works with any subset of this grid. A fixed computation is an acyclic graph on two input nodes. Every other node forms $z=x\bmod y$ from two earlier nodes. Work on the points where all ancestors of the node under consideration are productive, meaning $x>y>z>0$.

This costs little for a family of fixed recursive programs. At bounded arity $A$, for programs whose only numerical operation is remainder and whose initial values are the inputs, there are at most $D_A^{k+1}$ normalized schemes of at most $k$ calls by the [substitution tree count](three-recent-values.md#why-the-counting-target-would-suffice). Represent argument references by edges to the same node, so that argument evaluation is charged once. Every remainder call contributing a positive result has two positive operands, so all ancestors of a positive output are positive. Mark and bypass quotient-zero copies, discard unused calls and select the first desired output node if needed. There are at most $(k+2)2^k$ choices per graph for this reduction. Hence an exponential count still suffices. The proof below applies to any family of at most $D^{k+1}$ such graphs of size $k$.

### The rule for choosing a chain

At node $v$, a history records all quotients in its ancestry, including its own. A history cell is the set of grid points realizing it. Input nodes each have the whole grid as one cell. All cells are intervals in grid order. Indeed the normalized rows are integer affine forms in $t$ once earlier quotients are fixed. The inequalities $0<x-hy<y$, $y>0$ for a specified quotient $h\ge1$ are linear.

For a point at a productive node take its two operand cells $I_x,I_y$ and set $J=I_x\cap I_y$. A quotient $h$ cuts out a child $I\subseteq J$. Write $m_J$ for the number of distinct productive quotients actually taken in $J$. Charge this step the factor

$$
f=\min\left(h,\ m_J,\ \frac{|J|}{|I|}\right).
\tag{2}
$$

Continue backward through the **smaller** of $I_x,I_y$ by cardinality, breaking ties in favor of the dividend. At an input stop. Let $H_v$ be the product of (2) along this chain, with value one at an input. In particular $H_v$ is bounded by the quotient product on that chain. The selection uses only the graph and the grid and is constant on each history cell. For a pair of nodes define $H_{u,v}$ by intersecting their cells and taking $H$ of the smaller cell, with ties going to $u$. This join adds no quotient.

**Cell estimate.** For each $s>1$ there is $C_s$ such that at any node or pair of nodes of a $k$-call graph,

$$
\sum_{\text{nonempty history cells }I} H(I)^{-s}\le C_s^{k+1}.
\tag{3}
$$

For a pair, count nonempty intersections of its two partitions. Neither partition needs to cover the whole grid.

**Proof.** A fixed interval of one partition can meet at most two disjoint intervals of the other partition of size at least its own. If there were three, the middle one would lie strictly inside the fixed interval, contradicting its size. Thus a cell is selected as the smaller parent at most twice. Within one intersection $J$ each quotient gives at most one interval, and

$$
\sum_{I\subseteq J} f(I)^{-s}
\le \sum_{h\ge1}h^{-s}+m_J^{1-s}+
\sum_{I\subseteq J}(|I|/|J|)^s
\le \zeta(s)+2
$$

when there are any children. A join without a quotient costs at most twice the sum of the two parent bounds. For a remainder, the sum at the new node is at most $2(\zeta(s)+2)$ times the sum of the two parent bounds. Induction on depth, at most $k$, gives (3). This proof allows the operand histories to overlap or one operand to be an ancestor of the other.

### Converting cells to hits

Fix $0<\gamma<1$. Discard pairs for which

$$
u a+v b\in\{-2,-1,1,2\},\qquad 0<|v|<N^{1-\gamma}
\tag{4}
$$

for some integers $u,v$. There are $O(N^{2-\gamma})$ of them. For fixed $a,v$ and right side $w$ there are at most two possibilities for $b$ modulo $a$, since $\gcd(v,a)$ must divide $w$. This is one common exclusion for all graphs. Below we also take $a>2$.

On one cell each row is an integral form in $a,b$. If such a row equals $1$ or $2$, then $v\ne0$ and $|v|\ge N^{1-\gamma}$. For a fixed right side the possible $a$'s are spaced by at least $|v|/\gcd(u,v)\ge |v|/2$, and each determines $b$. Thus one cell contains $O(N^\gamma)$ surviving hits.

It follows from (3) that for one graph, off (4), the number of hits of $1$ or $2$ at a specified node with $H\le X$ is at most

$$
O(N^\gamma C_s^{k+1}X^s).
\tag{5}
$$

In particular for every $0<\varepsilon<1$ there are $c,\delta>0$ such that, outside $O(N^{2-\delta})$ pairs, **every** computation in the family reaching $1$ or $2$ in $k\le c\log_2 N$ calls has $H\ge N^{2-\varepsilon}$ at that output. Take $s>1$ close to one and $\gamma$ small so $\gamma+s(2-\varepsilon)<2$, then take $c$ small to absorb the exponential graph count and (3).

A large quotient that has become predictable from the operand histories contributes a factor of one if $m_J=1$. Separate branches with large products cannot combine their products in (5). Neither improvement requires a bound on the call stack.

## 3. Combining the forward count with backward deductions

Consider a productive graph with a specified node of value $1$ or $2$. Select two nodes $u,v$ whose values have gcd at most $2$. This is automatic when the output can be generated from them alone, because every common divisor survives all remainders. It is also automatic for the original input pair.

Suppose the numerical values of $u,v$ can be recovered by the following procedure. The procedure describes the input for counting purposes. It is not part of the algorithm.

1. Start with the specified output and any number of other nodes whose positive values are supplied explicitly. Charge each supplied value $w$ a factor $w$.
2. Orient any subset of the remainder equations $z=x\bmod y$ to recover a third value from two known values. Recovering $z$ costs a factor one. Recovering $x$ costs the positive quotient $h$, since $x=hy+z$. Recovering $y$ costs its rank, starting at one, in the increasing list of divisors of $x-z$ strictly above $z$.
3. Use each oriented equation at most once. The known values and the deductions must suffice to reach both selected nodes.

Let $B$ be the product of these factors. In the divisor rule one may instead give the integer $j=\lfloor\log_2(y/z)\rfloor$ and the rank $r$ among the divisors $d>z$ of $x-z$ with $2^jz\le d<2^{j+1}z$. Charge $(1+j)r$ for this version. Either version is permitted, with one flag per equation. Indeed $d>z$ and $d\mid x-z$ are exactly the requirements for $x\bmod d=z$ when $x>z$.

**Joint bound.** For every $0<\varepsilon<1$ there are $c,\delta>0$ depending only on $\varepsilon,D$ such that, outside $O(N^{2-\delta})$ pairs, every successful graph of size $k\le c\log_2 N$ in the family satisfies

$$
H_{u,v} B\ \ge\ N^{2-\varepsilon}
\tag{6}
$$

for **every** such choice of nodes and procedure. In particular this can be applied with $u,v$ the original inputs and $H_{u,v}=1$ in an arbitrary graph.

**Proof.** Use the exclusions (4) and the same $s,\gamma$ as for (5). The selected nodes, output, orientation flags and set of supplied nodes have at most exponentially many choices in $k+1$. No permutation has to be encoded. Process the first unused oriented equation with both required values known in a fixed index order. Each such deduction can only enlarge the set of known values. The numerical data are attached to the equations, and inconsistent data can be rejected. For any fixed flags the sum of $B^{-s}$ over possible data is at most $\zeta(s)^{3k+2}$, since each of $k+2$ nodes has at most one supplied number and each equation has at most two positive integer labels.

For a fixed pair of history cells and fixed data, both $u,v$ are known as numerical values and as integral linear forms in $a,b$. If the coefficient matrix has rank two, at most one pair realizes them. If it has rank one, both rows are integer multiples of one primitive integral form. The absolute value of that form must be a positive divisor of $\gcd(u,v)$, so it is $1$ or $2$. The spacing argument following (4) gives $O(N^\gamma)$ pairs in this case as well. Rank zero cannot give positive values.

Multiply the sum in (3) by the bound for the sum of $B^{-s}$. The number of hits with $H_{u,v}B\le X$ is at most $O(N^\gamma C^{k+1} X^s)$ per graph for a new $C$ depending on $s$. Sum as for (5). This proves (6), including choices made separately for each input.

## 4. Arbitrary prefixes followed by two live values

Select any pair $u,v$ from an arbitrary prefix. Suppose a suffix reaches $1$ or $2$ using only these two values and two slots. Discard copies, zeros and other steps that do not produce a new value. A productive step from $x>y$ to $z=x\bmod y>0$ keeps either $(y,z)$ or $(x,z)$. If the very last call only returns $z$, either convention is possible for its unused slot. Preceding the very last step, losing both old values would leave only one usable number, so no further new positive result could be produced.

For each step retaining $x$, let $r_i$ be the rank of $y$ among divisors of $x-z$ strictly above $z$ in its interval $[2^{j_i}z,2^{j_i+1}z)$, where $j_i=\lfloor\log_2(y/z)\rfloor$. Let $R$ be the product of these ranks over the steps retaining $x$. An empty product is one.

**Theorem.** With the same quantifiers as (6), after adjusting $c,\delta$,

$$
H_{u,v}\,R\ \ge\ N^{1-\varepsilon}.
\tag{7}
$$

This applies to any such suffix of a successful graph. One can also allow the suffix to be chosen freely after the prefix, since there are at most $2^k$ words specifying the retained operands and polynomially many choices of the starting pair. Input-dependent sorting of the pair requires just one extra bit.

**Proof.** Stop at the desired output and supply the other final value $L$, the larger of the two. Reverse the suffix. If $y$ was retained, supply $h=\lfloor x/y\rfloor$ to recover $x$. If $x$ was retained, supply $1+j_i,r_i$ to recover $y$. The larger coordinate falls by the factor $x/y\ge h$ when $y$ is retained, and stays unchanged otherwise. Hence

$$
L\prod_{y\ \mathrm{retained}} h\le\max(u,v)\le N.
$$

The smaller coordinate falls from $y$ to $z$ at **every** step, giving $\sum j_i\le\log_2 N$. For every $\eta>0$ there is a constant $K_\eta$ such that $1+j\le K_\eta\,2^{\eta j}$ for integers $j\ge0$. Therefore

$$
B\le N^{1+\eta}K_\eta^k R.
$$

The starting pair has gcd at most two. Apply (6) with $\varepsilon/3$, take $\eta=\varepsilon/3$, and reduce $c$ so $K_\eta^k\le N^{\varepsilon/3}$. This proves (7).

### Consequences

* If the prefix consists of the inputs, any successful short two-slot path needs $R\ge N^{1-\varepsilon}$. In particular, a fixed bound on the ranks gives an $\Omega(\log N)$ lower bound on almost all pairs. The quotients can be arbitrarily large. The conclusion also holds when the geometric mean of the charged ranks over **all** steps (with ones at uncharged steps) is bounded.
* More generally fix $\alpha<1$. Even after a prefix with $H_{u,v}\le N^\alpha$, a suffix of bounded geometric mean rank still requires logarithmic total cost on almost all pairs. The prefix may use nested calls and keep arbitrarily many earlier results.
* Without any rank assumption, for sufficiently small $c_\alpha,c'_\alpha>0$, a prefix with $H_{u,v}\le N^\alpha$ cannot succeed in total cost $\le c_\alpha\log N$ using at most $c'_\alpha\log\log N$ steps that retain the dividend in the suffix, outside a power-saving exceptional set. This permits arbitrarily many intervening ordinary Euclidean steps within that cost. It follows because $r_i\le \tau(x-z)\le\exp(O(\ln N/\ln\ln N))$, where $\tau$ counts divisors. For completeness, split the prime factors at $\sqrt{\ln N}$. Smaller primes contribute at most $(1+\log_2 N)^{\sqrt{\ln N}}$ to $\tau$. The remaining prime exponents sum to at most $2\ln N/\ln\ln N$, and $e+1\le2^e$ for each exponent $e$.
* The quotient and rank conditions genuinely differ. For $a=60t-1,\ b=a-5$ with integer $t\ge1$, retain $a$ at each call. The remainders are $5,4,3,2,1$ since $a\equiv-1$ modulo each integer from two to five. The quotient product is asymptotic to $a^4/120$. Take the cut after the first call. Its quotient is one, so $H_{u,v}=1$. At every later step $y=z+1$ is the first possible divisor above $z$, hence $R=1$. This sparse example illustrates why a theorem with exceptions is appropriate.

All exceptional counts here are $O(N^{2-\delta})$. Thus they apply also to almost all members of (1), by Section 1.

## 5. All computation graphs via last uses

The backward count can also be applied directly to a graph with unrestricted sharing of values. This gives a condition using just the graph, ranks of divisors and sizes of some shared values. No history cells need to be computed when starting from the two inputs.

Take the ancestors of the desired output $w\in\{1,2\}$, retaining productive calls only. Start from $u,v$, either the two inputs or two nodes from which the output is subsequently computed with no outside operands. Assume the part after this cut is nonempty. Use **any** topological order of these calls. Refer to nodes by occurrence, even if they hold equal integers. Write $x_i>y_i$ for the operands and $z_i$ for the result.

Let $F$ consist of the calls where **both operands have a later use**. Define

$$
S=\prod_{i\notin F}\frac{y_i}{z_i},\quad
Z=\prod_{i\in F}z_i,\quad
R=\prod_{\substack{i:\, x_i\ \text{has a later use}\\ y_i\ \text{has no later use}}}r_i
$$

where $r_i$ is the divisor rank in Section 4. Starting at the output and repeatedly following the divisor operand gives a path $P$ back to one of $u,v$. Put

$$
D_P=\prod_{i\in F\cap P}y_i\ \prod_{i\in F\setminus P}z_i.
$$

**Theorem.** With the same simultaneous almost-all convention as (6), for any fixed $0<\varepsilon<1$ and all sufficiently short graphs,

$$
H_{u,v}\,\max(u,v)\,D_P R \ \ge\ N^{2-\varepsilon}.
\tag{8}
$$

In particular, taking the whole graph gives **$D_P R\ge N^{1-\varepsilon}$**. This holds for every topological order, including one chosen separately for each input. There is no requirement on the number of live values or the total quotient product.

**Proof.** Traverse the graph backward from $w$. At each call its output is known, since every intermediate node is used later. An operand is known if it has a later use. When it is used for the last time, recover it now. The data to supply in (6) are as follows.

| Operands with a later use | Data supplied | Cost at this call |
| --- | --- | --- |
| Both | None | $1$ |
| Only $y_i$ | Quotient $h_i$ | $h_i\le x_i/y_i$ |
| Only $x_i$ | Interval label $1+j_i$ and divisor rank $r_i$ | $(1+j_i)r_i$ |
| Neither | Value $y_i$ and quotient $h_i$ | $y_i h_i\le x_i$ |

In the last row the value $y_i$ is one of the explicitly supplied nodes of Section 3. Each node other than $w$ is recovered exactly once at its last use. Hence multiplying the values of all operands at their last use gives $uv\prod_i z_i/w$. Each call outside $F$ divides this product by $y_i$ in the table, apart from the interval labels and ranks. For fixed $0<\eta<1$, the same inequality as in Section 4 gives $\prod(1+j_i)\le K_\eta^k S^\eta$. Thus

$$
B\le \frac{uv}{w}\frac{Z}{S^{1-\eta}}K_\eta^k R.
\tag{9}
$$

All of $P$ telescopes to at least $\min(u,v)/w$. Consequently $S\ge (\min(u,v)/w)\prod_{i\in F\cap P}(z_i/y_i)$, and

$$
\frac{uv}{w}\frac{Z}{S^{1-\eta}}
\le \max(u,v) N^\eta D_P
$$

since $z_i\le y_i$. Apply (6) with $\varepsilon/3$, take $\eta=\varepsilon/3$, and reduce the cost coefficient once more so that $K_\eta^k\le N^{\varepsilon/3}$. Although there may be factorially many topological orders, (6) already covers every choice of supplied nodes and orientations. The decoder needs no record of the order that led to them.

**Logarithmic lower bound.** Suppose on each successful graph there is some order for which $D_P\le N^\alpha$ and $R\le L^k$ with fixed $\alpha<1$ and $L\ge1$. Taking $u,v=a,b$ in (8) and $\varepsilon<(1-\alpha)$ gives $\Omega_{\alpha,L,D}(\log N)$ calls outside a power-saving exceptional set. This allows any number of intermediate values, including multiple uses of old dividends. Another sufficient condition is $D_P\le N^\alpha$ and at most $c_\alpha\log\log N$ calls where only the dividend has a later use, by the divisor bound in Section 4. These are restrictions on successful computations. A lower bound on the cheapest successful run of a nondeterministic program requires that all its short successful runs be covered.

When many calls reuse both operands, the factor $D_P$ can be large. Formula (9) can be stronger in this situation because it retains the decrease along **all** calls outside $F$. Neither estimate bounds $R$ or $D_P$ uniformly for arbitrary graphs.

## 6. Consequences for short computations

For each fixed arity, use the input family (1) and stop at the first $1$ or $2$. For a successful computation of $1$ such a prefix necessarily exists. Let $0<\varepsilon<1$ be fixed and the cost coefficient sufficiently small. The following conditions can now be imposed together except on $O(N^{2-\delta})$ inputs.

1. The first $1$ or $2$ has $H\ge N^{2-\varepsilon}$ along its selected chain. If the result is $1$, the dividend is at most $a-b$.
2. Every backward deduction satisfying Section 3 has $H_{u,v}B\ge N^{2-\varepsilon}$.
3. Every two-slot suffix ending at this first hit has $H_{u,v}R\ge N^{1-\varepsilon}$.
4. For the full graph, every topological order must satisfy $D_P R\ge N^{1-\varepsilon}$ in the notation of Section 5.

The [single program](../ShortGCD/ReducedCost.lean) produces $1$ on this family with cost $o(\log N)$ and fixed arity. The family has $N^{2-o(1)}$ pairs up to $N$ by Section 1. After removing the power-saving exceptional set, all four restrictions still hold on $N^{2-o(1)}$ inputs. Since the program uses $N^{o(1)}$ possible graphs at these costs, some one graph has $N^{2-o(1)}$ hits satisfying all four restrictions. Thus our original counting target of $C^{k+1} N^{2-\delta'}$ per fixed graph, for $\delta'>0$ and $k\le c'\log N$, is impossible in general.

The two-slot analysis still raises a question about products of ranks in intervals of divisors of **different, dependent integers** $x_i-z_i$. A bound on the number of divisors of one integer only handles the consequence in Section 4 concerning $O(\log\log N)$ retentions. For general graphs repeated use of both operands can make $D_P$ large.

## 7. From pairs of histories to cuts

The [finite theorem](../ShortGCD/Counting/Counts.lean) replaces $m_J$ and $|J|/|I|$ in (2) by a single rank. Order productive quotient classes in decreasing size, breaking ties by increasing quotient. Each of the classes up to and including the one in position $r$ has at least $|I|$ members, so $r\le\min(m_J,|J|/|I|)$. The new charge $\min(q,r)$ can only decrease. For a cut of arbitrary width, take a history cell of minimum cardinality among those selected. Each other cell contains one of its endpoints. The corresponding bits recover all the other histories. With the numerical values recovered backward as well, a Bézout combination furnishes a single integral row whose value is the gcd of the cut.

For $1\le Y\le N^2$ the number of hits at joint cost at most $Y$ on a fixed graph is bounded by

$$
N\sqrt Y\,2^{O((k+1)\log_2(2+(\log_2 N)/(k+1)))} .
$$

The grid here can contain noncoprime pairs and must have $a>2$. After counting all operand choices, a [finite lower bound](../ShortGCD/Counting/Families.lean) excludes cost below $N^{2-\varepsilon}$ outside $O(N^{2-\delta})$ pairs for all graphs up to $c_\varepsilon\log N/\log\log N$ calls. The [last-use result](../ShortGCD/Counting/LastUse.lean) covers every partial traversal. Near the two inputs, it charges the cheaper of the global rank and the product of the interval label and local rank. The proof of (8) above separately accounts for the labels to retain the linear budget in $\log N$ for families of exponential size.

The [packed-divisors construction](packed-divisors.pdf) rules out a universal per-graph bound even with a factor $2^{O(k\log(k+2))}$. The [simultaneous obstruction](../ShortGCD/Counting/Main.lean) shows more. On $N^{2-o(1)}$ pairs sharing a shortest graph, no graph of length at most the worst-case cost for that width admits a cheap description. This holds on the grid of coprime exact-width pairs. The cost computed on that grid may differ from the cost on a larger grid.
