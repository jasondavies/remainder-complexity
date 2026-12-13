# How often can a short remainder derivation reach the gcd?

The [paper on relative slopes](lower-bounds.pdf) presents Sections 1–4 and the decreasing three-value model. Sections 5–6 below give additional written results under restrictions on slopes or batches. The [six-move paper](six-moves.pdf) treats a model with two protected inputs and a changing modulus via a separate proof. The [paper on histories and divisor ranks](quotient-chains.pdf) treats arbitrary graphs under a description-cost restriction.

Let $G(a,b)$ be the least number of remainder calls needed to generate the gcd, starting with $a,b$ and freely reusing any earlier values. Put

$$
\lambda=(5/2)^{1/5},\qquad c_*=\frac{1}{\log_2\lambda}=\frac{5}{\log_2(5/2)}=3.78235\ldots.
$$

**Theorem.** Fix $0<\varepsilon<c_*$. For every sufficiently large integer $a$, at most

$$
a\exp\!\left(-(\ln a)^{\varepsilon/(2c_*)}\right)
$$

integers $1\le b<a$ fail to satisfy

$$
G(a,b)>(c_*-\varepsilon)\log_2\log_2 a.
$$

The theorem includes noncoprime pairs. The only restriction on the first input is its size. The same exceptional count works if $G$ is replaced by either intrinsic gcd complexity, since both dominate $G$. The [exact certificate theorem](exact-certificates.md) gives the same bound for the intrinsic cost of coprimeness on both true and false instances.

**Finite version.** Write $N_k(a)=\#\{1\le b<a:G(a,b)\le k\}$ and set

$$
F_k=(k+3)\big(5(k+2)^2+1\big)^{k+1},\qquad
\sigma_k=\frac{1}{672\,\lambda^{k+4}}.
$$

For every $a\ge1$ and $k\ge0$,

$$
N_k(a)\le (1+\lfloor\log_2 a\rfloor)(50+4F_k)\,a^{1-\sigma_k}. \tag{1}
$$

Lean proves both statements in [SlopeAsymptotic](../ShortGCD/SlopeAsymptotic.lean) as `Slope.eventually_card_short` and `Slope.card_power` in the `ShortGCD` namespace. The large constants in (1) were chosen for a simple proof. Section 4 gives consequences, and Sections 5–6 give separate lower bounds for restricted traces. These two sections have [finite checks](../scripts/check_relative_slopes.py) only.

The proof tracks the size of the smallest available value **and the smallest positive remainder that could be obtained with one more call**. When a new value has much larger relative slope than all earlier values, a call combining it with an older value cannot cancel much of that slope. This limits the immediate decrease in size in either operand order.

A [separate note](three-recent-values.md) combines the estimates of Sections 5–6 with a backward calculation using both values and slopes. It gives a logarithmic bound for decreasing traces that use the last three values and a more general sufficient condition.

## 1. Counting two exceptional events

Fix $a$ and write $t=b/a$. Divide every value by $a$, so the inputs become $1,t$. A productive call has the form $z=x-qy$ with integer $q\ge1$ and $0<z<y$. We can omit zeros and calls of quotient zero while preserving the order of the other calls. Every positive value has an affine representation $v=c_v+d_v t$ with integer coefficients, obtained by propagating the actual quotients. Write $D_v=|d_v|$. For $0<v<1$ we have $D_v\ge1$. Its **relative slope** is $D_v/v$.

Let $B\ge1$, $Z\ge1$ and $BZ^2\le a$. Except at most

$$
(1+\lfloor\log_2 a\rfloor)(50+4F_k)\,a/B \tag{2}
$$

numerators, both of the following statements hold simultaneously.

1. Every integral affine form with $1\le D_v\le Z$ and $v\ge0$ satisfies $B D_v v\ge1$. This includes forms that vanish at the grid point.
2. After any history of at most $k$ productive calls, let $P\ge1$ bound every available relative slope. For any prospective productive call $z=x-qy$, put $R=\max(P,D_z/y)$. If $R\le Z$, then $D_z/z\le BR$.

In the second estimate the new slope is compared with the **divisor** in $R$. It follows that either $D_z\le BPz$ or $y\le Bz$.

To prove (2), a fixed nonconstant form can satisfy $0\le v\le D_v/(BM)$ on an interval of length at most $1/(BM)$. This costs at most $2a/(BM)$ grid points if $BM\le a$. Use dyadic scales $m=1,2,4,\ldots$ up to $Z$.

For failure of the first estimate with $m\le D_v<2m$, we have $0\le v<1$ and $B m^2v\le D_v$. Both integer coefficients have absolute value at most $2m$, so there are at most $25m^2$ forms. Take $M=m^2$ to get at most $50a/B$ points at that scale.

For failure of the second estimate with $m\le R<2m$, partition $[0,1)$ into $2m$ cells of length $1/(2m)$. At each call, including the prospective one, we have $D_y\le2my$ and $D_{x-qy}\le2my$. For an earlier call the latter follows from the relative slope bound on its result and $x-qy<y$.

**Quotient comparison.** Fix two operand forms in one cell. If $q$ and $q'$ are admissible at $t$ and $t'$ respectively, then

$$
y(t)\le 2y(t'),\qquad
x(t')-q y(t')\le (x(t)-q y(t))+2m y(t)|t-t'|\le 4y(t').
$$

Thus $q'-q\le4$. Interchanging the points gives at most five choices for the quotient. The proof uses only the two slope inequalities at those points and their distance.

Starting with the two input forms, keep each possible set of available forms separately. At each level we can leave the set unchanged for padding, or choose one of at most $(k+2)^2$ ordered operand pairs and one of at most five quotients. After $k+1$ levels, each set has size at most $k+3$. This covers all prospective outputs by at most $F_k$ forms per cell. A failure has $0<z<D_z/(Bm)$, so taking $M=m$ gives at most $2m F_k\cdot 2a/(Bm)=4F_k a/B$ failures at this scale. Summing proves (2).

See [SlopeRows](../ShortGCD/SlopeRows.lean), [SlopeCover](../ShortGCD/SlopeCover.lean) and [SlopeGrid](../ShortGCD/SlopeGrid.lean). The count includes all choices of the operands, even when these depend arbitrarily on the input.

## 2. One more call

Set $A=\ln B\ge2$. At a point satisfying the two estimates maintain nonnegative bounds $p,l,u$ such that

* every available $v$ has $D_v/v\le e^p$ and $1/v\le e^l$,
* every prospective productive output $w$ has $1/w\le e^u$,
* $l\le u\le p/2+4A$.

For the moment assume $p,l\le K$ and $Z=2e^{2K}$. Every prospective call satisfies $D_z\le D_x+qD_y\le e^p(x+qy)\le2e^p$, hence $D_z/y\le Z$. We will bound $p,l$ at every stage in Section 3 independently of the grid estimates.

By Section 1 we have either $D_z\le Be^p z$ or $y\le Bz$. In the first case regularity gives $1\le BD_z z\le B^2e^p z^2$. In the second case $1/z\le B/y$. Thus we can always take

$$
u=\max(p/2+A,l+A)
$$

as an upper bound on the prospective logarithm. Initially $Bt\ge1$ by regularity, so $(p,l,u)=(A,A,4A)$ works.

We use the following updates.

$$
\begin{array}{c|ccc}
 &p'&l'&u'\\ \hline
D_z\le4e^p y &p+4A &u &p/2+5A\\
D_z>4e^p y &p+l+4A &l+A &u+2A
\end{array} \tag{3}
$$

In the first row the relative slope of $z$ is at most $4Be^p$. The previous prospective bound covers $z$. Applying the general prospective estimate with $p',l'$ gives $u'$.

In the second row $R=D_z/y$ gives $y\le Bz$, hence the bound $l'$. Since $D_z\le2e^p$, the bound $p'$ follows as well. To check $u'$, write $H=D_z/z>4e^p$. The actual new peak is $H$. A prospective call using only old values was already covered. Otherwise write it as $w=X-QY$, where exactly one operand is $z$. We have $QY\le X<2QY$.

* If $X=z$, then $D_w\ge H X-Qe^pY\ge HY/2$.
* If $Y=z$, then $D_w\ge QHY-e^p X\ge HY/2$.

Apply Section 1 with $P=H$. Either $D_w\le BHw$ or $Y\le Bw$, so in both cases $Y\le2Bw$. Since every new or old divisor satisfies $1/Y\le e^u$, we get $1/w\le e^{u+2A}$. Both rows preserve $l'\le u'\le p'/2+4A$.

This is the only point where looking one call ahead matters. The new value may be used as dividend, divisor, or ignored. The proof in [SlopeGrowth](../ShortGCD/SlopeGrowth.lean) works in the original order.

## 3. Bounding the recurrence

For $n,r\ge0$ integers write

$$
C_n(r)=(84\lambda^n-72) A\lambda^{r+2}.
$$

After $n$ updates, for every $r\ge0$ we claim

$$
p+rl\le C_n(r),\qquad p+ru\le C_n(r+1). \tag{4}
$$

The key inequality is $1+r/2\le\lambda^{r+2}$. Check $0\le r\le4$ by taking fifth powers, with equality at $r=3$. Thereafter the ratio of consecutive left sides is at most $7/6\le\lambda$. In particular,

$$
C_{n+1}(r)-C_n(r+1)=72(\lambda-1)A\lambda^{r+2}\ge(6+6r)A.
$$

This positive difference absorbs the additive costs in (3) at every step. The initial inequalities follow from $1+4r\le12\lambda^{r+2}$.

* In the second row of (3), the new left sides are bounded by $p+(r+1)l+(4+r)A$ and $p+(r+1)u+(4+2r)A$. Use (4) at index $r+1$.
* In the first row they equal $p+ru+4A$ and $(1+r/2)p+(4+5r)A$. For the latter, $(1+r/2)p\le\lambda^{r+2}C_n(0)=C_n(r+2)$.

This proves (4). Put $K=C_k(2)$, so $p,l\le K$ for $n\le k$ by (4) at $r=1$. There is no circular use of the estimates. At each step compute the next triple from (3), verify (4) numerically by the induction just given, then use the resulting bounds on $p',l'$ to check the next prospective calls.

Suppose a value $v=\gcd(a,b)/a$ has been generated. Then $0<v<1$ and $q=1/v$ is an integer. The integral form $1-qv$ vanishes and its absolute slope is $qD_v=D_v/v\in[1,e^K]$, contradicting regularity. This form is used only in the proof. The same argument rules out success at an input before any calls.

Thus (2) bounds $N_k(a)$ whenever $A\ge2$ and $e^A Z^2\le a$. This is `Slope.card_short`. See [SlopeEnvelope](../ShortGCD/SlopeEnvelope.lean) for (4) and [SlopeBridge](../ShortGCD/SlopeBridge.lean) for the reduction from arbitrary derivations.

## 4. Consequences

Take $A=\sigma_k\ln a$. If $A<2$, (1) follows from $N_k(a)\le a$ and $e^2<50$. Otherwise $K\ge A$ and $K\le84A\lambda^{k+4}$, so

$$
\ln(e^AZ^2)=A+\ln4+4K\le8K\le\ln a.
$$

Equation (2) now gives (1).

**A range of exponents.** For any $c,\eta>0$ with $\eta+c\ln\lambda<1$, uniformly over $k\le c\ln\ln a$, we have for all sufficiently large $a$

$$
N_k(a)\le a\exp(-(\ln a)^\eta). \tag{5}
$$

Indeed $\sigma_k\ln a\ge\sigma_0(\ln a)^{1-c\ln\lambda}$, while the natural logarithm of the prefactor in (1) is $O(\ln\ln a+k\ln(k+2))$. This proves (5), formalized as `Slope.eventually_card_nat`. Taking $c=(c_*-3\varepsilon/4)/\ln 2$ and $\eta=\varepsilon/(2c_*)$ proves the stated theorem, since $(c_*-\varepsilon)\log_2\log_2 a\le c\ln\ln a$ eventually.

Two further consequences of these estimates are recorded here as written corollaries.

* **Pairs up to $N$.** Discard $a<\sqrt N$, use $\varepsilon/2$ in the theorem and note that $\log_2\log_2 a\ge\log_2\log_2 N-1$ on the remaining range. Summing proves $G(a,b)>(c_*-\varepsilon)\log_2\log_2 N$ outside $o(N^2)$ pairs $1\le b<a\le N$. This includes the same bound for almost all coprime pairs.
* **Approaching the coefficient.** Write $n=\ln a$ and take $k=\lfloor\log_\lambda(n/(D\ln n\ln\ln n))\rfloor$ for a sufficiently large absolute constant $D$. Then $\sigma_k n\ge\sigma_0D\ln n\ln\ln n$. The natural logarithm of the prefactor in (1) is at most $C\ln n\ln\ln n$ with $C$ independent of $D\ge1$, since $k\le\log_\lambda n$. Choosing $\sigma_0D>C$ makes the exceptional fraction smaller than every fixed inverse power of $\ln a$ for large $a$.

The constant $c_*$ describes a limitation of (3). With the additive terms removed, two steps of the first kind reset $l=u=p/2$. Three steps of the second kind then multiply $p$ by $5/2$. Repetition attains $\lambda$ per step for this abstract recurrence. Whether actual remainders can sustain this behavior is a separate question. The [packed-divisors upper bound](packed-divisors.pdf) gives $G(a,b)=O(n\log\log n/(\log n)^2)$ for $n$-bit inputs. A gap remains between this and the unrestricted lower bound.

## 5. A stronger bound when slopes do not fall too far

The following refinement gives a larger lower bound when the cumulative losses in relative slope are controlled. In this section $\log=\log_2$. Let $P_i$ and $m_i$ denote the actual peak relative slope and the actual minimum of all positive values through step $i$, including the inputs. Put $l_i=\log(1/m_i)$. We have $P_i\ge1/m_i$ since $m_i\le t<1$. Consider a fixed sequence of operand indices on the inputs where every call has positive divisor, quotient and result. It may use arbitrarily many earlier values. Put

$$
\delta_i=\log^+\!\frac{P_{i-1}m_{i-1}}{D_{z_i}},
\qquad \log^+ x=\max(0,\log x).
$$

Call $i$ has result $z_i$. Thus $\delta_i=0$ if $D_{z_i}$ is at least the largest previous absolute slope. The condition $\delta_i\le L$ is weaker than requiring $D_{z_i}$ to be at least $2^{-L}$ times that largest slope.

**Theorem.** Let $k\ge1$, $a\ge 2$ and let a family of $M$ fixed sequences of at most $k$ calls be given. For any $U>0$, outside at most

$$
O(a^{2/3})+a M C^{k+1} 2^{-U/2}
$$

numerators $1\le b<a$, every positive productive sequence in the family that reaches the gcd satisfies

$$
\frac14\log a\ \le\ k+(k+1)\left(U+\sum_i\delta_i\right). \tag{6}
$$

Here $C$ is an absolute constant. There is no assumption on $a$ being prime.

For example, consider paths with $\sum_i\delta_i\le Lk$ for fixed $L$. For at most exponentially many sequences, (6) gives $\Omega_L(\sqrt{\log a})$ calls on almost all inputs, with the constant also depending on the exponential base. Indeed take $U$ a sufficiently large constant times $k$ and $k$ a sufficiently small constant times $\sqrt{\log a}$.

For fixed register width, track free copies by the location of a representative of each live value. A new value needs only two operand slots and a destination slot. At width $W$, there are at most $(k+1)W^{3k}$ such sequences. Copies, zeros and calls with quotient zero can be omitted, since a zero divisor cannot occur along a successful run and a zero dividend only produces zero. The condition is on the resulting positive productive sequences.

For unrestricted derivations one can use $M\le(k+1)(k+2)^{2k}$ and $U$ a sufficiently large constant times $k\log(k+2)$. This gives $\Omega_L(\sqrt{\log a/\log\log a})$ for the same restriction. The extra factor matters in any union bound of this type. There are $((k+1)!)^2$ syntactic operand sequences of length $k$ when all ordered pairs are allowed. Their logarithmic count is $\Theta(k\log k)$. In particular, multiplying a per-sequence bound $\exp(O(k)-c(\ln a)/k)$ by that count cannot yield a vanishing bound at $k$ proportional to $\sqrt{\ln a}$.

### Proof of (6)

Stop at the first $i$ with $P_i\ge T=a^{1/4}$, including $i=0$, or at the end. Write $Q_i=\min(P_i,T)$ and, for the calls through stopping, let

$$
e_i=\log^+(Q_i/R_i),\qquad R_i=\max(P_{i-1},D_{z_i}/y_i).
$$

We first show that for any one sequence

$$
\frac1a\sum_b\left(Q_0\prod_{i\text{ through stopping}} 2^{e_i}\right)^{1/2}
\le C^{k+1}, \tag{7}
$$

summing only points on which the required calls are positive and productive. This is an estimate on the original grid. It needs no averaging over denominators.

At each level group points by their history so far, the dyadic bin $H\le Q_i<2H$ and an interval in the regular partition of mesh $1/(4H)$. Keep children of distinct parents separate. Give each such group weight $1/H$, initially multiplied by $\sqrt{2H}$, and at each later step multiply the inherited factors by an upper bound for $2^{e_i/2}$ on the group. The weights pay for grid counts since an interval contains at most $a/(4H)+1\le 2a/H$ points. Initially $Q_0=\min(1/t,T)$, so $t\le1/H$. At most five intervals occur per bin, giving bounded total initial weight by summing $5\sqrt{2/H}$. Stop points can be separated from continuing points at each node, at cost at most a factor two.

Consider a continuing parent with bin $H$. All operand forms are fixed by its quotient history. The divisor $y$ varies by a factor at most two because $D_y\le 2Hy$ at every parent point and the interval length is $1/(4H)$. The quantity $\Delta=d_x y-d_y x$ is constant on the parent. Since

$$
\left|\frac{d_x-q d_y}{y}-\frac{\Delta}{y^2}\right|
=\frac{z}{y}\frac{D_y}{y}\le P,
$$

$R$ and $\max(P,|\Delta|/y^2)$ differ by at most a factor two. Therefore if $R_*$ is the least $R$ in the parent, then $H\le R_*\le R\le16R_*$.

Subdivide the parent interval into at most $9R_*/H$ pieces of length at most $1/(32R_*)$. The quotient comparison from Section 1 gives at most five choices of $q$ per piece. Fix a piece and a quotient. For each next dyadic bin $J\le Q_{i+1}<2J$, at most six child intervals occur. For $J\le32R_*$ this follows from the piece length. For $J>32R_*$ we have $D_z/z\ge J$ because $P<2H$. Hence $0<z\le D_z/J$ lies on an affine interval of length $1/J$. In both cases the child mesh is $1/(4J)$. Before truncation we have $P'\ge R$ since $z<y$, so $J\ge R_*/2$ unless $R_*>T$.

For $R_*\le T$, the child weights per piece and quotient, before multiplying by the inherited factors, are bounded by

$$
6\sum_{J\ge R_*/2,\ J\ \mathrm{dyadic}}
\frac{1}{J}\max\left(1,\sqrt{2J/R_*}\right)=O(1/R_*).
$$

After summing over pieces and quotients this is $O(1/H)$. If $R_*>T$, all points terminate here with $e_{i+1}=0$. Simply count the parent interval directly and do not subdivide it. This proves (7) by induction, enlarging $C$ to include terminal groups.

By (7) and a union bound, outside $aMC^{k+1}2^{-U/2}$ grid points every considered sequence satisfies $\log Q_0+\sum e_i\le U$. Discard the $O(a^{2/3})$ points of reduced denominator at most $a^{1/3}$, by summing the number of possible numerators for each reduced denominator. A successful sequence must now cross $T$ by the end, since the normalized gcd is the reciprocal of the reduced denominator and $P_i\ge 1/m_i$. Before the crossing,

$$
l_i\le l_{i-1}+\delta_i+e_i
$$

because $1/z_i\le 2^{e_i}\max(P_{i-1}/D_{z_i},1/y_i)$ and $y_i\ge m_{i-1}$. Through and including the crossing,

$$
\log Q_i\le \log Q_{i-1}+1+l_{i-1}+e_i
$$

by $R_i\le2P_{i-1}/m_{i-1}$. Summing, with $l_0=\log Q_0$ if the crossing is later than zero, gives (6). For a crossing at zero use $\log T=\log Q_0\le U$ directly.

### Why the condition is substantive

For $j\ge1$ take $a=20j+14,\ b=4j+3$. The following five-call sequence is positive, strictly decreasing in its outputs, and reaches 1.

$$
r=a\bmod b=4j+2,\quad s=a\bmod r=4,\quad
u=b\bmod s=3,\quad v=r\bmod s=2,\quad w=u\bmod v=1.
$$

The signed slopes are $-4,20,1-20j,-4-20j,5$. Immediately before the last call $P m\ge 20j+4$, so $\delta_5\ge\log((20j+4)/5)$ is unbounded at fixed cost. This is a sparse family. The example rules out a pointwise bound on the losses by a constant times cost, and leaves open their typical cumulative size. Even eliminating these losses from (6) would still leave a square-root bound because the proof stops at the first large relative slope.

## 6. Allowing cancellation after several calls with the same divisor

This section gives a second way to use (7). It proves a square-root bound for a class that allows unbounded losses $\delta_i$, including the five-call example. This is a written argument for review. All logarithms in this section are base two.

Partition a productive trace into contiguous batches. In a batch, all calls use the same divisor row $y$, and all their operands are available at the start of the batch. A single call is always a possible batch. Let $M$ be the largest absolute slope seen before the batch, including the inputs and any discarded rows. Let $Q$ be the largest quotient in the batch. Define its cost for the analysis by

$$
g=\log\!\left(1+\min(Q,M/D_y)\right),\qquad \Gamma=\sum_{\rm batches}g.
$$

Here $D_y\ge1$ since $0<y<1$. Each batch costs at least one. A batch costs little if either its quotients are small or its divisor carries a substantial fraction of the largest previous absolute slope. The slopes of the **outputs** may fall arbitrarily far.

**Theorem.** Fix the number $W\ge2$ of registers. For $a\ge2$, $k\ge1$, $V\ge0$ and $U>0$, outside a set of at most

$$
O(a^{2/3})+a\,2^{C_W(k+V+1)-U/2}
$$

numerators, every successful trace of at most $k$ productive calls on $W$ registers admitting a partition with $\Gamma\le V$ satisfies

$$
\tfrac14\log a\le k+(k+1)U. \tag{8}
$$

The register convention is the one in Section 5. Copies can be handled by keeping one representative for each live row. The conclusion is simultaneous over all operand choices, partitions and quotients. In particular, $\Gamma\le Lk$ implies an $\Omega_{W,L}(\sqrt{\log a})$ lower bound for almost every numerator on each sufficiently large grid. Choose $V=Lk$, $U$ a sufficiently large constant times $k$ and $k$ a sufficiently small constant times $\sqrt{\log a}$.

### A useful extension of (7)

In counting events only, allow steps of the form

$$
z=X-qy,\qquad X=\sum_{v} c_v v,\qquad 0<z<y,
$$

where the integer vector $c$ and the divisor index are fixed in the sequence, and $q$ can be any integer. The quotient is still unique. These steps merely record a statistic of the input. A program need not compute $X$ or be able to perform such a step.

Estimate (7) holds with the same absolute constant for these sequences as well. In its proof $X$ is a fixed affine form on the parent, so $d_Xy-d_yX$ is constant. The divisor comparison, the quotient comparison and the child interval count are unchanged. None uses $X\le1$, a bound on its coefficients, or a sign condition on $q$. The output is still in $(0,1)$ and has nonzero integer slope. We use the growth bound $R_i\le2P_{i-1}/m_{i-1}$ only on the original trace.

### Working backward from a minimum

Consider any prefix strictly before the crossing of $T$ in Section 5. A final partial batch can be truncated, which only lowers its $g$. Suppose the minimum $w$ at the end of the prefix is below $t$. Take its first occurrence, in batch $h$, and let $j\le h$ be the **last** batch up to that occurrence whose pre-batch maximum $M_j$ satisfies $M_j\le D_w$. Such a batch exists since $M_1=1$. Discard all later calls for this backward calculation.

Starting from the single row $w$, substitute the definitions of each batch from $h$ down to $j+1$. At each boundary express $w$ as an integral linear combination of the rows live there, with coefficient norm $S=\sum|c_v|$. This is possible even with overwrites. Each surviving row either was live before the batch or is an output $x-qy$ with both operands live before the batch. Representations refer to occurrences, so equal numerical values need not have identical slopes.

At a substitution the new norm $S'$ is at most $(1+Q)S$. There is also a second estimate. The sum of absolute coefficients **off** $y$ is at most $S$, since each substituted output contributes at most its own coefficient there. Taking signed slopes in the identity for $w$ bounds the absolute coefficient of $y$ by

$$
(D_w+M S)/D_y\le (1+S)M/D_y,
$$

because $M>D_w$ in every eliminated batch. Hence

$$
1+S'\le 2^g(1+S).
$$

At batch $j$ substitute the dividends but leave the multiple of the common divisor separate. We obtain

$$
w=X-qy_j,\qquad
\sum_v |c_v(X)|\le 2^{1+\sum_{r=j+1}^{h}g_r},
$$

where $X$ uses only the live pre-batch rows. We have $0<w<y_j$ by first occurrence. This defines one extra step of the type above that can be inserted immediately before batch $j$.

Let $P,m$ be the peak relative slope and the minimum just before that batch. Since $Pm\le M_j\le D_w$, the extra step has

$$
R=\max(P,D_w/y_j)\le D_w/m.
$$

Its new relative slope is $D_w/w$, so it contributes $e\ge\log(m/w)$ to (7). There is no truncation here because this row actually occurs before the crossing.

Now repeat with the prefix just before batch $j$. The resulting intervals of batches are disjoint. In forward order each extra row has appeared in the original trace by the time of the next insertion, so all pre-insertion peaks and minima agree with those in the original trace. Keep the extra rows for the statistic without using them as operands. The sum of their $e$'s pays for the whole increase from $\log(1/t)$ to the final log reciprocal minimum.

### Counting the possible insertions

Keep the original trace fixed as a sequence of slot indices. Record truncation, batch boundaries and disjoint intervals of batches, including the insertion positions. This takes $O(k)$ bits, for instance by flags at the calls. The divisor at an insertion is specified by the original batch. A vector supported on the $W$ pre-batch slots with norm at most $2^{1+s}$ takes $O_W(1+s)$ bits, including its length, using a unary encoding of $\lceil s\rceil$ followed by fixed-width signed entries. Here $s$ is the sum of $g_r$ over the eliminated batches for this insertion. Disjointness gives $\sum s\le V$. In particular, even though these vectors depend on the input, at most $2^{O_W(k+V+1)}$ fixed sequences need to be counted, including all original register traces. The integer $q$ of an inserted step is determined by $X,y_j$.

Apply (7) to the original and augmented sequences, each of length at most $2k$. The stated exceptional count follows by a union bound and the small-denominator exclusion of Section 5. Elsewhere, $\log Q_0+\sum e_i\le U$ for every sequence considered. Applied to the augmented prefix just before the first crossing, this gives $l_i\le U$ at every original step before crossing. Applied separately to the original trace, the same estimate and the growth inequality in Section 5 give (8). If the initial peak already crosses, use $\log T=\log Q_0$.

### Examples and scope

In the five-call family of Section 5, use batches $(r),(s),(u,v),(w)$. The first three have $M=D_y$ at their start, and the last has quotient one. Thus $\Gamma=4$ for every parameter, despite the unbounded drop. Working backward gives $w=b-r$, in the original units. The arbitrarily large common quotient disappears.

**An application without slope hypotheses.** Keep $1,t$ available, start with modulus $t$ and perform a sequence of updates $h\gets x\bmod h$ with $x$ chosen each time from $1,t$. In between, allow up to $s$ further productive calls on arbitrary live rows with quotients at most $L$, for fixed $s,L$. These calls can use one another or any old retained rows and can produce the final answer. Keep the designated modulus unchanged during them. Allow the same work at either end. The square-root bound holds at every fixed width for this whole class.

Indeed put $F=(1+L)^s$. Just before an update let $B=M/D_h$. Its output $h'$ satisfies $D_{h'}\ge qD_h-1$. Thus $D_{h'}\ge(q-1)D_h$ if $q\ge2$, and $D_{h'}\ge D_h/2$ if $q=1$ by integrality and positivity. Consequently the next ratio is at most

$$
F\max(1,B/(q-1))\quad(q\ge2),\qquad 2FB\quad(q=1).
$$

Initially $B\le F$. Whenever $q\ge F+1$ the ratio cannot increase beyond $\max(F,B)$. There are at most $2\lceil F\rceil$ other updates. For each fixed dividend $x$, the quotients at its successive uses strictly increase, since the new modulus is less than $x/(q+1)$ and later updates decrease it. The ratios are therefore bounded in terms of $s,L$ alone. Use singleton batches now. The auxiliary calls have bounded $g$ by their quotient bound and all updates have bounded $g$ by the ratio bound.

**What is missing.** A large quotient with a low-slope divisor can be expensive even at fixed width. For example, in the displayed order take $a=100j+35$, $b=20j+8$, $j\ge1$, and form

$$
r=a\bmod b=b-5,\quad s=a\bmod r=20,\quad u=b\bmod r=5,\quad
v=b\bmod s=8,\quad w=b\bmod u=3.
$$

The last two divisors differ. The slope of $v$ has magnitude $20j-1$, the divisor $u$ has slope magnitude $5$, and the quotient for $w$ is $4j+1$. Thus that batch costs at least $\log(1+(20j-1)/5)$ in every allowed partition of this order. Two further calls $v\bmod w=2$ and $w\bmod 2=1$ finish. This demonstrates a limitation of the statistic on traces, without making a claim about shortest traces on those inputs. A general fixed program may repeatedly use several such divisors. The square-root bound in (8) concerns a restricted class. A logarithmic lower bound for every fixed program, as in the Main Conjecture, is ruled out by the [deterministic construction](seeded-gcd.pdf).
