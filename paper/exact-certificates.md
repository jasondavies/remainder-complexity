# Deciding coprimeness costs exactly as much as certifying the gcd

We use the book's generated certificates, with cost equal to the number of remainder facts. Here coprimeness means that both inputs are positive and their gcd is one, as in the book. Write $C$ for the intrinsic cost of this predicate, $H_1$ for that of gcd with zero-tests and one-tests, and $H_0$ for that of gcd with zero-tests alone. As in the paper, $G$ is the minimum number of remainder calls to **generate** the gcd.

**Theorem.** For every pair of natural numbers $a,b$,

$$
C(a,b)=H_1(a,b)=
\begin{cases}
G(a,b)&\text{if }\gcd(a,b)=1,\\
H_0(a,b)&\text{otherwise}.
\end{cases}
$$

For distinct positive inputs, let $\ell$ count ordinary Euclidean divisions with the larger input first, including the final exact division. The [full classification](remainder-certificates.pdf) gives

$$
H_0(a,b)=\min\{\ell(a,b),G(a,b)+2\}.
$$

On equal inputs or when one input is zero all four costs vanish. See [AllPairs](../ShortGCD/Residues/AllPairs.lean) for the joint formulas.

This note gives the original, independent proof of $C=H_1$ and explains why $H_0-G$ is either 1 or 2 on distinct positive inputs. Both gaps occur. The companion paper uses congruences to determine which gap occurs and gives a second proof of the equality, even allowing free comparisons.

Lean proves the equality directly for the book's definitions in [ExactCertificates](../ShortGCD/ExactCertificates.lean), `ShortGCD.Book.callsCoprimeness_eq_callsRemGcd`. The example families are in [CertificateGaps](../ShortGCD/CertificateGaps.lean). The result extends the [per-denominator lower bound](remainder-lower-bound.md) to both truth values of coprimeness, with exactly the same exceptional set upper bound, since $C=H_1\ge G$.

## 1. What a decision certificate must test

Suppose $a,b>0$ and write $g=\gcd(a,b)$. A generated diagram contains only multiples of $g$, since every common divisor of two operands divides their remainder. More generally, for any map preserving the remainder facts, the gcd of the input images divides every reachable image.

If $g=1$, the doubling argument in the paper forces a coprimeness certificate to reach 1, and conversely a derivation of 1 with a successful one-test and the two failed zero-tests on the inputs certifies coprimeness. The same diagram certifies the gcd, since every homomorphism maps its output to 1 and the gcd of its input images divides 1. Thus $C=H_1=G$.

If $g>1$, **every negative certificate must contain the fact $\mathrm{eq1}(g)=\mathrm{ff}$**. Otherwise the map $x\mapsto x/g$ on the diagram preserves all remainder facts, all zero-tests and every recorded one-test. Its input images are positive and coprime, a contradiction. In particular $G\le C$ on negative inputs as well.

A gcd certificate without one-tests gives a negative certificate by adding this failed one-test and recording positivity of the inputs, so $C\le H_0$. Also $H_1=H_0$ on negative inputs. To see this, erase the one-tests in any gcd certificate. If $\pi$ respects the remaining facts then $2\pi$ respects the original diagram since all its one-tests failed. Cancel the common factor two in the gcd identity. See [Decision](../ShortGCD/Decision.lean).

If an input is zero, the single zero-test on 0 suffices. If $a=b>0$, the gcd is identically the input and the coprimeness relation is just a one-test.

## 2. A redundant remainder fact is necessary

Assume $a,b>0$ are distinct. For a generated diagram with $s$ remainder facts, let $I$ be the set of distinct positive outputs other than the inputs. If the diagram reaches $g$ then $|I|\ge G$. Indeed a derivation can retain only the first production of each such value and skip zeros and copies.

We claim $|I|<s$ for any gcd certificate without one-tests and for any negative decision certificate. Suppose instead that every fact has a distinct new positive output. For each equation $z=x\bmod y$ put $q=\lfloor x/y\rfloor$. Choose integer coefficients $d_a=0,d_b=1$ and

$$
d_z=d_x-q d_y.
$$

Each nontrivial output lies strictly below both operands, so decreasing order suffices. A copy with $q=0$ imposes the identity $d_x=d_x$. There are no conflicting assignments because the outputs are distinct and exclude the inputs.

For large positive integers $n$ use the images

$$
\pi_n(x)=na x+d_x.
$$

All reachable images exceed 1, and the strict inequalities $0<z<y$ persist. Every remainder equation with its original quotient is therefore preserved. The inputs $na^2,nab+1$ are coprime, since both $na$ and $a$ are coprime to $nab+1$. This contradicts a gcd certificate because $\pi_n(g)>1$. It also contradicts a negative decision certificate because every one-test still fails. This is [Perturbation](../ShortGCD/Perturbation.lean), `Diagram.perturb`.

Consequently $G+1\le H_0\le G+2$, the upper bound being the paper's two final divisibility checks. Also $C\ge G+1$ on distinct positive noncoprime inputs.

## 3. Why the two costs agree even in the one-extra-fact case

It remains to prove $H_0\le C$ for $g>1$. If $g$ is an input, a single remainder equation showing that the other input is divisible by it, together with a zero-test on the result, suffices. If $C\ge G+2$ use the upper bound. Thus we can assume $g$ is neither input and a negative certificate has exactly $G+1$ remainder facts. Sections 1–2 imply $|I|=G$.

Erase its one-tests and include the correct zero-test at every reachable value. Let $\pi$ respect this new diagram. Write $d=\gcd(\pi(a),\pi(b))$. We have $d\mid\pi(g)$, with both quantities positive. In fact **every positive reachable image is at least $\pi(g)$**.

To prove this, follow a derivation of $g$ backward. Each remainder is at most either operand, also after applying $\pi$. Therefore retaining only positive non-input results whose images are at least $\pi(g)$ still suffices to generate $g$. This requires at least $G$ distinct results, which exhausts $I$. Both inputs are needed as well, since one input on its own generates no different positive value. See `Diagram.core_bound` and `Diagram.uses_both`.

If $d<\pi(g)$, divide every image by $d$. The result respects the original certificate, including its failed one-tests, because all positive images remain strictly above 1. Yet its input images are coprime. This contradiction proves $d=\pi(g)$, so the new diagram certifies the gcd with the same remainder cost.

## 4. Sharp examples

On $(6,3)$ the gcd is available immediately. The single equation $6\bmod 3=0$ with a zero-test suffices, giving $G=0$ and $H_0=1$.

On $(13,5)$ the two calls $13\bmod 5=3$ and $13\bmod 3=1$ are optimal. Suppose three remainder facts suffice for $H_0$. By Section 2 there are at most two distinct positive new outputs. Reaching 1 requires both 3 and 1, so the only possible points are $0,1,3,5,13$. At most one fact has result zero. The following table gives a counterexample to each possible extra divisibility test.

| Extra equation | $\pi(13)$ | $\pi(5)$ | $\pi(3)$ | $\pi(1)$ |
| --- | ---: | ---: | ---: | ---: |
| $13\bmod 1=0$ | 8 | 5 | 3 | 2 |
| $5\bmod 1=0$ | 11 | 4 | 3 | 2 |
| $3\bmod 1=0$ | 14 | 5 | 4 | 2 |

Set $\pi(0)=0$. Each row preserves the two generating equations and all zero-tests. The remaining possibilities are copies, self-remainders or a zero dividend, preserved in every row. Each pair of input images is coprime but the output image is 2. Thus $H_0=4$.

The same proof works for $a>b>r>g>0$ with $a\bmod b=r$, $a\bmod r=g$ and $b\bmod r>g$. These conditions give the same possible remainder facts on the five points. In particular `GapExample.multiples` proves $G(13d,5d)=2$ and $H_0(13d,5d)=4$ for every $d\ge1$. For $d>1$ this also gives $C=H_1=4$, while at $d=1$ both are 2.
