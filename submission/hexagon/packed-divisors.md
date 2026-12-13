# Shorter remainder derivations by extracting small prime factors

[Upload packed-divisors.tex](../../paper/packed-divisors.tex) · [Preview](../../paper/packed-divisors.pdf) · [Deposit guide](README.md)

## Suggested form entries

| Field | Value |
| --- | --- |
| Contributor | [Jason Davies](https://orcid.org/0009-0009-2264-445X) |
| ORCID iD | 0009-0009-2264-445X |
| Primary subject | cs.CC |
| Additional subjects | math.NT, math.LO |
| MSC 2020 | 11Y16, 11A05, 03D15, 68Q17 |
| Keywords | greatest common divisor, remainder, rational approximation, arithmetic complexity |
| Text origin | Primarily AI-generated |
| Research tool | OpenAI Codex, GPT-6.3-Astra |
| Formal verification | Lean 4 and Mathlib |

## Provenance statement

This work was done by GPT-6.3-Astra under my direction.

## Abstract for copying

```tex
How many remainder calls suffice to generate the greatest common divisor of two $N$-bit integers if every earlier result remains available? We give an upper bound of $O(N\log\log N/(\log N)^2)$ calls. The choice of operands may depend on the input. We find a rational approximation whose two coefficients share a large product of small primes. Evaluating a polynomial on packed integers recovers this common factor. The bound includes the remainder calls that implement the arithmetic and generate its constants.

For every sufficiently large $N$, a single graph of $k=O(N\log\log N/(\log N)^2)$ remainder calls is optimal on $2^{2N-o(N)}$ coprime $N$-bit pairs. This rules out an upper bound of $2^{(2-\delta)N+O(k\log(k+2))}$ on the number of pairs solved by one graph for any fixed $\delta>0$. Both results are formalized in Lean 4.
```

## Contributor decisions

Choose the license and report your own level of understanding when depositing.
The [verification guide](../../docs/VERIFICATION.md) describes the local checks.
The historical Palomar record applies only to the earlier manuscript.
