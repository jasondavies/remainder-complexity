# The Euclidean Algorithm Is Not Optimal Among Its Peers

[Upload seeded-gcd.tex](../../paper/seeded-gcd.tex) · [Preview](../../paper/seeded-gcd.pdf) · [Deposit guide](README.md)

## Suggested form entries

| Field | Value |
| --- | --- |
| Contributor | [Jason Davies](https://orcid.org/0009-0009-2264-445X) |
| ORCID iD | 0009-0009-2264-445X |
| Primary subject | math.LO |
| Additional subjects | cs.CC, cs.LO, math.NT |
| MSC 2020 | 03D15, 11A05, 68Q17, 11Y16 |
| Keywords | Euclidean algorithm, greatest common divisor, remainder, intrinsic complexity |
| Text origin | Primarily AI-generated |
| Research tool | OpenAI Codex, GPT-6.3-Astra |
| Formal verification | Lean 4 and Mathlib |

## Provenance statement

I initiated this investigation and directed GPT-6.3-Astra (OpenAI), used through Codex, to develop the results, formalise the proofs in Lean 4 with Mathlib, and write and revise the manuscript. No part of this contribution has been checked and understood by a human.

## Abstract for copying

```tex
We disprove Moschovakis's Main Conjecture for the greatest common divisor. One fixed deterministic program with finitely many registers computes $\gcd(a,b)$ using only remainders and zero tests. On positive inputs it executes $O(L/\log(2+L))$ unit-cost instructions in the worst case, where $L$ is the bit length of $\min(a,b)/\gcd(a,b)$. This bound includes the search for operands, all unsuccessful trials and the halt. In particular, the number of remainder calls is $o(\log a)$ uniformly for $a>b\ge1$.

The program uses zero tests to select a short interval of the Euclidean path and builds a table and a clock from a bounded number of its entries. We formalise the result in Lean 4 for both register programs and deterministic tail recursion.
```

## Contributor decisions

Draft license is CC BY 4.0. Human understanding is recorded as no parts. Review these declarations and confirm rights before final submission.
The [verification guide](../../docs/VERIFICATION.md) describes the local checks.
The historical Palomar record applies only to the earlier manuscript.
