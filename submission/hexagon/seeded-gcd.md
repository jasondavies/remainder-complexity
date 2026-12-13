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

This work was done by GPT-6.3-Astra under my direction.

## Abstract for copying

```tex
Van den Dries and Moschovakis asked whether the Euclidean algorithm is worst-case optimal among algorithms using the same primitives. We give a negative answer. One fixed deterministic program computes the greatest common divisor using only remainder and tests for zero. On positive inputs $a,b$ it takes $O(L/\log L)$ instructions, where $L$ is the bit length of $\min(a,b)/\gcd(a,b)$. The bound includes the search for operands, unsuccessful trials and the halt. In particular, the number of remainder calls is $o(\log a)$ uniformly for $a>b\ge 1$, disproving Moschovakis's Main Conjecture.

A zero test selects a short interval of the Euclidean path. From a bounded number of entries the program generates an arithmetic progression and uses it to build its own table and clock. The register program and its translation to deterministic tail recursion are formalized in Lean 4.

For each $\ell\ge 1$ there are also inputs on which every correct program needs all $\ell$ remainder calls made by Euclid. For streams of inputs we separate one pass from two and determine when one pass admits a time bound in terms of the least positive entry.
```

## Contributor decisions

Choose the license and report your own level of understanding when depositing.
The [verification guide](../../docs/VERIFICATION.md) describes the local checks.
The historical Palomar record applies only to the earlier manuscript.
