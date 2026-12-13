# Hexagon submission guide

[Project overview](../../README.md) · [Verification](../../docs/VERIFICATION.md) · [Proof coverage](../../docs/CLAIMS.md)

Use one separate submission for each paper. Upload only its linked `.tex`
file. Each is a standalone pdfLaTeX source with an inline bibliography.
The PDFs and form sheets are for local review.

| Suggested order | Source to upload | Preview | Form sheet |
| --- | --- | --- | --- |
| 1. The Euclidean Algorithm Is Not Optimal Among Its Peers | [seeded-gcd.tex](../../paper/seeded-gcd.tex) | [PDF](../../paper/seeded-gcd.pdf) | [Title, abstract and contributor details](seeded-gcd.md) |
| 2. Shorter remainder derivations by extracting small prime factors | [packed-divisors.tex](../../paper/packed-divisors.tex) | [PDF](../../paper/packed-divisors.pdf) | [Title, abstract and contributor details](packed-divisors.md) |

The first paper disproves the Main Conjecture for algorithms.
It cites the earlier [uniform-process result](https://hexagonmath.org/2610.00604v1)
as prior work. The second improves the upper bound when the operand
choices can depend on the inputs. It uses the arithmetic and renewal
lemmas of the first paper. Both are new works.

## At deposit

1. Review [Hexagon's guidance and terms](https://hexagonmath.org/about)
   and sign in with the contributor's ORCID.
2. Start a [submission](https://hexagonmath.org/submit) and select
   the individual source above. Keep the Lean code and verification
   files in the research repository. Hexagon accepts pdfLaTeX sources
   and excludes formalization code.
3. Use the matching form sheet for the abstract, classifications and
   provenance. The contributor chooses the distribution license, reports
   their understanding and makes the deposit confirmations.
4. If the first paper has a public identifier by the time the second
   is ready, add it to the companion citation and recheck the source.
   The [prior Palomar comparison](../../docs/PROVENANCE.md) concerns
   only the earlier uniform-process paper.

## Local verification

From the repository root, compile each individual source in an empty
directory with shell escape disabled.

```sh
python3 -B scripts/hexagon.py --exact-pdf
```

On another TeX installation omit `--exact-pdf` to check compilation,
claim numbers and pagination without requiring identical PDF bytes.
The [script](../../scripts/hexagon.py) also checks the byline, title,
provenance statement, form text and file hashes. The
[per-paper commands](../../docs/VERIFICATION.md) additionally check
the formal and computational results.

After revising a manuscript in [paper](../../paper/), refresh and
review the affected files. The index command requires a current
`lake build`.

```sh
python3 -B scripts/papers.py --write
python3 -B scripts/index.py --write
python3 -B scripts/hexagon.py --write --exact-pdf
./scripts/check.sh --only docs
```

These commands operate locally. They never sign in or submit a work.
