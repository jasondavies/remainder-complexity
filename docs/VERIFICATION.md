# Verification guide

[Research overview](../README.md) · [Dependency map](DEPENDENCIES.md) · [Claim map](CLAIMS.md) · [Review boundaries](COVERAGE.md)

Run the following commands at the repository root in Bash. The checks
need no files from another research project.

## Environment

* Install Git, [Lean with elan](https://lean-lang.org/install/), Bash
  and Python 3.10 or later. [lean-toolchain](../lean-toolchain) selects
  [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0).
  The [Lake manifest](../lake-manifest.json) pins Mathlib at
  `56a005855ea17e0b0958f73ec801ae140b0a1679` and its eight dependencies.
  Keep this manifest when reproducing a result.
* For the manuscripts use pdfLaTeX with Latin Modern, the AMS packages,
  mathtools, booktabs, microtype, geometry, xcolor, hyperref, enumitem,
  fancyhdr and TikZ. On Debian these are covered by `texlive-latex-base`,
  `texlive-latex-recommended`, `texlive-latex-extra`, `texlive-pictures`
  and `lmodern`. The recorded PDFs used pdfTeX 1.40.25, TeX Live 2023
  on Debian. There are no external figure files or BibTeX steps.
* Only the Airy expansion in `shared-subtrees` requires SymPy. The
  [requirements](../requirements-checks.txt) fix its version and that of
  mpmath. Run Python with assertions enabled. The test environment
  used Linux and Python 3.12.
* The proof replays require `leanexport`, `leanchecker`, `nanoda_bin`
  and `con-ron` under the pinned toolchain's `bin` directory. The
  [replay driver](../scripts/replay.py) checks for all four.

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements-checks.txt
lean --version
lake --version
lake exe cache get
```

The first invocation can download the toolchain and pinned public
dependencies. [Mathlib's cache](https://github.com/leanprover-community/mathlib4/blob/master/README.md)
saves compilation time for external modules. Allow several GiB for these
and additional temporary space for the proof export and the local build.
A lower value of `LEAN_NUM_THREADS` can help on machines with limited memory.

## Hexagon submissions

The [deposit guide](../submission/hexagon/README.md) links directly to
the individual `.tex` files for the two lead papers. Run
`python3 -B scripts/hexagon.py --exact-pdf` to compile each source by
itself and compare the output byte for byte with the reviewed PDF.
The ordinary paper checks also verify both form sheets against their
sources. The script operates locally.

## Whole project

```sh
export LEAN_NUM_THREADS=5
./scripts/check.sh
./scripts/replay.sh --jobs 5
git status --short
```

The first script runs four groups. Both scripts stop on the first
failure. Neither script updates the recorded results.

1. **Lean** runs `lake build` with [ShortGCD.lean](../ShortGCD.lean)
   as the root. [Axioms.lean](../validation/Axioms.lean) prints the
   dependencies on axioms of the selected results, compared exactly
   with [axioms.txt](../validation/axioms.txt).
   [Inventory.lean](../validation/Inventory.lean) separately visits
   **every project constant**, including private and generated ones.
   It rejects project axioms and dependencies outside `propext`,
   `Classical.choice` and `Quot.sound`.
   [index.py](../scripts/index.py) compares this inventory with the
   source declarations, direct imports, target scopes, manuscript
   references and committed indexes.
2. **Computations** reruns all 23 distinct scripts and compares standard
   output with [validation](../validation/). The large prefix enumeration
   is included by default. `--quick` skips only this enumeration.
3. **Papers** builds each selected TeX file alone in a temporary directory
   with shell escape disabled and a fixed date. It requires stable auxiliary
   files, matching labels and references, an exact bibliography key set,
   no TeX warnings, no missing characters and no overfull boxes.
   Checked-in TeX and PDF hashes and the locations of numbered results
   are in [papers.json](../validation/papers.json). Use `--exact-pdf` to
   require identity of the rebuilt PDF bytes. Other TeX releases can
   differ in fonts, layout or PDF encoding.
4. **Documentation** checks local Markdown links, source line and PDF
   page ranges, verification targets, manuscript digests and claim labels.
   It checks the syntax of external links offline. See [Sources](SOURCES.md)
   for the bibliographic review.

```sh
./scripts/check.sh --only lean
./scripts/check.sh --only checks --quick
./scripts/check.sh --only papers --exact-pdf
./scripts/check.sh --only docs
```

The second script exports the selected proof terms and their transitive
dependencies to a temporary file. It runs the Lean kernel on the export,
requires NanoDa to report each requested statement exactly once and to
accept the export under the same axiom policy, then runs con-ron with
`--verified`. When comparing the full declaration names, the script omits
NanoDa’s optional universe parameters such as `.{u_1}`. The option
`--jobs` controls con-ron workers. The independent
replays cover the exported dependency closures. They do not give an
independent check of every declaration in Mathlib, the interpretation of
the model, or the prose. See [Coverage](COVERAGE.md).

## Per-paper commands

The first number is the number of results audited and exported by
default for that target. Shared results can occur in several rows.
Use `--only lean`, `--only papers` or `--only checks` on a check
command to run just that component. Use `--highlights` on a replay
command for a smaller selection. The last two rows are supporting notes.

| Results | Build, check and typeset | Replay proofs | Computational checks |
| ---: | --- | --- | --- |
| 203 | `./scripts/check.sh seeded-gcd` | `./scripts/replay.sh seeded-gcd` | [`seeded_gcd`](../scripts/check_seeded_gcd.py), [`greedy_probe`](../scripts/check_greedy_probe.py) |
| 48 | `./scripts/check.sh packed-divisors` | `./scripts/replay.sh packed-divisors` | [`packed_divisors`](../scripts/check_packed_divisors.py), [`moments`](../scripts/check_moments.py) |
| 82 | `./scripts/check.sh multiplier-steps` | `./scripts/replay.sh multiplier-steps` | [`multiplier_steps`](../scripts/check_multiplier_steps.py) |
| 265 | `./scripts/check.sh parallel-arithmetic` | `./scripts/replay.sh parallel-arithmetic` | [`parallel_arithmetic`](../scripts/check_parallel_arithmetic.py) |
| 150 | `./scripts/check.sh parallel-bezout` | `./scripts/replay.sh parallel-bezout` | [`parallel_bezout`](../scripts/check_parallel_bezout.py) |
| 19 | `./scripts/check.sh fixed-register-gcd` | `./scripts/replay.sh fixed-register-gcd` | [`fixed_register`](../scripts/check_fixed_register.py) |
| 53 | `./scripts/check.sh remainder-certificates` | `./scripts/replay.sh remainder-certificates` | [`certificates`](../scripts/check_certificates.py) |
| 29 | `./scripts/check.sh lucas-gcd` | `./scripts/replay.sh lucas-gcd` | [`lucas`](../scripts/check_lucas.py) |
| 91 | `./scripts/check.sh remainder-search` | `./scripts/replay.sh remainder-search` | [`search`](../scripts/check_search.py), [`random_search`](../scripts/check_random_search.py) |
| 0 | `./scripts/check.sh shared-subtrees` | Written proof | [`search`](../scripts/check_search.py), [`airy`](../scripts/check_airy.py) |
| 32 | `./scripts/check.sh recursion-over-remainders` | `./scripts/replay.sh recursion-over-remainders` | — |
| 21 | `./scripts/check.sh marked-trees` | `./scripts/replay.sh marked-trees` | — |
| 32 | `./scripts/check.sh register-hierarchy` | `./scripts/replay.sh register-hierarchy` | [`hierarchy`](../scripts/check_hierarchy.py) |
| 38 | `./scripts/check.sh lower-bounds` | `./scripts/replay.sh lower-bounds` | [`relative_slopes`](../scripts/check_relative_slopes.py), [`recent_values`](../scripts/check_recent_values.py) |
| 48 | `./scripts/check.sh closure-and-lookup` | `./scripts/replay.sh closure-and-lookup` | [`closure`](../scripts/check_closure.py) |
| 45 | `./scripts/check.sh six-moves` | `./scripts/replay.sh six-moves` | [`six_moves`](../scripts/check_six_moves.py) |
| 70 | `./scripts/check.sh quotient-chains` | `./scripts/replay.sh quotient-chains` | [`quotient_chains`](../scripts/check_quotient_chains.py) |
| 56 | `./scripts/check.sh two-register-generation` | `./scripts/replay.sh two-register-generation` | [`two_slots`](../scripts/check_two_slots.py) |
| 23 | `./scripts/check.sh moments` | `./scripts/replay.sh moments` | [`moments`](../scripts/check_moments.py) |
| 83 | `./scripts/check.sh foundations` | `./scripts/replay.sh foundations` | [`certificates`](../scripts/check_certificates.py), [`benchmark_certificates`](../scripts/benchmark_certificates.py), [`examples`](../remainder_only_certificate.py), [`prefix_lemma`](../scripts/check_prefix_lemma.py) |

A paper check builds the listed roots and their imports, then generates
a fresh audit importing just those roots. The full library index and the
documentation checks run at project scope. A note has no TeX step.
The [target catalog](../validation/catalog.json) records the module names,
example scripts, highlights and shared results.
The compatibility command `./scripts/check_main_conjecture.sh` runs
the replay for `seeded-gcd`.

## Independent checkout

From a clean, committed Git worktree run

```sh
python3 -B scripts/clean.py --replay --jobs 5
```

[clean.py](../scripts/clean.py) clones the commit into a temporary
directory with no shared Git objects, removes the clone's origin,
clears inherited Lean search paths, checks the package revisions and
starts without a project build. It runs the full suite and verifies
that tracked files and untracked source files remain unchanged.
The temporary clone is removed on exit. Set `TMPDIR` to a filesystem
with enough free space. The helper requires an executable filesystem.

For a local test with existing external packages at exactly the pinned
commits, use

```sh
python3 -B scripts/clean.py --packages "$PWD/.lake/packages" --exact-pdf --replay --jobs 5
```

This mode fetches each exact public dependency commit locally at depth
one, checks its Git objects and copies its external build cache. It
neither shares the local project's objects nor copies its `.lake/build`. An optional `--package-builds DIR` reads the public
package caches from `DIR/NAME/build`. The pinned Lean toolchain, Python
packages and TeX installation must already be available for offline use.

## Reviewing a change

1. Read the new mathematical statement alongside its Lean type.
   For a new numbered result add a label and a status to
   [claims.json](../validation/claims.json). Update the catalog and axiom
   requests for new entry points.
2. Build the library and inspect the output of
   `lake env lean validation/Axioms.lean`. Update the expected transcript
   only after reviewing differences. Apply the same rule to individual
   computational outputs.
3. Run `python3 -B scripts/papers.py --write` for updated manuscripts
   (or name one target) and `python3 -B scripts/index.py --write`
   after the Lean build. Review the resulting changes to the PDFs,
   page numbers, declaration links, axioms and claim map.
4. Run both whole-project commands and repeat the clean-checkout
   verification on the intended commit.
