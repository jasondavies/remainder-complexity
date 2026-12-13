#!/usr/bin/env python3
"""Rebuild research artifacts and compare the recorded checks."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import hexagon
from catalog import (
    AXIOMS, CATALOG, SNAPSHOT, checks, compare, expected_axioms, goals,
    modules, parse_axioms, require, run, setup,
)


def lean(tag):
    roots = modules(tag)
    if not roots:
        print(f"{tag} has a written proof only. There is no Lean verification for it.")
        return
    run("lake", "build", *([] if tag == "all" else roots))
    expected = expected_axioms()
    with TemporaryDirectory(prefix="axioms-") as td:
        script = AXIOMS
        if tag != "all":
            script = Path(td) / "Audit.lean"
            script.write_text("\n".join(
                ["module", *(f"import {m}" for m in roots), "",
                 *(f"#print axioms {g}" for g in goals(tag))]) + "\n", encoding="utf8")
        output = run("lake", "env", "lean", str(script), capture=True)
    actual = parse_axioms(output)
    wanted = {name: expected[name] for name in goals(tag)}
    if tag == "all":
        compare(SNAPSHOT, output)
    require(list(actual) == list(wanted) and actual == wanted,
            f"Axiom audit for {tag} differs from {SNAPSHOT.name}.")
    print(f"Checked the axiom dependencies of {len(actual)} selected results.", flush=True)
    if tag == "all":
        run(sys.executable, "-B", "scripts/index.py")


def finite(tag, quick):
    count = 0
    for key, script, expected in checks(tag):
        if quick and key == "prefix_lemma":
            print(f"Skipping {script} in quick mode.")
            continue
        compare(expected, run(sys.executable, "-B", script, capture=True))
        count += 1
    if count:
        print(f"{count} computational checks passed.", flush=True)
    else:
        print(f"No separate computational examples are claimed for {tag}.")


def main():
    setup()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", default="all", choices=["all", *CATALOG])
    parser.add_argument("--only", choices=["lean", "checks", "papers", "docs"])
    parser.add_argument("--quick", action="store_true",
                        help="omit the large historical prefix enumeration")
    parser.add_argument("--exact-pdf", action="store_true",
                        help="compare the PDF bytes as well as compiling the paper")
    args = parser.parse_args()
    if args.only in (None, "lean"):
        lean(args.target)
    if args.only in (None, "checks"):
        finite(args.target, args.quick)
    if args.only in (None, "papers"):
        run(sys.executable, "-B", "scripts/papers.py", args.target,
            *(["--exact"] if args.exact_pdf else []))
        if args.target == "all" or args.target in hexagon.TAGS:
            hexagon.check(args.target)
    if args.only == "docs" or (args.only is None and args.target == "all"):
        run(sys.executable, "-B", "scripts/links.py")
    print(f"Finished {args.only or 'verification'} for {args.target}.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        print(error.stdout or "", error.stderr or "", file=sys.stderr)
        raise SystemExit(error.returncode) from None
