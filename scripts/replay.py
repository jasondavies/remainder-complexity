#!/usr/bin/env python3
"""Export selected Lean proofs and replay the dependency closure with three checkers."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from catalog import ALLOWED, CATALOG, expected_axioms, goals, modules, require, run, setup


def reported_theorems(output):
    """Count exact names, ignoring the optional universe parameters in NanoDa headers."""
    return Counter(re.findall(
        r"^theorem[ \t]+([^\s{}:]+?)(?:\.\{\w+(?:,[ \t]*\w+)*\})?(?=\s|:|$)", output, re.M
    ))


def replay(tag, jobs, highlights):
    audited = expected_axioms()
    names = goals(tag, highlights)
    roots = modules(tag)
    require(roots and names, f"No Lean results to export for {tag}.")
    require(all(name in audited for name in names), "Unknown theorem selected for export.")
    bindir = Path(run("lean", "--print-prefix", capture=True).strip()) / "bin"
    for checker in ("leanexport", "leanchecker", "nanoda_bin", "con-ron"):
        require((bindir / checker).is_file(), f"Cannot find {checker} in {bindir}")
    run("lake", "build", *roots)
    with TemporaryDirectory(prefix="remainder-replay-") as td:
        export = Path(td) / "proofs.ndjson"
        config = Path(td) / "nanoda.json"
        print(f"Exporting {len(names)} theorems from {len(roots)} module(s).", flush=True)
        with export.open("w", encoding="utf8") as buf:
            run("lake", "env", str(bindir / "leanexport"), *roots, "--", *names, stdout=buf)
        require(export.stat().st_size > 0, "Empty export.")
        run(str(bindir / "leanchecker"), "--from-export", str(export))
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "permitted_axioms": sorted(ALLOWED),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "pp_declars": names,
            "print_success_message": True,
        }), encoding="utf8")
        # NanoDa reports to both streams. A success line alone would miss a partial export.
        print("Replaying with NanoDa and checking all requested names.", flush=True)
        result = subprocess.run([str(bindir / "nanoda_bin"), str(config)], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf8")
        if result.returncode:
            raise SystemExit(result.stdout[-4000:])
        seen = reported_theorems(result.stdout)
        missing = [name for name in names if seen[name] != 1]
        require(not missing, f"Missing or duplicated NanoDa statements {missing}")
        ok = re.search(r"Checked [1-9][0-9]* declarations with no errors", result.stdout)
        require(ok, f"No NanoDa success message\n{result.stdout[-2000:]}")
        print(ok.group(), flush=True)
        run(str(bindir / "con-ron"), "--verified", f"--jobs={jobs}", str(export))
    print(f"All three checkers accepted the export for {tag}.")


def main():
    setup()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", choices=["all", *CATALOG], default="all")
    parser.add_argument("--highlights", action="store_true", help="only export the main results")
    parser.add_argument("--jobs", type=int, default=3, help="parallel workers for con-ron")
    args = parser.parse_args()
    require(args.jobs > 0, "Use a positive number of workers.")
    replay(args.target, args.jobs, args.highlights)


if __name__ == "__main__":
    main()
