"""Shared manifest, target selection and exact comparisons for the research checks."""
from __future__ import annotations

import difflib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
CATALOG = json.loads((ROOT / "validation/catalog.json").read_text(encoding="utf8"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = ROOT / "validation/Axioms.lean"
SNAPSHOT = ROOT / "validation/axioms.txt"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def setup():
    require(__debug__ and not os.getenv("PYTHONOPTIMIZE"),
            "Run with assertions enabled and PYTHONOPTIMIZE unset.")
    require(sys.version_info >= (3, 10), "Use Python 3.10 or newer.")
    os.chdir(ROOT)
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"


def run(*args, capture=False, **kwargs):
    print("+", *args, flush=True)
    proc = subprocess.run(args, check=True, text=True, encoding="utf8",
                          capture_output=capture, **kwargs)
    if capture:
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr)
        return proc.stdout


def compare(path, actual):
    path = Path(path)
    expected = path.read_text(encoding="utf8")
    if expected != actual:
        diff = "".join(difflib.unified_diff(expected.splitlines(True), actual.splitlines(True),
                                            fromfile=str(path), tofile="actual"))
        raise SystemExit(f"{path} differs\n{diff[:8000]}")
    print(f"Matched {path.name}.", flush=True)


def targets(name):
    if name == "all":
        return list(CATALOG)
    require(name in CATALOG, f"Unknown target {name}")
    return [name]


def modules(name):
    return ["ShortGCD"] if name == "all" else [
        f"ShortGCD.{m}" for m in CATALOG[name]["modules"]]


def audits():
    """Map each audited declaration to one target, preserving file order."""
    selected = {}
    group = None
    for line in AXIOMS.read_text(encoding="utf8").splitlines():
        if line.startswith("-- @target "):
            group = line.removeprefix("-- @target ")
            require(group in CATALOG and CATALOG[group]["modules"], f"Bad group {group}")
        elif line.startswith("#print axioms "):
            goal = line.removeprefix("#print axioms ")
            require(group and goal.startswith("ShortGCD.") and goal not in selected,
                    f"Bad or duplicate axiom request {line}")
            selected[goal] = group
        else:
            require(not line or line.startswith("--") or line in {"module", "import ShortGCD"},
                    f"Unexpected line in {AXIOMS.name} {line!r}")
    for tag, entry in CATALOG.items():
        require(bool(entry["modules"]) == (tag in selected.values()),
                f"Missing Lean entry point or axiom group for {tag}")
        for short in entry["highlights"]:
            require(selected.get("ShortGCD." + short) == tag,
                    f"Unaudited highlight {tag} {short}")
    return selected


def goals(name, highlights=False):
    if highlights:
        return ["ShortGCD." + t for tag in targets(name) for t in CATALOG[tag]["highlights"]]
    selected = audits()
    if name == "all":
        return list(selected)
    include = {"ShortGCD." + t for t in CATALOG[name].get("also", [])}
    require(include <= selected.keys(), f"Unregistered supplementary result for {name}")
    return [g for g, tag in selected.items() if tag == name or g in include]


def parse_axioms(text):
    """Require exactly the standard output forms of Lean's #print axioms."""
    # Lean wraps long lists after commas. Normalize just those breaks,
    # leaving other diagnostics visible and retaining the full raw snapshot.
    rows = {}
    for line in re.sub(r",\n +", ", ", text).splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
        require(m, f"Unexpected axiom line {line!r}")
        name, raw = m.groups()
        axioms = set(raw.split(", ")) if raw else set()
        require(name not in rows and axioms <= ALLOWED, f"Invalid or duplicate audit {line}")
        rows[name] = line + "\n"
    return rows


def expected_axioms():
    rows = parse_axioms(SNAPSHOT.read_text(encoding="utf8"))
    require(list(rows) == list(audits()), "Axiom transcript and requests differ.")
    return rows


def source_file(module):
    return Path(module.replace(".", "/") + ".lean")


def checks(tag):
    for key in dict.fromkeys(k for t in targets(tag) for k in CATALOG[t]["checks"]):
        path, expected = {
            "examples": ("remainder_only_certificate.py", "examples.jsonl"),
            "certificates": ("scripts/check_certificates.py", "replay.json"),
            "benchmark_certificates": ("scripts/benchmark_certificates.py", "benchmark_certificates.json"),
        }.get(key, (f"scripts/check_{key}.py", f"{key}.txt"))
        yield key, path, "validation/" + expected


def verification_line(tag):
    """The command table in docs/VERIFICATION.md mirrors the actual target selector."""
    count = len(goals(tag))
    checks_text = ", ".join(f"[`{name}`](../{source})" for name, source, _ in checks(tag))
    replay = f"`./scripts/replay.sh {tag}`" if count else "Written proof"
    return f"| {count} | `./scripts/check.sh {tag}` | {replay} | {checks_text or '—'} |"
