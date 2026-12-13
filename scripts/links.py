#!/usr/bin/env python3
"""Validate local links, source line anchors, coverage and verification targets offline."""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import re
from urllib.parse import unquote, urlsplit

from catalog import CATALOG, ROOT, checks, goals, require, setup, verification_line
from claim_map import LEDGER, statements
from papers import PAPERS, RECORD, audit_source, digest

LINK = re.compile(r"(?<!!)\[([^]\n]+)\]\(([^)\s]+)\)")
FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
COMMAND = re.compile(r"\./scripts/(check|replay)\.sh(?:[ \t]+([a-z][\w-]*))?")


@lru_cache(None)
def read(path):
    return path.read_text(encoding="utf8")


def lines(path):
    marker = None
    for n, s in enumerate(read(path).splitlines(), start=1):
        match = FENCE.match(s)
        if match:
            if marker is None:
                marker = match[1]
            elif match[1].startswith(marker):
                marker = None
            continue
        if marker is None:
            yield n, s
    require(marker is None, f"Unclosed code block in {path}")


@lru_cache(None)
def headings(path):
    anchors = set()
    for _, s in lines(path):
        m = re.match(r"^#{1,6} (.*)$", s)
        if not m:
            continue
        title = LINK.sub(r"\1", m[1]).lower().strip()
        slug = re.sub(r"[^\w\- ]", "", title).replace(" ", "-")
        name = slug
        i = 0
        while name in anchors:
            i += 1
            name = f"{slug}-{i}"
        anchors.add(name)
    return anchors


def check_link(src, n, dest, pages):
    target = urlsplit(dest)
    where = f"{src}:{n} links to {dest}"
    if target.scheme:
        require(target.scheme == "https" and target.hostname, f"Bad external link. {where}")
        return "external"
    require(not target.netloc and not target.path.startswith("/") and not target.query,
            f"Use a repository-relative path. {where}")
    path = (src.parent / unquote(target.path) if target.path else src).resolve()
    require(path.is_relative_to(ROOT), f"Link leaves the project. {where}")
    path = path.relative_to(ROOT)
    require(path.exists(), f"Missing destination. {where}")
    anchor = unquote(target.fragment)
    if not anchor:
        return "local"
    line = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
    if line and path.suffix in {".lean", ".tex", ".py", ".sh"}:
        start = int(line[1])
        end = int(line[2] or start)
        require(1 <= start <= end <= len(read(path).splitlines()), f"Bad line. {where}")
    elif path.suffix == ".md":
        require(anchor in headings(path), f"No such heading. {where}")
    elif path.suffix == ".pdf" and re.fullmatch(r"page=\d+", anchor):
        require(1 <= int(anchor[5:]) <= pages.get(path, 0), f"No such PDF page. {where}")
    else:
        raise SystemExit(f"Unknown type of fragment. {where}")
    return "anchor"


def check_catalog():
    records = json.loads(read(RECORD))
    ledger = json.loads(read(LEDGER))
    require(set(records) == set(ledger) == set(PAPERS), "Update the paper and claim maps.")
    require(set(Path("paper").glob("*.tex")) == set(PAPERS.values()), "Uncataloged manuscript.")
    pages = {}
    claim_map = read(Path("docs/CLAIMS.md"))
    expected_claims = 0
    for tag, item in CATALOG.items():
        path = Path(item["source"])
        require(path.is_file(), f"No source file for {tag}")
        for _, script, expected in checks(tag):
            require(Path(script).is_file() and Path(expected).is_file(), f"Missing check for {tag}")
        if tag not in PAPERS:
            continue
        audit_source(path)
        doc = path.with_suffix(".pdf")
        entry = records[tag]
        require(entry["tex_sha256"] == digest(path) and entry["pdf_sha256"] == digest(doc),
                f"Stale files for {tag}. Rebuild the paper and audit the change.")
        results = statements(path)
        require(ledger[tag].keys() == results.keys() == entry["results"].keys(),
                f"Numbered results do not match for {tag}")
        for key, (kind, line) in results.items():
            number, page = entry["results"][key]
            mode, detail, _ = ledger[tag][key]
            pointer = (f"| [{kind} {number}](../{doc}#page={page}) "
                       f"[TeX](../{path}#L{line}) | {mode} | {detail}")
            require(claim_map.count(pointer) == 1,
                    f"Stale or missing claim link for {tag} {key}. Run scripts/index.py --write.")
            expected_claims += 1
        pages[doc] = entry["pages"]
    require(claim_map.count("[TeX](") == expected_claims, "Unexpected claim links in docs/CLAIMS.md.")
    require(set(Path("paper").glob("*.pdf")) == set(pages), "Uncataloged PDF.")
    return pages


def main():
    setup()
    pages = check_catalog()
    sources = [Path("README.md"), *sorted(Path("docs").rglob("*.md")),
               *sorted(Path("paper").rglob("*.md")), *sorted(Path("submission").rglob("*.md"))]
    for path in ["VERIFICATION", "COVERAGE", "CLAIMS", "SOURCES", "THEOREMS", "DEPENDENCIES"]:
        require(Path(f"docs/{path}.md").is_file(), f"Missing docs/{path}.md")
    counts = Counter()
    for src in sources:
        for n, s in lines(src):
            for m in LINK.finditer(s):
                counts[check_link(src, n, m[2], pages)] += 1
    for src in [*sources, *PAPERS.values()]:
        for cmd, tag in COMMAND.findall(read(src)):
            if tag and tag != "all":
                require(tag in CATALOG, f"Unknown verification target {tag} in {src}")
                if cmd == "replay":
                    require(goals(tag), f"No Lean replay target for {tag} in {src}")
    guide = read(Path("docs/VERIFICATION.md"))
    check_count = len(list(checks("all")))
    require(f"all {check_count} distinct scripts" in guide,
            "Update the number of computations in docs/VERIFICATION.md.")
    require(f"contains {len(pages)} research manuscripts" in read(Path("README.md")),
            "Update the manuscript count in README.md.")
    for tag in CATALOG:
        require(verification_line(tag) in guide.splitlines(),
                f"Review the verification instructions for {tag}.")
    print(f"Checked {counts['local'] + counts['anchor']} local Markdown links "
          f"({counts['anchor']} fragments), {len(pages)} papers and {len(CATALOG)} targets.")
    print(f"External Markdown links ({counts['external']}) checked for syntax only. "
          "See docs/SOURCES.md for citation notes.")


if __name__ == "__main__":
    main()
