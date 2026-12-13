#!/usr/bin/env python3
"""Build each standalone paper from its LaTeX source and check its references."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from claim_map import locations
from catalog import CATALOG, require, setup, targets

RECORD = Path("validation/papers.json")
PAPERS = {tag: Path(x["source"]) for tag, x in CATALOG.items() if x["source"].endswith(".tex")}
BAD_LOG = re.compile(r"(^!|warning[: ]|^Overfull \\[hv]box|^Missing character:)", re.I | re.M)


def bibliography_entries(text):
    """Yield normalized reference text, including TeX markup."""
    for match in re.finditer(r"\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem\{|\\end\{thebibliography\})",
                             text, re.S):
        yield match[1], " ".join(match[2].split())


def companion_source(entry):
    """Resolve a companion citation to the source used for title checks and indexing."""
    match = re.search(r"\\proofsource\{(paper/[\w-]+\.pdf)\}", entry)
    if match:
        pdf = Path(match[1])
        require(pdf.is_file(), f"Missing companion {pdf}")
        return pdf.with_suffix(".tex")
    match = re.search(r"\\texttt\{(paper/[\w-]+\.(?:md|tex))\}", entry)
    return Path(match[1]) if match else None


def check_bibliography(source, text, keys):
    entries = dict(bibliography_entries(text))
    require(entries.keys() == keys, f"Cannot parse bibliography of {source}")
    guide = Path("docs/SOURCES.md").read_text(encoding="utf8")
    for key, entry in entries.items():
        title = re.search(r"\\emph\{([^{}]+)\}", entry)
        path = companion_source(entry)
        if path:
            require(path.is_file() and path != source, f"Bad companion {path} in {source}")
            if path.suffix == ".md":
                expected = path.read_text(encoding="utf8").splitlines()[0].removeprefix("# ")
            else:
                require(path in PAPERS.values(), f"Uncataloged companion {path}")
                expected = CATALOG[path.stem]["title"]
            require(title and title[1] == expected,
                    f"Companion title for {key} in {source} differs from {path}")
        else:
            urls = re.findall(r"\\(?:href|url)\{(https://[^}]+)\}", entry)
            require(urls and all(url in guide for url in urls),
                    f"Review the external citation {key} in {source} and docs/SOURCES.md.")


def audit_source(source):
    raw = source.read_text(encoding="utf8")
    text = re.sub(r"(?<!\\)%[^\n]*", "", raw)
    labels = Counter(re.findall(r"\\label\{([^}]+)\}", text))
    refs = set(re.findall(r"\\(?:auto|eq|page)?ref\{([^}]+)\}", text))
    bibliography = Counter(re.findall(r"\\bibitem\{([^}]+)\}", text))
    citations = {item.strip() for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", text)
                 for item in group.split(",")}
    for name, counts in (("label", labels), ("citation", bibliography)):
        duplicates = [s for s, n in counts.items() if n != 1]
        require(not duplicates, f"{source} has duplicate {name}s {duplicates}")
    require(not refs - set(labels), f"{source} has unresolved references {refs - set(labels)}")
    require(citations == set(bibliography),
            f"{source} has unmatched citations or bibliography entries {citations ^ set(bibliography)}")
    check_bibliography(source, text, bibliography.keys())
    tag = source.stem
    title = re.search(r"pdftitle=\{([^}]+)\}", text)
    require(title and title[1] == CATALOG[tag]["title"], f"Title mismatch for {source}")
    if CATALOG[tag]["modules"]:
        for check in ("check", "replay"):
            require(f"./scripts/{check}.sh {tag}" in text, f"Missing {check} instructions in {source}")
    for path in re.findall(r"paper/[\w-]+\.(?:tex|md|pdf)", text):
        require(Path(path).is_file(), f"Missing companion {path} in {source}")
    return len(labels), len(bibliography)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def compile_one(source, td):
    file = source.name
    base = source.stem
    shutil.copyfile(source, td / file)
    env = os.environ.copy()
    env.update({"SOURCE_DATE_EPOCH": "1797120000", "FORCE_SOURCE_DATE": "1", "TZ": "UTC"})
    prev = None
    for _ in range(6):
        res = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                              "-halt-on-error", file], cwd=td, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(res.returncode == 0, f"{file} failed\n{res.stdout[-2400:].decode('utf8', 'replace')}")
        state = [(p.name, digest(p)) for p in sorted(td.iterdir()) if p.suffix in {".toc", ".aux", ".out"}]
        if prev == state:
            break
        prev = state
    else:
        raise SystemExit(f"References did not stabilize in {file}")
    log = (td / f"{base}.log").read_text(encoding="latin1")
    problems = "\n".join(log[m.start():m.start()+200] for m in BAD_LOG.finditer(log))
    require(not problems, f"{source} contains TeX warnings\n{problems[:3200]}")
    pages = re.search(r"Output written on (?:\S+)\s+\((\d+) pages?", log)
    require(pages, f"Cannot find page count for {file}")
    results = locations(source, (td / f"{base}.aux").read_text(encoding="utf8"))
    return td / f"{base}.pdf", int(pages[1]), results


def main():
    setup()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=["all", *CATALOG], nargs="?", default="all")
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--write", action="store_true", help="install newly built PDFs and digests")
    flags.add_argument("--exact", action="store_true", help="require identical PDF bytes")
    args = parser.parse_args()
    require(set(PAPERS.values()) == set(Path("paper").glob("*.tex")), "Paper catalog differs from sources.")
    picked = [tag for tag in targets(args.target) if tag in PAPERS]
    if not picked:
        print(f"{args.target} is documented in Markdown.")
        return
    records = json.loads(RECORD.read_text(encoding="utf8")) if RECORD.exists() else {}
    if args.target == "all" and args.write:
        records = {}
    for tag in picked:
        source = PAPERS[tag]
        labels, citations = audit_source(source)
        pdf = source.with_suffix(".pdf")
        with TemporaryDirectory(prefix="paper-") as tmp:
            output, pages, results = compile_one(source, Path(tmp))
            if args.write:
                shutil.copyfile(output, pdf)
            require(pdf.is_file(), f"Missing {pdf}")
            if args.exact:
                require(digest(pdf) == digest(output), f"PDF differs bytewise for {source}")
            entry = {"tex_sha256": digest(source), "pdf_sha256": digest(pdf),
                     "pages": pages, "results": results}
            if args.write:
                records[tag] = entry
            else:
                require(records.get(tag) == entry,
                        f"Recorded source, PDF or pagination is stale for {tag}. See docs/VERIFICATION.md.")
            print(f"{tag} compiled in isolation. {pages} pages, {labels} labels, "
                  f"{citations} reference{'s' if citations != 1 else ''}.", flush=True)
    if args.write:
        RECORD.write_text(json.dumps(records, indent=2, sort_keys=True) + "\n", encoding="utf8")
    if args.target == "all":
        require(set(records) == set(PAPERS), "PDF manifest includes a stale or missing target.")
        require(set(Path("paper").glob("*.pdf")) == {p.with_suffix(".pdf") for p in PAPERS.values()},
                "Paper catalog differs from PDF set.")


if __name__ == "__main__":
    main()
