#!/usr/bin/env python3
"""Prepare and verify two independent pdfLaTeX uploads. No network operations."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from catalog import CATALOG, require, setup
from papers import PAPERS, RECORD, audit_source, compile_one, digest

OUTPUT = Path("submission/hexagon")
AUTHOR = "Jason Davies"
ORCID = "0009-0009-2264-445X"
EMAIL = "jason@jasondavies.com"
TAGS = {
    "seeded-gcd": ("math.LO", "cs.CC", "cs.LO", "math.NT"),
    "packed-divisors": ("cs.CC", "math.NT", "math.LO"),
}


def field(text, pattern):
    values = re.findall(pattern, text, re.S)
    require(len(values) == 1, f"Expected exactly one {pattern}")
    return values[0]


def author_sheet(tag, text):
    """Use the canonical manuscript for all repeated text."""
    title = CATALOG[tag]["title"]
    printed = field(text, r"\\title\{\\bfseries ([^{}]+)\}")
    require(" ".join(printed.replace("\\\\", " ").split()) == title, f"Check the title of {tag}")
    require(field(text, r"pdfauthor=\{([^}]+)\}") == AUTHOR, f"Check the author of {tag}")
    byline = r"\author{\href{https://orcid.org/" + ORCID + "}{" + AUTHOR + "}}"
    if tag == "seeded-gcd":
        footnote = r"\thanks{\href{mailto:" + EMAIL + r"}{\nolinkurl{" + EMAIL + "}}}"
        byline = r"\author{" + AUTHOR + footnote + "}"
    require(text.count(byline) == 1, f"Check the byline in {tag}")
    provenance = " ".join(field(text, r"\\paragraph\{Provenance\.\}\s*(.*?)\n\n").split())
    require("GPT-6.3-Astra" in provenance and "\\" not in provenance,
            f"Check the plain-text disclosure in {tag}")
    require("Research draft" not in text and "For review" not in text,
            f"Review the running heads of {tag}")
    msc = field(text, r"\\textit\{2020 Mathematics Subject Classification\.\} ([^\.]+)\.")
    keywords = field(text, r"pdfkeywords=\{([^}]+)\}")
    require(r"\textit{Keywords.} " + keywords + "." in text, f"Check keywords for {tag}")
    abstract = field(text, r"\\begin\{abstract\}\s*(.*?)\s*\\end\{abstract\}")
    abstract = "\n\n".join(" ".join(p.split()) for p in abstract.split("\n\n"))
    require(abstract.count("$") % 2 == 0 and all(cmd not in abstract for cmd in
            (r"\ref", r"\cite", r"\begin", r"\input")), f"Check the abstract for {tag}")
    subjects = TAGS[tag]
    decisions = "Choose the license and report your own level of understanding when depositing."
    if tag == "seeded-gcd":
        require("No part of this contribution has been checked and understood by a human."
                in provenance, "Review human understanding for the seeded-gcd draft.")
        decisions = ("Draft license is CC BY 4.0. Human understanding is recorded as no parts. "
                     "Review these declarations and confirm rights before final submission.")
    return f"""# {title}

[Upload {tag}.tex](../../paper/{tag}.tex) · [Preview](../../paper/{tag}.pdf) · [Deposit guide](README.md)

## Suggested form entries

| Field | Value |
| --- | --- |
| Contributor | [{AUTHOR}](https://orcid.org/{ORCID}) |
| ORCID iD | {ORCID} |
| Primary subject | {subjects[0]} |
| Additional subjects | {', '.join(subjects[1:])} |
| MSC 2020 | {msc} |
| Keywords | {keywords} |
| Text origin | Primarily AI-generated |
| Research tool | OpenAI Codex, GPT-6.3-Astra |
| Formal verification | Lean 4 and Mathlib |

## Provenance statement

{provenance}

## Abstract for copying

```tex
{abstract}
```

## Contributor decisions

{decisions}
The [verification guide](../../docs/VERIFICATION.md) describes the local checks.
The historical Palomar record applies only to the earlier manuscript.
"""


def check(target="all", *, write=False, build=False, exact=False):
    records = json.loads(RECORD.read_text(encoding="utf8"))
    for tag in (TAGS if target == "all" else [target]):
        source = PAPERS[tag]
        audit_source(source)
        record = records[tag]
        require(digest(source) == record["tex_sha256"] and
                digest(source.with_suffix(".pdf")) == record["pdf_sha256"],
                f"Recheck the paper manifest for {tag}")
        text = source.read_text(encoding="utf8")
        require(not re.search(r"\\(?:include|input|bibliography|addbibresource|includegraphics)\b",
                              text), f"Unexpected external dependency in {source}")
        result = author_sheet(tag, text)
        if build:
            with TemporaryDirectory(prefix="hexagon-") as tmp:
                pdf, pages, results = compile_one(source, Path(tmp))
                require(pages == record["pages"] and results == record["results"],
                        f"Rebuilt {source} differs in pagination or numbered claims")
                if exact:
                    require(digest(pdf) == record["pdf_sha256"], f"PDF mismatch for {tag}")
        sheet = OUTPUT / (tag + ".md")
        if write:
            sheet.write_text(result, encoding="utf8")
        require(sheet.read_text(encoding="utf8") == result,
                f"Stale {sheet}. Review the source and run scripts/hexagon.py --write.")
        print(f"Checked {source} against {sheet}.", flush=True)
    if build:
        print("Rebuilt each selected source on its own." +
              (" Verified identical PDF bytes." if exact else ""))


if __name__ == "__main__":
    setup()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", default="all", choices=["all", *TAGS])
    parser.add_argument("--write", action="store_true", help="regenerate local form sheets")
    parser.add_argument("--exact-pdf", action="store_true", help="compare all rebuilt PDF bytes")
    args = parser.parse_args()
    check(args.target, write=args.write, build=True, exact=args.exact_pdf)
