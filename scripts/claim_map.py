"""Cross-reference numbered results with source lines, PDF pages and proof declarations."""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import re

from catalog import CATALOG, goals, require, source_file

LEDGER = Path("validation/claims.json")
START = re.compile(r"\\begin\{(theorem|corollary|lemma|proposition)\}")
LABEL = re.compile(r"\\label\{([^}]+)\}")
AUX = re.compile(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", re.M)


def statements(path):
    """Match each numbered result, including results in the appendix."""
    text = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text(encoding="utf8"))
    out = {}
    for match in START.finditer(text):
        kind = match[1]
        end = text.index(r"\end{" + kind + "}", match.end())
        labels = LABEL.findall(text, match.end(), end)
        require(labels, f"Unlabeled {kind} in {path}")
        label = labels[0]
        require(label not in out, f"Repeated {label} in {path}")
        out[label] = (kind.capitalize(), text.count("\n", 0, match.start())+1)
    return out


def locations(path, aux):
    """Read the actual theorem numbers and pages from the stable TeX build."""
    labels = {tag: [num, int(page)] for tag, num, page in AUX.findall(aux)}
    results = statements(path)
    require(labels.keys() >= results.keys(), f"Missing PDF anchors for {path}")
    return {key: labels[key] for key in results}


def resolve(roots, symbols, tag, key, short):
    matches = [row for row in symbols["ShortGCD." + short] if row["module"] in roots[tag]]
    require(len(matches) == 1, f"Missing or ambiguous {short} for {tag} {key}")
    return matches[0]


def document(roots, rows, banner):
    symbols = defaultdict(list)
    for row in rows:
        symbols[row["name"]].append(row)
    ledger = json.loads(LEDGER.read_text(encoding="utf8"))
    pdf = json.loads(Path("validation/papers.json").read_text(encoding="utf8"))
    tags = [tag for tag, item in CATALOG.items() if item["source"].endswith(".tex")]
    require(set(tags) == set(ledger) == set(pdf), "Mismatch between papers and claim map.")
    counts = Counter()
    body = []
    for tag in tags:
        item = CATALOG[tag]
        source = Path(item["source"])
        results = statements(source)
        numbered = pdf[tag]["results"]
        require(results.keys() == ledger[tag].keys() == numbered.keys(),
                f"Stale map of statements for {source}")
        body.extend([f"## {item['title']}", "", f"Verify with `./scripts/check.sh {tag}`.", "",
                     "| Result | Proof | Scope and Lean entry points |", "| --- | --- | --- |"])
        audited = set(goals(tag))
        for key, (kind, line) in results.items():
            mode, detail, names = ledger[tag][key]
            require(mode in {"Lean", "Mixed", "Written"} and detail and "|" not in detail,
                    f"Bad status or description for {tag} {key}")
            require(isinstance(names, list) and (bool(names) == (mode != "Written")),
                    f"Missing or unexpected Lean results for {tag} {key}")
            counts[mode] += 1
            num, page = numbered[key]
            require(1 <= page <= pdf[tag]["pages"], f"Bad PDF page for {tag} {key}")
            links = []
            proofs = []
            for short in names:
                row = resolve(roots, symbols, tag, key, short)
                if row['kind'] == 'theorem':
                    require(row['name'] in audited and not row['private'],
                            f"{short} for {tag} {key} is missing from the proof replay.")
                    proofs.append(short)
                file = source_file(row["module"])
                links.append(f"[`{short}`](../{file}#L{row['line']})")
            require(proofs or mode == 'Written', f"No explicit proof entry for {tag} {key}")
            pointer = (f"[{kind} {num}](../{source.with_suffix('.pdf')}#page={page}) "
                       f"[TeX](../{source}#L{line})")
            scope = detail + (" " + ", ".join(links) if links else "")
            body.append(f"| {pointer} | {mode} | {scope} |")
        body.append("")
    header = [
        banner, "# Numbered results and proof coverage", "",
        f"The {len(tags)} papers contain **{sum(counts.values())} numbered results**. "
        "The first link goes to the start of the result in the PDF. The TeX link "
        "opens the statement. The last column identifies the relevant declarations "
        "in the `ShortGCD` namespace. All cited Lean theorems and lemmas appear in "
        "the respective paper's proof export. Definitions are linked for context.", "",
        f"- **Lean** ({counts['Lean']}) means the cited declarations give the result, "
        "allowing changes of notation, elementary rearrangements or packaging.",
        f"- **Mixed** ({counts['Mixed']}) means formal results cover part of the argument. "
        "The manuscript supplies additional deductions or a model translation.",
        f"- **Written** ({counts['Written']}) means the claim relies on a paper proof. "
        "A finite check alone earns no formal coverage.", "",
        "These classifications are an editorial audit. The scripts check labels, page "
        "numbers, declaration names and import reachability. They cannot determine "
        "whether a mathematical statement matches its formal specification. "
        "See [coverage notes](COVERAGE.md) for assumptions and unnumbered claims, "
        "[theorem index](THEOREMS.md) for the complete inventory and "
        "[verification guide](VERIFICATION.md) for replay instructions.", "",
    ]
    return "\n".join(header+body).rstrip()+"\n"
