"""Make a self-contained reading copy of the audited claims and source modules.

The sūtra text is the s field of the pinned edition. No commentary or
modern translation is copied. Regenerate it with --source FILE. Its
matching with a passage is independent of Lean's logical proof audit.
"""
import argparse
from collections import defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

from coverage_report import INITIAL, catalog, collect, theorem_index
from scope_data import SHA256, SOURCE

TEXT = Path("tools/sutras.tsv")
DIGEST = "ac79ae658b82de8f94a0ecd3c3760b68589cce379760090ab51c79b3fcd0c8ae"


def comparison(lines):
    """Read the four cases directly from Lean, with no browser implementation."""
    answers = {}
    for row in csv.reader(lines, delimiter="\t"):
        if len(row) != 4 or not set(row) <= {"true", "false"}:
            raise ValueError("Invalid comparison row")
        river, name, strict, extended = (field == "true" for field in row)
        key = f"{int(river)}{int(name)}"
        if key in answers:
            raise ValueError("Repeated comparison input")
        answers[key] = [strict, extended]
    if len(answers) != 4:
        raise ValueError("Incomplete set of comparison inputs")
    return answers


def edition(refs, source=None):
    if source:
        raw = source.read_bytes()
        if sha256(raw).hexdigest() != SHA256:
            raise ValueError("Unexpected source revision")
        text = "".join(f"{r['a']}.{r['p']}.{r['n']}\t{r['s']}\n" for r in json.loads(raw)["data"])
    else:
        text = TEXT.read_text(encoding="utf8")
    if sha256(text.encode("utf8")).hexdigest() != DIGEST:
        raise ValueError("The reading text differs from the pinned edition")
    rows = [s.split("\t") for s in text.splitlines()]
    if list(refs) != [n for n, value in rows if value]:
        raise ValueError("A sūtra number differs from the verified catalog")
    if source:
        TEXT.write_text(text, encoding="utf8")
    return dict(rows)


def build(source=None):
    refs = catalog(Path(".lake/catalog.tsv"))
    texts = edition(refs, source)
    with Path("reports/transcription.tsv").open(encoding="utf8", newline="") as f:
        tokens = {r["sutra"]:r for r in csv.DictReader(f, delimiter="\t")}
    if {k:r["devanagari"] for k,r in tokens.items()} != texts:
        raise ValueError("Run the transcription check for this edition")
    claims, _ = collect(refs, theorem_index(Path(".lake/theorems.tsv")))
    with Path("reports/coverage.csv").open(encoding="utf8", newline="") as f:
        coverage = list(csv.DictReader(f))
    if [r["sutra"] for r in coverage] != list(refs):
        raise ValueError("Run the proof index for this edition first")
    statuses = {r["sutra"]: r["status"] for r in coverage}
    for r in coverage:
        if r["status"] not in {"partial", "certified", "open"} or (
            (r["status"] == "open") != (not claims.get(r["sutra"]))
        ):
            raise ValueError(f"Coverage and claims disagree at {r['sutra']}")
    with Path("reports/certificates.csv").open(encoding="utf8", newline="") as f:
        evaluations = {r["sutra"]: r for r in csv.DictReader(f)}
    if {n for n, r in evaluations.items() if r["review"] == "pass"} != {
        n for n, status in statuses.items() if status == "certified"
    }:
        raise ValueError("Certificate register and coverage disagree")
    with Path("reports/navigation.csv").open(encoding="utf8", newline="") as f:
        nav = {r["sutra"]: r for r in csv.DictReader(f)}
    with Path("reports/inheritance.csv").open(encoding="utf8", newline="") as f:
        graph = {r["sutra"]: r for r in csv.DictReader(f)}
    if list(refs) != list(nav) or list(refs) != list(graph):
        raise ValueError("Navigation and edition rows differ")
    modules, positions = {}, {}
    rows, unique, more = [], set(), set()
    unknown = set()
    for ref in refs:
        links = []
        for mod, thm, scope in claims[ref]:
            if mod not in modules:
                body = Path(mod.replace(".", "/") + ".lean").read_text(encoding="utf8")
                modules[mod] = body
                byname = defaultdict(list)
                for line_num, line in enumerate(body.splitlines(), 1):
                    decl = re.search(r"\b(?:theorem|lemma)\s+([^\s({:\[]+)", line)
                    if decl:
                        byname[decl[1].split(".")[-1]].append(line_num)
                positions[mod] = byname
            locs = positions[mod][thm.split(".")[-1]]
            line = locs[0] if len(locs) == 1 else 0
            if not line:
                unknown.add(thm)
            links.append([mod, thm, scope, line, mod not in INITIAL])
            unique.add(thm)
            if mod not in INITIAL:
                more.add(ref)
        if not links:
            raise ValueError(f"No audited link for {ref}")
        g, n = graph[ref], nav[ref]
        if set(g["strict_sources"].split()) != set(n["original_links"].split()):
            raise ValueError(f"Numerical source mismatch for {ref}")
        t = tokens[ref]
        cert = evaluations.get(ref)
        lead = cert["theorem"] if cert else None
        if lead and not any(c[1] == lead and c[3] for c in links):
            raise ValueError(f"Missing source for certificate {ref}")
        rows.append(dict(id=ref, status=statuses[ref], cert=cert, text=texts[ref], roman=t["roman"], split=t["tokens"],
                         nearest=t["nearest_carried"], claims=sorted(links, key=lambda c: (c[1] != lead, not c[-1])),
                         carried=g["carried_sources"].split(), headings=g["scope_sources"].split(),
                         keep=n["retained_links"].split(), depth=int(g["depth"]),
                         count=int(n["reachable_earlier_rows"])))
    with Path("reports/extensions.csv").open(encoding="utf8", newline="") as f:
        if more != {r["sutra"] for r in csv.DictReader(f)}:
            raise ValueError("Additional checks disagree with the report")
    if "Panini.ReadingContrast.disagreement_iff" not in unique:
        raise ValueError("The comparison needs its audited disagreement theorem")
    with Path(".lake/contrast.tsv").open(encoding="utf8") as f:
        comparison_rows = comparison(f)
    data = dict(rows=rows, modules=modules, source=SOURCE, theoremCount=len(unique),
                extended=len(more), comparison=comparison_rows)
    template = Path("tools/explorer.html").read_text(encoding="utf8")
    if template.count("@@DATA@@") != 1:
        raise ValueError("Missing or repeated data slot")
    packed = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    html = template.replace("@@DATA@@", packed)
    Path("reports/explorer.html").write_text(html, encoding="utf8")
    print(f"Reader contains {len(rows):,} rows, {len(unique):,} theorems and "
          f"{len(unknown)} unlocated source declarations.")
    return unknown


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path)
    build(parser.parse_args().source)
