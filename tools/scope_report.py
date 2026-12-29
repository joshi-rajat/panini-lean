"""Cross-check Lean's exported ordinals and build the inheritance tables."""
from collections import Counter
import csv
import hashlib
from pathlib import Path

from coverage_report import catalog
from scope_data import SOURCE, TARGET, extract, generate, rank

# Numeric table and depth output, canonical LF line endings on all platforms.
EXPORT = "f323dcf0f8f9bf2caa6ab75b0ede08871adf8942672cb3a3bbdb984899600a32"


def read_export(path):
    text = path.read_text(encoding="utf8")
    if hashlib.sha256(text.encode("utf8")).hexdigest() != EXPORT:
        raise ValueError("The exported numerical scope table differs from the recorded edition")
    rows, depths = [], []
    for line in text.splitlines():
        idx, an, ad, depth = line.split("\t")
        if int(idx) != len(rows):
            raise ValueError(f"Unexpected ordinal {idx}")
        rows.append((list(map(int, an.split())), list(map(int, ad.split()))))
        depths.append(int(depth))
    return rows, depths


def run():
    refs = catalog(Path(".lake/catalog.tsv"))
    names = list(refs)
    rows, depths = read_export(Path(".lake/scope.tsv"))
    if TARGET.read_text(encoding="utf8") != generate(rows, refs):
        raise ValueError("Decoded ordinal lists do not regenerate the Lean input")
    path = Path(".tools/panini-3983.json")
    if path.exists() and list(extract(path, refs)) != rows:
        raise ValueError("The original edition does not match the table exported by Lean")
    levels, parents = rank(rows)
    if levels != depths:
        raise ValueError("Independent dynamic program disagrees with certified depths")
    out = Path("reports")
    out.mkdir(exist_ok=True)
    n_carried = n_scope = n_edges = n_self = n_anchor = 0

    def source_text(ids):
        return " ".join(names[i] for i in ids)

    with (out / "inheritance.csv").open("w", encoding="utf8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["sutra", "carried_sources", "scope_sources", "strict_sources",
                    "depth", "one_longest_predecessor"])
        for i, (a, b) in enumerate(rows):
            n_carried += len(a)
            n_scope += len(b)
            n_self += b.count(i)
            n_anchor += i in b
            earlier = sorted((set(a) | set(b)) - {i})
            n_edges += len(earlier)
            w.writerow([names[i], source_text(a), source_text(b), source_text(earlier),
                        levels[i], "" if parents[i] is None else names[parents[i]]])

    top = max(levels)
    winners = [i for i, h in enumerate(levels) if h == top]
    if [names[i] for i in winners] != ["6.4.117", "6.4.118", "7.3.115"] or top != 21:
        raise ValueError("Check the data against Panini.Inheritance.longest_iff")
    counts = Counter(levels)
    summary = f"The longest chain visits {top + 1} sūtras in {top} steps."
    print(summary, "Starts:", ", ".join(names[i] for i in winners))
    lines = [
        "# How far back do the recorded sources lead?", "",
        f"**{summary}** A chain starts at a sūtra and follows one recorded pointer "
        "to an earlier source at a time. The only starts that reach this length "
        "are **6.4.117, 6.4.118 and 7.3.115**.", "",
        "For example, 4.2.112 points back to 4.2.111 for the lineage condition "
        "and to 4.2.110 for the affix. The [row table](inheritance.csv) lets you "
        "follow such links for every sūtra.", "",
        "## What the theorem covers", "",
        f"The input is the two numerical source fields in the [chosen edition]({SOURCE}). "
        "The field `an` points to material carried over from earlier rules. "
        "The field `ad` records the scope of headings. The table preserves repeated "
        "pointers. For the chain calculation we count each distinct earlier source once. "
        "A heading may identify itself, which contributes no step.", "",
        "| Count from the exported data | Total |", "|---|---:|",
        f"| Numbered rows | {len(rows):,} |", f"| Carried source entries | {n_carried:,} |",
        f"| Scope source entries | {n_scope:,} |", f"| Self entries | {n_self:,} |",
        f"| Rows with a self entry | {n_anchor:,} |", f"| Distinct strict ordered links | {n_edges:,} |",
        f"| Rows with no earlier source | {counts[0]:,} |", "",
        "[Scope.lean](../Panini/Scope.lean) proves the recurrence for an arbitrary "
        "table satisfying the local checks. [ScopeAudit.lean](../Panini/ScopeAudit.lean) "
        "checks the rank at every row of [the numerical input](../Panini/ScopeData.lean). "
        "[Inheritance.lean](../Panini/Inheritance.lean) proves the maximum and the "
        "complete list of starting references. The descriptive counts above come from "
        "the export. The proof concerns the graph supplied by this edition. "
        "A chain may switch which words it follows. It gives no bound on the number "
        "of grammatical operations in a derivation or the distance a single word travels.", "",
        "## One longest chain from each start", "",
        "Equal-length continuations can tie. This table chooses the lowest ordinal in a tie.", ""]
    for i in winners:
        chain = []
        while i is not None:
            chain.append(names[i])
            i = parents[i]
        lines += [f"### {chain[0]}", "", " → ".join(chain), ""]
    lines += ["## Depth distribution", "", "| Maximum steps | Sūtras |", "|---:|---:|"]
    lines.extend(f"| {i} | {counts[i]} |" for i in range(top+1))
    lines += ["", "## Reproduction", "",
              "Run `./verify.sh`. It exports the table from Lean and compares every "
              "rank to an independent calculation. To compare directly to the source, "
              "download the pinned file linked above and run "
              "`python3 tools/scope_data.py --source /path/to/data.txt` after verification. "
              "The script checks its SHA-256 and reconstructs all numerical rows. "
              "The verification script performs this comparison automatically if the "
              "file is present as `.tools/panini-3983.json`.", ""]
    (out / "inheritance.md").write_text("\n".join(lines), encoding="utf8")


if __name__ == "__main__":
    run()
