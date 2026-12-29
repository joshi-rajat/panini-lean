"""Link numbered references to restricted claims in the audited Lean environment."""

import argparse
from certification import certificates, check_roles, write_table
from collections import defaultdict
import csv
from pathlib import Path
import re
import sys


# The first 232 modules were the root, these files, and the 200 numbered files.
INITIAL = {"Panini." + name for name in """
Batches Budget Catalog Chains Conflict Context Cuts Distinct Elision Frontier
Fruit FruitAgreement GradeAgreement Indeclinables Initial Intervals Inventory
Labels Markers Minimum Optimality Pragrhya Priority PriorityAgreement Pronouns
Substitution Table Total Tradeoff TwoClasses Width
""".split()} | {"Panini"} | {f"Panini.Batch.B{n:03}" for n in range(1, 201)}


def catalog(path):
    refs = {}
    with path.open(encoding="utf-8") as f:
        for ordinal, ref, batch, slot in csv.reader(f, delimiter="\t"):
            if int(ordinal) != len(refs) + 1 or ref in refs:
                raise ValueError(f"Out-of-order row or duplicate reference at {ref}")
            refs[ref] = int(ordinal), int(batch), int(slot)
    if len(refs) != 3983 or {b for _, b, _ in refs.values()} != set(range(1, 201)):
        raise ValueError("Expected the complete 3,983-reference catalog in 200 batches")
    return refs


def full_sections(refs, passed):
    """Contiguous pādas with an accepted certificate at every number."""
    grouped = defaultdict(list)
    for ref in refs:
        grouped[ref.rsplit(".", 1)[0]].append(ref)
    return [section for section in grouped.values() if set(section) <= passed]


def theorem_index(path):
    names = defaultdict(set)
    with path.open(encoding="utf-8") as f:
        for module, name in csv.reader(f, delimiter="\t"):
            names[module].add(name)
    return names


def resolve(names, module, name):
    if module + "." + name in names:
        return module + "." + name
    if name in names and not name.startswith("_private."):
        return name
    matches = [n for n in names if n.endswith("." + name) and not n.startswith("_private.")]
    if len(matches) != 1:
        raise ValueError(f"{name} matches {len(matches)} public theorems in this module")
    return matches[0]


def collect(refs, names, partial=False):
    """Count distinct references separately from distinct theorem names."""
    claims = defaultdict(list)
    errors = []
    batches = set()
    for path in sorted(Path("Panini").rglob("*.lean")):
        module = ".".join(path.with_suffix("").parts)
        if partial and module not in names:
            continue
        batch = None
        if module.startswith("Panini.Batch."):
            if not re.fullmatch(r"Panini\.Batch\.B\d{3}", module):
                errors.append(f"Unexpected batch module {module}")
                continue
            batch = int(module[-3:])
            batches.add(batch)
        found = 0
        for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            marker = re.match(r"^\s*--\s*coverage\s*:\s*(.*)$", line)
            if not marker:
                continue
            try:
                ref, name, scope = (x.strip() for x in marker[1].split("|", 2))
                if not name or not scope or ref not in refs or " | " in scope:
                    raise ValueError(f"Wrong reference or incomplete claim for {ref}")
                if batch is not None and refs[ref][1] != batch:
                    raise ValueError(f"{ref} belongs in batch {refs[ref][1]}")
                theorem = resolve(names.get(module, set()), module, name)
                if batch is not None and not theorem.startswith(module + "."):
                    raise ValueError(f"{theorem} outside {module}")
                if any(t == theorem for _, t, _ in claims[ref]):
                    raise ValueError(f"Duplicate link from {ref} to {theorem}")
                claims[ref].append((module, theorem, scope))
                found += 1
            except ValueError as ex:
                errors.append(f"{path}:{line_no} {ex}")
        if batch is not None and (module not in names or not found):
            errors.append(f"{path} has no audited claims")
    if not partial and batches != set(range(1, 201)):
        errors.append("Expected one module for each batch from B001 to B200")
    if errors:
        raise ValueError("\n".join(errors))
    return claims, batches


def write_reports(refs, claims, batches, out, decisions):
    out.mkdir(exist_ok=True, parents=True)
    passed = {ref for ref, item in decisions.items() if item["review"] == "pass"}
    status = {ref: "certified" if ref in passed else "partial" if claims.get(ref) else "open"
              for ref in refs}
    with (out / "coverage.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["ordinal", "sutra", "batch", "position", "status", "theorems", "scope"])
        for ref, (i, b, pos) in refs.items():
            links = claims.get(ref, [])
            writer.writerow([i, ref, f"B{b:03d}", pos, status[ref],
                             " | ".join(t for _, t, _ in links),
                             " | ".join(s for _, _, s in links)])
    extended = {ref for ref, links in claims.items() if any(m not in INITIAL for m, _, _ in links)}
    n = sum(value != "open" for value in status.values())
    complete = len(passed)
    first_only = {r for r in refs if status[r] == "partial" and r not in extended}
    extra_partial = {r for r in extended if status[r] == "partial"}
    unlinked = {r for r in refs if status[r] == "open"}
    categories = (passed, extra_partial, first_only, unlinked)
    if sum(map(len, categories)) != len(refs) or set.union(*categories) != set(refs):
        raise ValueError("Progress categories must partition the edition")
    distinct = len({t for links in claims.values() for _, t, _ in links})
    lines = [
        "# Aṣṭādhyāyī proof index", "",
        f"**{n:,} of {len(refs):,} references** have at least one verified claim. "
        f"The index links to **{distinct:,} distinct Lean theorems** across "
        f"{len(batches)} numbered modules and the separate case studies.", "",
        f"**{complete:,} of {len(refs):,} have a certified local reading "
        f"({complete / len(refs):.2%}).** "
        f"**{len(extended):,}** have [additional checks](extensions.md) beyond the initial studies. "
        "Additional checks alone cannot confer certification.", "",
        "Open the [certificate register](certificates.md) for the rules, input domains, "
        "sources and separate AI review. See the [method](../docs/certification.md) for "
        "the checks that distinguish local certification from proof of the full grammar.", "",
        "The [full index](coverage.csv) lists every theorem and its scope. "
        "**Certified** means the implementation matches the separately stated reading "
        "for all queries, including rejected alternatives, and passed the documented "
        "review. **Partial** means checked claims exist without an accepted certificate. "
        "**Open** means no proof is linked. None of these counts measures the percentage "
        "of Sanskrit grammar implemented.", "",
        "The [inheritance report](inheritance.md) follows the recorded source pointers in all eight chapters.", "",
        "See [connections between models](connections.md) for separate checks of "
        "which definitions appear together in a theorem or its dependencies.", "",
        "The numbering follows [this edition](https://github.com/ashtadhyayi-com/data/blob/"
        "1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt). "
        "[Catalog.lean](../Panini/Catalog.lean) proves that every reference in this "
        "numbering occurs in exactly one batch. Run `./verify.sh` to rebuild the index.", "",
        "## Progress by chapter", "",
        "Each sūtra appears once below. **First pass only** means it has a limited proof "
        "in the initial work and no further study. **Additional checks, still partial** "
        "includes pending reviews and readings held for revision. The "
        "[Lean index](CertifiedIndex.lean) checks the distinct local certificate count.", "",
        "| Chapter | References | Certified locally | Additional checks, still partial | First pass only | No linked claim |",
        "|---:|---:|---:|---:|---:|---:|",
    ]
    for ch in range(1, 9):
        row = [ref for ref in refs if ref.startswith(f"{ch}.")]
        counts = [sum(ref in group for ref in row) for group in categories]
        lines.append(f"| {ch} | {len(row)} | " + " | ".join(map(str, counts)) + " |")
    lines.append(f"| All | {len(refs):,} | " + " | ".join(f"{len(g):,}" for g in categories) + " |")
    if complete < len(refs) == 3983:
        lines.extend(["", f"**{len(refs)-complete:,} sūtras** still lack a certified local reading. "
                      "The [Lean index](CertifiedIndex.lean) proves that the reviewed list and "
                      "the remaining list together contain every number exactly once."])
    if complete == len(refs) == 3983:
        lines.extend(["", "**All 3,983 numbers have a certified local reading.** "
                      "The [Lean index](CertifiedIndex.lean) proves that every valid citation "
                      "has an entry (`everyLocalReading`). Looking it up returns the matching "
                      "program, specification and proof (`lookupExact`). Invalid numbers "
                      "return no entry. How these readings work together remains open.", "",
                      "A lookup that returns a single number for each literal wording can "
                      "get at most 3,914 of 3,983 entries right (`bestTextOnly`). "
                      "Adding the nearest source of carried wording, using its text or "
                      "recording its absence, retrieves every local proof (`lookupByWording`). "
                      "See the [repeated texts](repeated.md) and [proof](../Panini/TextLookup.lean)."])
    elif 100 * complete >= 99 * len(refs):
        lines.extend(["", "The [Lean theorem `atLeast99Percent`](CertifiedIndex.lean) checks that "
                      "at least 99% of the edition has certified local readings. "
                      f"Reaching that threshold takes {(99 * len(refs) + 99) // 100:,} distinct numbers."])
    elif 10 * complete >= 9 * len(refs):
        lines.extend(["", "The [Lean theorem `atLeastNineTenths`](CertifiedIndex.lean) checks that "
                      "at least nine tenths of the edition have distinct approved entries. "
                      f"The minimum qualifying count is {(9 * len(refs) + 9) // 10:,}."])
    elif 4 * complete >= 3 * len(refs):
        lines.extend(["", "The [Lean theorem `atLeastThreeQuarters`](CertifiedIndex.lean) checks that "
                      "at least three quarters of this edition have distinct approved entries. "
                      f"The minimum qualifying count is {(3 * len(refs) + 3) // 4:,}."])
    elif 2 * complete >= len(refs):
        lines.extend(["", "The [Lean theorem `atLeastHalf`](CertifiedIndex.lean) checks that "
                      "twice the number of distinct approved entries is at least the size "
                      f"of the edition. The minimum qualifying count is {(len(refs) + 1) // 2:,}."])
    sections = full_sections(refs, passed)
    if sections:
        lines.extend(["", "## Sections with a certified local reading at every number", "",
                      "For each section below, Lean proves that every valid number has an "
                      "entry in the [certificate index](CertifiedIndex.lean). This gives a "
                      "separate proof for each rule. How all of them interact remains open.", "",
                      "| Section | Rules | Lean theorem |", "|---|---:|---|"])
        for section in sections:
            part = section[0].rsplit(".", 1)[0]
            lines.append(f"| {part} | {len(section)} | `pada_{part.replace('.', '_')}` |")
        for chapter in range(1, 9):
            numbers = {r for r in refs if r.startswith(f"{chapter}.")}
            if numbers and numbers <= passed:
                lines.extend(["", f"`chapter_{chapter}` proves the same membership claim for all "
                              f"{len(numbers)} numbers in Chapter {chapter}."])
    lines += ["", "## Numbered modules", "",
              "The counts include any overlap with [the case studies](../Panini.lean).",
              "", "| Source | First | Last | With proofs | No linked claim |", "|---|---|---|---:|---|"]
    for b in range(1, 201):
        row = [ref for ref, (_, batch, _) in refs.items() if b == batch]
        missing = [ref for ref in row if ref not in claims]
        name = f"B{b:03d}"
        label = f"[{name}](../Panini/Batch/{name}.lean)" if b in batches else name
        lines.append(f"| {label} | {row[0]} | {row[-1]} | {len(row) - len(missing)} "
                     f"| {', '.join(missing) or '—'} |")
    (out / "README.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(lines[2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=Path(".lake/catalog.tsv"))
    parser.add_argument("--theorems", type=Path, default=Path(".lake/theorems.tsv"))
    parser.add_argument("--out", type=Path, default=Path("reports"))
    parser.add_argument("--partial", action="store_true",
                        help="During development, index only audited batch modules")
    args = parser.parse_args()
    if args.partial and args.out == Path("reports"):
        parser.error("Use a separate --out directory for interim reports")
    try:
        refs = catalog(args.catalog)
        claims, batches = collect(refs, theorem_index(args.theorems), args.partial)
        if not args.partial:
            check_roles()
        decisions = {} if args.partial else certificates(refs, claims)
        args.out.mkdir(exist_ok=True, parents=True)
        write_table(decisions, args.out)
        write_reports(refs, claims, batches, args.out, decisions)
    except (ValueError, OSError) as e:
        sys.exit(str(e))


if __name__ == "__main__":
    main()
