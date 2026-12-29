"""Identify exactly which references gained checks in the integration modules."""

import csv
from collections import defaultdict
from pathlib import Path

from coverage_report import INITIAL, catalog, collect, theorem_index


def write(owners, edges, names, refs, out):
    """Cache one dependency search per theorem, independent of claimed pairs."""
    claims, _ = collect(refs, names)
    closure = {}

    def batches(thm):
        if thm in closure:
            return closure[thm]
        todo, seen, touched = [thm], set(), set()
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            mod = owners[name] or ""
            if mod.startswith("Panini.Batch."):
                touched.add(mod.split(".")[-1])
            todo.extend(edges[name])
        closure[thm] = touched
        return touched

    linked, reached, several, theorems = set(), set(), set(), set()
    chapter_names = defaultdict(set)
    with (out / "extensions.csv").open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["sutra", "original_batch", "module", "theorem", "scope",
                         "reaches_original_batch", "all_batch_dependencies"])
        for ref, (_, batch, _) in refs.items():
            orig = f"B{batch:03}"
            for module, name, scope in claims.get(ref, []):
                if module in INITIAL:
                    continue
                if owners.get(name) != module:
                    raise ValueError(f"Missing proof in declaration graph: {name}")
                linked.add(ref)
                theorems.add(name)
                chapter_names[ref[0]].add(name)
                seen = batches(name)
                if orig in seen:
                    reached.add(ref)
                if len(seen) >= 2:
                    several.add(ref)
                writer.writerow([ref, orig, module, name, scope,
                                 "yes" if orig in seen else "no", " ".join(sorted(seen))])
    summary = (f"**{len(linked):,} different sūtras** have additional checks in "
               f"**{len(theorems):,} distinct indexed theorems** in the integration modules.")
    print(summary)
    lines = [
        "# Additional checks by chapter", "", summary, "",
        "The [detailed table](extensions.csv) lists each sūtra, the new theorem, "
        "its assumptions and the numbered modules it uses. It excludes the first "
        "232 modules, which include the 200 numbered groups and the initial studies. "
        "The [full index](coverage.csv) includes both generations.", "",
        "Each count of sūtras below counts a reference once per column. A sūtra can "
        "have multiple supporting theorems. A theorem can address sūtras in several "
        "chapters. The final two columns can overlap.", "",
        "| Chapter | Sūtras in edition | Additional check | Distinct theorems | Uses original group | Uses two or more groups |",
        "|---:|---:|---:|---:|---:|---:|",
    ]
    for ch in "12345678":
        keys = {r for r in refs if r[0] == ch}
        lines.append(f"| {ch} | {len(keys)} | {len(keys & linked)} | {len(chapter_names[ch])} "
                     f"| {len(keys & reached)} | {len(keys & several)} |")
    lines += [f"| Total | {len(refs):,} | {len(linked):,} | {len(theorems):,} | "
              f"{len(reached):,} | {len(several):,} |", "",
              "A dependency can be a type, a definition or a lemma used in the statement "
              "or the proof. The original group can cover up to twenty sūtras, so reaching "
              "that group does not by itself establish a particular grammatical dependency. "
              "An independent treatment can be useful even when it uses no earlier group. "
              "For specific relationships see the [checked paths](connections.md).", "",
              "See the [certificate register](certificates.md) for local proofs. These counts do not measure how much of "
              "the grammar is complete.", ""]
    lines += [
        "## Additional checks by section", "",
        "Each chapter has four sections (*pādas*). Each cell gives the number "
        "of sūtras with additional checks divided by the section size.", "",
        "| Chapter | First | Second | Third | Fourth |",
        "|---:|---:|---:|---:|---:|",
    ]
    for ch in "12345678":
        cells = [ch]
        for part in "1234":
            keys = {r for r in refs if r.startswith(f"{ch}.{part}.")}
            if not keys:
                raise ValueError(f"Missing section {ch}.{part}")
            cells.append(f"{len(keys & linked)} / {len(keys)}")
        lines.append("| " + " | ".join(cells) + " |")
    lines.append("")
    (out / "extensions.md").write_text("\n".join(lines), encoding="utf8")


if __name__ == "__main__":
    from connections import read_edges
    write(*read_edges(Path(".lake/edges.tsv")), theorem_index(Path(".lake/theorems.tsv")),
          catalog(Path(".lake/catalog.tsv")), Path("reports"))
