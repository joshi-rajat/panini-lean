"""Independently check the Lean navigation index and show one route per link."""
from collections import Counter
import csv
from pathlib import Path

from coverage_report import catalog
from scope_report import read_export


def compute(rows, retained):
    """Propagate ancestors in ordinal order, independently of the Lean certificates."""
    if len(rows) != len(retained):
        raise ValueError("Reduction row count differs from the source table")
    original, reached, routes = [], [], []
    for i, ((carried, scope), kept) in enumerate(zip(rows, retained)):
        direct = (set(carried) | set(scope)) - {i}
        if any(x < 0 or x >= i for x in direct):
            raise ValueError(f"Non-earlier source at ordinal {i}")
        indirect = set().union(*(reached[x] for x in direct))
        if len(set(kept)) != len(kept) or set(kept) != direct - indirect:
            raise ValueError(f"Wrong minimum edge set at ordinal {i}")
        paths = {}
        for parent in sorted(kept):
            paths[parent] = (i, parent)
            for dest, tail in routes[parent].items():
                path = (i,) + tail
                if dest not in paths or (len(path), path) < (len(paths[dest]), paths[dest]):
                    paths[dest] = path
        if set(paths) != direct | indirect:
            raise ValueError(f"Reachability changed at ordinal {i}")
        original.append(direct)
        reached.append(set(paths))
        routes.append(paths)
    return original, routes


def run():
    names = list(catalog(Path(".lake/catalog.tsv")))
    rows, _ = read_export(Path(".lake/scope.tsv"))
    retained = []
    for line in Path(".lake/kept.tsv").read_text(encoding="utf8").splitlines():
        i, targets = line.split("\t")
        if int(i) != len(retained):
            raise ValueError(f"Wrong ordinal in the exported index at {i}")
        retained.append(list(map(int, targets.split())))
    original, routes = compute(rows, retained)
    counts = Counter(map(len, retained))
    nd, nk = sum(map(len, original)), sum(map(len, retained))
    if (nd, nk) != (20890, 3923):
        raise ValueError("Count differs from Panini.Reduction.minimum")
    if set(counts) != {0, 1, 2}:
        raise ValueError("Unexpected source count per row")

    def show(ids):
        return " ".join(names[i] for i in ids)

    out = Path("reports")
    with (out / "navigation.csv").open("w", newline="", encoding="utf8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["sutra", "retained_links", "original_links", "reachable_earlier_rows"])
        for i, name in enumerate(names):
            writer.writerow([name, show(sorted(retained[i])), show(sorted(original[i])), len(routes[i])])
    distance = Counter()
    with (out / "routes.csv").open("w", newline="", encoding="utf8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["sutra", "original_target", "steps_in_minimal_index", "one_shortest_route"])
        for i, row in enumerate(original):
            for j in sorted(row):
                steps = len(routes[i][j]) - 1
                distance[steps] += 1
                writer.writerow([names[i], names[j], steps, show(routes[i][j])])
    i, j = names.index("6.1.123"), names.index("6.1.77")
    route = " → ".join(names[z] for z in routes[i][j])
    lines = [
        "# The smallest index for following earlier sources", "",
        f"**{nk:,} links suffice, and every one is necessary.** The chosen edition "
        f"has {nd:,} distinct direct links to earlier sūtras. Starting anywhere in "
        "the book and following the smaller index reaches exactly the same set "
        "of source rows. Every minimum index keeps the same links.", "",
        "[Lean checks the minimum](../Panini/Reduction.lean) and the result for "
        "any list of starting references. It permits competing indexes with "
        "shortcuts, repeated links or loops. The comparison counts all outgoing "
        "links in the 3,983 rows.", "",
        "## What the smaller index leaves out", "",
        "A short index takes more steps to follow. For example, the edition "
        "links 6.1.123 directly to 6.1.77. The minimum index takes this route.", "",
        route, "",
        "This is a way to look up source numbers. An intermediate rule may "
        "inherit different words. Consult the [original numerical fields](inheritance.csv) "
        "and the edition for the actual content of each link.", "",
        "[All rows](navigation.csv) · [One route for every original link](routes.csv)", "",
        "## Rows that need two links", "",
        f"Of the {len(names):,} rows, {counts[0]} have no earlier source, "
        f"{counts[1]:,} need one link each and {counts[2]} need two.", "",
        "| Starting sūtra | Earlier sources to keep |", "|---|---|",
    ]
    lines.extend(f"| {names[i]} | {', '.join(names[x] for x in sorted(xs))} |"
                 for i, xs in enumerate(retained) if len(xs) == 2)
    lines += ["", "## Cost of finding a direct source again", "",
              "These distances come from an [independent reconstruction](../tools/reduction.py) "
              "of the index. It checks all reachable pairs and the shortest routes "
              "through the retained links.", "",
              "| Steps in the minimum index | Original links |", "|---:|---:|"]
    lines.extend(f"| {n} | {distance[n]:,} |" for n in sorted(distance))
    (out / "navigation.md").write_text("\n".join(lines) + "\n", encoding="utf8")
    print(f"Navigation index has {nk:,} links for {sum(map(len,routes)):,} reachable pairs.")


if __name__ == "__main__":
    run()
