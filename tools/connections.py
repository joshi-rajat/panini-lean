"""Check advertised cross-module dependencies against the graph exported by Lean."""

import argparse
from collections import deque
from pathlib import Path
import re
import sys

from coverage_report import resolve, theorem_index, catalog
import extensions
import whole_support


def read_edges(path):
    owners, edges, generated = {}, {}, {}

    def normalized(module, refs):
        # Lean creates a module-local private proof for match equations.
        # Compare its name up to that local prefix, never its public targets.
        pattern = r"^_private\." + re.escape(module) + r"\.[0-9]+\."
        return sorted(re.sub(pattern, "_private.", ref) for ref in refs)
    with path.open(encoding="utf8") as source:
        for line in source:
            mod, obj, *refs = line.rstrip("\n").split("\t")
            if obj in owners:
                # Lean may generate the same equation lemma on demand in
                # several modules. Do not count it as owned by any one.
                if not re.search(r"\.eq_[0-9]+$", obj):
                    raise ValueError(f"Ambiguous declaration {obj}")
                if obj not in generated:
                    generated[obj] = normalized(owners[obj], edges[obj])
                if generated[obj] != normalized(mod, refs):
                    raise ValueError(f"Ambiguous declaration {obj}")
                # Follow only edges present *by exact name* in every copy.
                # No private proof from one client can count for the other.
                edges[obj] = tuple(sorted(set(edges[obj]).intersection(refs)))
                owners[obj] = None
                continue
            owners[obj] = sys.intern(mod)
            edges[obj] = tuple(refs)
    return owners, edges


def paths(seed, targets, owners, edges):
    """A shortest witness for each target, following type and value references."""
    queue = deque([seed])
    seen = {seed: None}
    result = {}
    while queue and len(result) < len(targets):
        name = queue.popleft()
        owner = owners[name]
        if owner in targets and owner not in result:
            path = []
            node = name
            while node:
                path.append(node)
                node = seen[node]
            result[owner] = path[::-1]
        for nxt in sorted(edges[name]):
            if nxt not in seen:
                seen[nxt] = name
                queue.append(nxt)
    return result


def check_links(files, names, owners, edges):
    rows, errors, seen = [], [], set()
    for file in files:
        module = ".".join(file.with_suffix("").parts)
        for i, line in enumerate(file.read_text(encoding="utf8").splitlines(), 1):
            m = re.match(r"^\s*--\s*connects\s*:\s*(.*)$", line)
            if not m:
                continue
            try:
                left, right, name, desc = (s.strip() for s in m[1].split("|", 3))
                if left == right or not all([left, right, name, desc]):
                    raise ValueError("Need two different modules, a theorem and a description")
                theorem = resolve(names.get(module, set()), module, name)
                if owners.get(theorem) != module:
                    raise ValueError(f"Unaudited graph entry for {theorem}")
                key = (theorem, tuple(sorted((left, right))))
                if key in seen:
                    raise ValueError(f"Repeated module pair for {theorem}")
                seen.add(key)
                evidence = paths(theorem, {left, right}, owners, edges)
                for mod in (left, right):
                    if mod not in evidence or len(evidence[mod]) < 2:
                        raise ValueError(f"{theorem} has no dependency in {mod}")
                rows.append((file, theorem, desc, evidence))
            except ValueError as exc:
                errors.append(f"{file}:{i} {exc}")
    if not rows:
        errors.append("No model connections checked")
    if errors:
        raise ValueError("\n".join(errors))
    return rows


def report(rows, out):
    proof_count = len({t for _, t, _, _ in rows})
    modules = {mod for _, _, _, links in rows for mod in links}
    batches = {mod for mod in modules if mod.startswith("Panini.Batch.")}
    summary = (f"{proof_count} theorems link {len(modules)} modules, including "
               f"{len(batches)} numbered modules. The list has {len(rows)} checked pairs "
               "of dependencies, counting each theorem separately.")
    print(summary)
    lines = ["# Connections between models", "", summary, "",
             "Each entry names a theorem and two modules it uses. The audit follows "
             "references in Lean types, definitions and proof terms. Importing a module "
             "alone does not qualify. The paths show one way to reach each module. "
             "A path can end at a type or constructor. The link establishes a dependency. "
             "Read the theorem to see what it says about agreement or disagreement.", "",
             "For sūtra numbers and assumptions see the [proof index](README.md).", ""]
    previous = None
    for file, theorem, desc, links in rows:
        if file != previous:
            lines.extend([f"## [{file.stem}](../{file.as_posix()})", ""])
            previous = file
        lines.extend([f"**`{theorem.rsplit('.', 1)[-1]}`**  {desc}", ""])
        for module, path in sorted(links.items()):
            location = module.replace(".", "/") + ".lean"
            chain = " → ".join(f"`{name}`" for name in path)
            lines.append(f"- [{module}](../{location})  {chain}")
        lines.append("")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines), encoding="utf8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", type=Path, default=Path(".lake/edges.tsv"))
    parser.add_argument("--theorems", type=Path, default=Path(".lake/theorems.tsv"))
    parser.add_argument("--extensions", action="store_true")
    parser.add_argument("--whole-support", action="store_true")
    parser.add_argument("--out", type=Path, default=Path("reports/connections.md"))
    args = parser.parse_args()
    try:
        owners, edges = read_edges(args.graph)
        files = sorted(Path("Panini").rglob("*.lean"))
        names = theorem_index(args.theorems)
        rows = check_links(files, names, owners, edges)
        report(rows, args.out)
        if args.extensions:
            extensions.write(owners, edges, names, catalog(Path(".lake/catalog.tsv")), args.out.parent)
        if args.whole_support:
            whole_support.write(owners, edges, names, catalog(Path(".lake/catalog.tsv")), args.out.parent)
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    main()
