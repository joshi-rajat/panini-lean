"""Join reviewed rule readings to closed RuleExact declarations exported by Lean.

A review cannot manufacture a proof and a proof cannot review a reading.
The review records are local, versioned records of a separate AI review.
Their source fingerprints detect stale records. They are not signatures.
"""
import csv
import hashlib
import re
from functools import lru_cache
from pathlib import Path
from urllib.parse import urlparse


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def fingerprint(path):
    """Include the rule module and all its local Lean imports."""
    data = path.read_bytes()
    h = hashlib.sha256(data)
    for name in re.findall(r"^import\s+(Panini(?:\.\w+)+)\b", data.decode(), re.M):
        h.update(fingerprint(Path(name.replace(".", "/") + ".lean")).encode())
    return h.hexdigest()


def readings(path):
    result = {}
    for i, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1):
        match = re.match(r"^\s*--\s*reading\s*:\s*(.*)", line)
        if match:
            fields = [s.strip() for s in match[1].split("|")]
            require(len(fields) == 5 and all(fields), f"{path}:{i} needs five reading fields")
            ref, name, reading, inputs, source = fields
            url = urlparse(source)
            require(url.scheme == "https" and url.netloc, f"{path}:{i} needs a source link")
            require(ref not in result, f"{path}:{i} duplicate reading for {ref}")
            result[ref] = (name, reading, inputs, source)
    return result


def load_review(path, review_dir, candidates):
    review = review_dir / (path.stem + ".tsv")
    if not review.exists():
        return {}
    lines = review.read_text(encoding="utf8").splitlines()
    require(lines and lines[0] == "# sources " + fingerprint(path),
            f"{review} is stale. Review the changed sources before accepting it.")
    decisions = {}
    for i, line in enumerate(lines[1:], 2):
        fields = line.split("\t")
        require(len(fields) == 3, f"{review}:{i} needs three fields")
        ref, verdict, note = (s.strip() for s in fields)
        require(ref in candidates and ref not in decisions and verdict in ("pass", "hold") and note,
                f"{review}:{i} invalid, duplicate or unknown decision")
        decisions[ref] = (verdict, note)
    require(set(decisions) == set(candidates), f"{review} must account for every reading")
    return decisions


def review_roles(rows, modules):
    """Check declared separation of authors and reviewers, not their identity."""
    covered = set()
    for row in rows:
        name = row["module"]
        author, reviewer = row["initial_author"], row["first_reviewer"]
        editor, final = row["revision_author"], row["revision_reviewer"]
        require(name not in covered and name in modules, f"Unknown or repeated review role for {name}")
        require(author and reviewer and author != reviewer, f"Missing or self review for {name}")
        require(bool(editor) == bool(final) and (not editor or final not in {author, editor}),
                f"Missing or self review of revision for {name}")
        covered.add(name)
    require(covered == modules, f"Missing review roles for {sorted(modules - covered)}")


def check_roles(directory=Path("tools/reviews"), roles=Path("tools/reviewers.csv")):
    modules = {p.stem for p in directory.glob("*.tsv")}
    with roles.open(encoding="utf8", newline="") as source:
        review_roles(csv.DictReader(source), modules)


def check_export(path):
    statements = {}
    with path.open(encoding="utf8") as f:
        for module, name, ref in csv.reader(f, delimiter="\t"):
            key = (module, name)
            require(key not in statements, f"duplicate exported theorem {name}")
            statements[key] = ref
    return statements


def certificates(refs, claims, exact_path=Path(".lake/exact.tsv"),
                 root=Path("Panini/Certified"), review_dir=Path("tools/reviews")):
    exact = check_export(exact_path)
    data = {}
    mods = sorted(root.glob("*.lean"))
    extra = {p.stem for p in review_dir.glob("*.tsv")} - {p.stem for p in mods}
    require(not extra, f"Reviews without modules {sorted(extra)}")
    for path in mods:
        module = "Panini.Certified." + path.stem
        candidates = readings(path)
        require(candidates, f"{path} has no readings")
        decisions = load_review(path, review_dir, candidates)
        for ref, (short, reading, inputs, source) in candidates.items():
            require(ref in refs and ref not in data, f"Unknown or duplicate certificate {ref}")
            proofs = [n for m, n, _ in claims[ref] if m == module and
                      (n == short or n.endswith("." + short))]
            require(len(proofs) == 1, f"{path} missing or ambiguous coverage for {ref} {short}")
            proof = proofs[0]
            require(exact.pop((module, proof), None) == ref,
                    f"{path} {proof} is not an audited closed RuleExact for {ref}")
            verdict, note = decisions.get(ref, ("pending", "Awaiting separate review."))
            data[ref] = dict(sutra=ref, review=verdict, theorem=proof,
                             reading=reading, inputs=inputs, source=source,
                             finding=note, module=module)
    require(not exact, f"Unregistered closed certificates {sorted(exact)[:5]}")
    return {ref: data[ref] for ref in refs if ref in data}


def write_table(data, out):
    with (out / "certificates.csv").open("w", encoding="utf8", newline="") as f:
        fields = ["sutra", "review", "theorem", "reading", "inputs", "source", "finding", "module"]
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(data.values())
    passed = sum(item["review"] == "pass" for item in data.values())
    held = sum(item["review"] == "hold" for item in data.values())
    pending = len(data) - passed - held
    print(f"Local rules certified {passed}, held {held}, pending review {pending}.")
    lines = ["# Local rule certificates", "",
             f"**{passed:,} passed** · {held:,} held for revision · {pending:,} awaiting review", "",
             "The [method](../docs/certification.md) distinguishes proof of a chosen reading "
             "from agreement on the interpretation of the Sanskrit. Each entry links to its "
             "source and to the full proof. The [downloadable table](certificates.csv) "
             "also includes the inputs and the separate AI review.", "",
             "The [Lean index](CertifiedIndex.lean) checks the proof, citation and position "
             "of each passing entry and proves the resulting count has no duplicate numbers.", ""]
    for ref, row in data.items():
        path = row["module"].replace(".", "/") + ".lean"
        name = row["theorem"].rsplit(".", 1)[1]
        lines.extend([f"## {ref} · {row['review']}", "",
                      row["reading"], "", f"**Inputs** — {row['inputs']}", "",
                      f"**Review** — {row['finding']}", "",
                      f"[Text or commentary]({row['source']}) · [Lean proof of `{name}`](../{path})", ""])
    (out / "certificates.md").write_text("\n".join(lines), encoding="utf8")
