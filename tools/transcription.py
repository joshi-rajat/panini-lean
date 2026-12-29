"""Cross-check the readings from Lean and compare repeated sūtra texts."""
import csv
from collections import Counter, defaultdict
from pathlib import Path

from coverage_report import catalog
from explorer import edition


def generate():
    refs = catalog(Path(".lake/catalog.tsv"))
    source = edition(refs)
    readings = {}
    with Path("reports/inheritance.csv").open(encoding="utf8", newline="") as f:
        data = {r["sutra"]: r for r in csv.DictReader(f)}
    closest = {r: max(g["carried_sources"].split(), key=lambda k: refs[k][0], default="")
               for r,g in data.items()}
    vocabulary = {w:k for k,w in enumerate(sorted(set(source.values())))}
    labels = {r:vocabulary[w] for r,w in source.items()}
    occurrences = defaultdict(list)
    for ref,word in source.items():
        occurrences[word].append(ref)
    for group in occurrences.values():
        group.sort(key=lambda r: labels.get(closest[r], -1))
        if len(group) != len({source.get(closest[r]) for r in group}):
            raise ValueError("The nearest carried source did not distinguish two entries")
    with Path(".lake/readings.tsv").open(encoding="utf8",newline="") as f:
        for ref,word,roman,split,n,label,slot in csv.reader(f,delimiter="\t"):
            if ref in readings or source[ref] != word or labels[ref] != int(label):
                raise ValueError(f"Wrong row for {ref}")
            if int(slot) != occurrences[word].index(ref):
                raise ValueError(f"Dictionary position mismatch at {ref}")
            tokens = split.split(" ")
            if "" in tokens or len(tokens) - tokens.count("|") != int(n):
                raise ValueError(f"Incorrect token count at {ref}")
            if "".join(tokens).replace("·"," ").replace("|","") != roman:
                raise ValueError(f"Display does not match the tokens at {ref}")
            readings[ref] = [ref,word,roman,split,n,closest[ref],str(len(occurrences[word]))]
    if list(readings) != list(source):
        raise ValueError("Missing or out-of-order transcriptions")
    with Path("reports/transcription.tsv").open("w",encoding="utf8",newline="") as f:
        out = csv.writer(f,delimiter="\t",lineterminator="\n")
        out.writerow(["sutra","devanagari","roman","tokens","count","nearest_carried","occurrences"])
        out.writerows(readings.values())
    repeated = sorted((group for group in occurrences.values() if len(group)>1),
                      key=lambda a:(-len(a),min(refs[r][0] for r in a)))
    n = sum(map(len,repeated))
    hist = Counter(len(group) for group in occurrences.values())
    lines = ["# When the same sūtra appears more than once", "",
        f"The {len(refs):,} entries contain **{len(occurrences):,} different Sanskrit texts**. "
        f"Exactly {len(repeated)} texts occur more than once, across {n} entries. "
        "The comparison includes every written sign, space and punctuation mark.", "",
        "One extra piece of information suffices to identify every entry in this edition. "
        "Take the text of the nearest earlier sūtra listed as supplying carried wording, "
        "or record that there is none. The [Lean proof](../Panini/Identification.lean) "
        "uses the source text itself, without its number. This finding concerns identification. "
        "Other sources may still be needed to understand a rule.", "",
        "| Occurrences per text | Different texts | Entries |","|---:|---:|---:|"]
    lines += [f"| {k} | {v:,} | {k*v:,} |" for k,v in sorted(hist.items())]
    lines += ["","## All repeated texts","",
        "The table follows the edition’s order within each group. "
        "Open the linked entry in the [proof reader](explorer.html) "
        "to compare its claims and sources.", "",
        "| Repeated text | Location | Nearest source of carried wording |","|---|---|---|"]
    for group in repeated:
        for r in sorted(group,key=lambda r:refs[r][0]):
            k = closest[r]
            entry = f"[{k}](explorer.html#{k}) {source[k]}" if k else "None recorded"
            lines.append(f"| {source[r]} | [{r}](explorer.html#{r}) | {entry} |")
    Path("reports/repeated.md").write_text("\n".join(lines)+"\n",encoding="utf8")
    print(f"Read {len(refs):,} entries with {len(occurrences):,} spellings and {n} entries in repeated groups.")


if __name__ == "__main__":
    generate()
