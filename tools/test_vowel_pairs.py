"""Recompute all ordinary contacts in Romanized phones, without the Lean tables."""
from collections import Counter
import csv
from itertools import product
from pathlib import Path

VOWELS = ("a", "ā", "i", "ī", "u", "ū", "ṛ", "ṝ", "ḷ", "e", "o", "ai", "au")
FAMILY = {x: group for group in ("aā", "iī", "uū", "ṛṝḷ") for x in group}
GLIDE = dict(zip(VOWELS[2:9], "yyvvrrl"))
EXPAND = {"e": "a y", "o": "a v", "ai": "ā y", "au": "ā v"}
LONG = {"aā": "ā", "iī": "ī", "uū": "ū", "ṛṝḷ": "ṝ"}


def outcomes(x, z):
    if x in EXPAND:
        if x in ("e", "o") and z == "a":
            return [x]
        return [f"{EXPAND[x]} {z}"]
    same = FAMILY[x] == FAMILY.get(z)
    if same:
        primary = LONG[FAMILY[x]]
    elif x in GLIDE:
        primary = f"{GLIDE[x]} {z}"
    elif z in EXPAND:
        primary = "ai" if z in ("e", "ai") else "au"
    elif z in "ṛṝḷ":
        primary = "a l" if z == "ḷ" else "a r"
    else:
        primary = "e" if z in "iī" else "o"
    answers = [primary]
    if (x in GLIDE and not same) or z in ("ṛ", "ḷ"):
        short = "ḷ" if x == "ḷ" else FAMILY[x][0]
        answers.append(f"{short} {z}")
    return answers


def main():
    expected = Counter((s, x, z) for x, z in product(VOWELS, repeat=2)
                       for s in outcomes(x, z))
    with Path("reports/vowel-pairs.csv").open(encoding="utf-8", newline="") as source:
        reader = csv.reader(source)
        if next(reader) != ["phones", "left", "right"]:
            raise ValueError("Unexpected vowel report header")
        observed = Counter(tuple(r) for r in reader)
    if observed != expected:
        raise ValueError(f"Missing {expected - observed}, extra {observed - expected}")
    counts = Counter(s for s, _, _ in observed.elements())
    if Counter(counts.values()) != {1: 72, 2: 69, 4: 6, 5: 2, 9: 1} or counts["ṝ"] != 9:
        raise ValueError("Changed distribution of underlying pairs")
    print(f"Reproduced all {len(expected)} entries for {len(counts)} resolved sound sequences.")


if __name__ == "__main__":
    main()
