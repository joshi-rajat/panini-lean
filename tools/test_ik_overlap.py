"""Recompute the overlap table from ordinary Romanized vowels.

This tests the table export, including its transliteration. The
phonological assumptions are the same as in the two-rule Lean study.
"""
import csv
import itertools
from pathlib import Path

STARTS = tuple("iīuūṛṝḷ")
VOWELS = ("a", "ā", *STARTS, "e", "o", "ai", "au")
FAMILY = {x: f for f in ("iī", "uū", "ṛṝḷ") for x in f}
GLIDE = dict(zip(STARTS, "yyvvrrl"))


def apply_edits(triple, side):
    phones = list(triple)
    steps = 0
    while True:
        sites = [i for i, (a, b) in enumerate(zip(phones, phones[1:]))
                 if a in STARTS and b in VOWELS]
        if not sites:
            return steps, "".join(phones)
        i = sites[side]
        a, b = phones[i:i + 2]
        phones[i:i + 2] = [FAMILY[a][1]] if b in FAMILY[a] else [GLIDE[a], b]
        steps += 1


def check(path):
    expected = set(itertools.product(STARTS, STARTS, VOWELS))
    with path.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            triple = tuple(row[key] for key in ("first", "middle", "last"))
            if triple not in expected:
                raise ValueError(f"Unexpected or duplicate input {triple}")
            expected.remove(triple)
            for side, label in ((0, "left"), (-1, "right")):
                observed = (int(row[label + "_edits"]), row[label + "_output"])
                wanted = apply_edits(triple, side)
                if observed != wanted:
                    raise ValueError(f"{triple} {label} gave {observed}, expected {wanted}")
            agree = triple[2] in FAMILY[triple[1]]
            if row["agree"] != str(agree).lower():
                raise ValueError(f"Bad family classification at {triple}")
    if expected:
        raise ValueError(f"Missing {len(expected)} triples")


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1] / "reports" / "ik-overlap.csv")
    print("Compared all 1,274 Romanized outputs and edit counts.")
