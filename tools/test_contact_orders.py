"""Check both scheduling choices independently in Romanized phones."""
from collections import Counter
import csv
from itertools import product
from pathlib import Path

from test_vowel_pairs import VOWELS, outcomes


def joins(l, r):
    if l[-1] not in VOWELS or r[0] not in VOWELS:
        return {l + r}
    return {l[:-1] + tuple(s.split()) + r[1:] for s in outcomes(l[-1], r[0])}


def order(x, y, z, left_first):
    if left_first:
        blocks = ((l, (z,)) for l in joins((x,), (y,)))
    else:
        blocks = (((x,), r) for r in joins((y,), (z,)))
    return {" ".join(s) for l, r in blocks for s in joins(l, r)}


def relation(left, right):
    if left == right:
        return "equal"
    if left < right:
        return "left subset"
    if right < left:
        return "right subset"
    if left & right:
        return "partial overlap"
    return "disjoint"


def main():
    missing = set(product(VOWELS, repeat=3))
    counts = Counter()
    with Path("reports/contact-orders.csv").open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source):
            key = row["first"], row["middle"], row["last"]
            if key not in missing:
                raise ValueError(f"Duplicate or unknown input {key}")
            missing.remove(key)
            left, right = (order(*key, side) for side in (True, False))
            for side, answers in (("left_first", left), ("right_first", right)):
                seen = row[side].split("|")
                if len(seen) != len(answers) or set(seen) != answers:
                    raise ValueError(f"{key}, {side} produced {seen}, expected {answers}")
            expected = relation(left, right)
            if row["relation"] != expected:
                raise ValueError(f"Incorrect comparison at {key}")
            counts[expected] += 1
    if missing:
        raise ValueError(f"Missing {len(missing)} vowel inputs")
    if counts != {"equal": 1091, "left subset": 84, "right subset": 198,
                  "partial overlap": 530, "disjoint": 294}:
        raise ValueError(f"Changed distribution {counts}")
    print(f"Checked both orders independently on {sum(counts.values())} inputs.")


if __name__ == "__main__":
    main()
