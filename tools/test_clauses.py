"""Rebuild the candidate readings forwards and compare the Lean inverse."""
from itertools import product
from pathlib import Path
import sys


def segmentations(word):
    """Short and long tokens are independent alternatives, with no lexicon."""
    if not word:
        yield ()
        return
    for rest in segmentations(word[1:]):
        yield (word[0],) + rest
    if word[:2] in {"ai", "au", "kh", "gh", "ch", "jh", "ṭh", "ḍh", "th", "dh", "ph", "bh"}:
        for rest in segmentations(word[2:]):
            yield (word[:2],) + rest


def expected():
    bodies = ("mitr", "phal", "kṛ", "ai", "aikhṭhau", "sukh", "pustak", "bhavan")
    actions = {"drink": "pib", "cross": "tar", "see": "paśy"}
    endings = {"singular": "ati", "dual": "ataḥ", "plural": "anti"}
    rows = {}
    for base, adv, action, number in product(bodies, ("atra", "adhunā"), actions, endings):
        predicate = actions[action] + endings[number]
        for role in ("agent", "object", "locus"):
            if role == "agent" and number != "dual":
                continue
            noun_count = 1 if role == "locus" else 2
            joined = base + "e" + (adv[1:] if noun_count == 1 else adv)
            readings = rows.setdefault(joined + predicate, set())
            for phones in segmentations(base):
                readings.add(f"{' '.join(phones)} + a / {noun_count} / {role} / "
                             f"{adv} / {action} ({number})")
    return rows


def main(path):
    rows = expected()
    total = len(rows)
    seen = 0
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        text, count, *answers = line.split("\t")
        if text not in rows:
            raise ValueError(f"Unknown or repeated observation {text}")
        wanted = rows.pop(text)
        if int(count) != len(answers) or len(answers) != len(wanted) or set(answers) != wanted:
            raise ValueError(f"Disagreement on {text}: {wanted ^ set(answers)}")
        seen += len(answers)
    if rows:
        raise ValueError(f"Missing {len(rows)} strings")
    print(f"Replayed {seen} readings of {total} unsegmented strings.")


if __name__ == "__main__":
    main(sys.argv[1])
