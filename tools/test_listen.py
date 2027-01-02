"""Regenerate nominal spans, then count paths from left to right.

The spelling generator in test_declension starts with pre-contact
inflections. Try every possible base, without using the cut widths or
any of the nominal analyses exported by Lean.
"""

import csv
from itertools import product
from pathlib import Path
import sys

from test_declension import ADVERBS, paradigm


SMALL = (
    "rāmośvamatrapaśyati", "rāmāvaśvāvatrapaśyataḥ", "devebhyotrapaśyati",
    "mitreatrapaśyati", "teeetrapaśyati", "rāmāṇyadhunātaranti", "rāmāṇiadhunātaranti",
    "devāyadhunāpibanti", "devāadhunāpibanti", "rāmeṇādhunātarati", "rāmābhyāmatrapibataḥ",
    "rāmādatratarataḥ", "devānamarānatrapaśyati", "deveṣvatrapaśyanti",
    "deveṣuatrapaśyanti", "devāyamarāyatrapaśyanti", "devebhyodhunāpibataḥ",
    "mitretrapibati", "mitreadhunāpaśyataḥ", "aṃotrapaśyati", "teṃotrapaśyati",
)
REJECT = (
    "mitretrataraṃti", "rāmodhunāpibataḥ", "rāmenādhunātarati", "devasyātrapaśyati",
    "otrapaśyati", "trapaśyati", "paśyati", "rāmo tra paśyati", "devotrapaśyatas",
    "?etratarati", "",
)
LONG = "t" + "e" * 41 + "trapaśyati"
VERBS = {"see": "paśy", "drink": "pib", "cross": "tar"}
ENDINGS = {"singular": "ati", "dual": "ataḥ", "plural": "anti"}
ROLES = {"nominative": "agent", "accusative": "object", "instrumental": "instrument",
         "dative": "recipient", "ablative": "source", "locative": "locus"}


def edges(text, start, adverb, agreement):
    """Generate every eligible next mention, including an empty inner body."""
    choices = []
    for end in range(start, len(text)):
        body = text[start:end]
        # The initial noun can have ṃ. A later body must also admit
        # a phone spelling after setting aside the shared onset a.
        if start and "ṃ" in body:
            continue
        base = ("a" if start else "") + body
        for (stem, gender, case, number, cue), forms in paradigm(base):
            if cue != adverb or case not in ROLES:
                continue
            if case == "nominative" and number != agreement:
                continue
            for form in forms:
                # Drop the base and the adverb tail, retaining the contact.
                span = form[len(base):-len(adverb[1:])]
                if text.startswith(span, end):
                    label = f"{stem} {gender} {case} {ROLES[case]} {number}"
                    choices.append((end + len(span), len(span), label))
    # Index order first closes the shortest whole mention, then tries
    # the shortest ending. Preserve paradigm order for tied analyses.
    return sorted(choices, key=lambda step: step[:2])


def readings(word):
    for adverb, event, agreement in product(ADVERBS, VERBS, ENDINGS):
        verb = VERBS[event] + ENDINGS[agreement]
        suffix = adverb[1:] + verb
        if word.endswith(suffix) and len(word) > len(suffix):
            break
    else:
        return 0, {}
    text = word[:-len(suffix)]
    graph = [edges(text, i, adverb, agreement) for i in range(len(text))]
    counts = [1] + [0] * len(text)
    for i, steps in enumerate(graph):
        for j, _, _ in steps:
            counts[j] += counts[i]
    total = counts[-1]
    if word == LONG:
        # At each internal e, keep the base open or close it in either
        # gender. The last e must close it. Only derive the endpoints.
        if total != 2 * 3**40:
            raise ValueError(f"Long count mismatch, got {total}")
        first = ["ta masculine locative locus singular"] + ["aa masculine locative locus singular"] * 40
        last = "t" + "e" * 40 + "a neuter locative locus singular"
        paths = {0: "|".join(first), total - 1: last}
    else:
        def walk(i, labels):
            if i == len(text):
                yield "|".join(labels)
            else:
                for j, _, label in graph[i]:
                    yield from walk(j, labels + [label])

        paths = dict(enumerate(walk(0, [])))
        if len(paths) != total or len(set(paths.values())) != total:
            raise ValueError(f"Inconsistent or duplicated paths for {word!r}")
    return total, {i: (adverb, event, verb, agreement, path) for i, path in paths.items()}


def check(path):
    pending = {}
    checked = 0
    for word in (*SMALL, *REJECT, LONG):
        total, answers = readings(word)
        if (total == 0) != (word in REJECT):
            raise ValueError(f"Wrong fixture classification for {word!r}")
        checked += len(answers)
        for index, row in answers.items():
            pending[word, str(total), str(index)] = row
        pending[word, str(total), str(total)] = ("",) * 5

    with path.open(encoding="utf-8", newline="") as source:
        rows = csv.reader(source, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != ["word", "count", "index", "adverb", "event", "verb",
                                "agreement", "nouns"]:
            raise ValueError("Wrong listen header")
        for row in rows:
            key, answer = tuple(row[:3]), tuple(row[3:])
            if key not in pending:
                raise ValueError(f"Unexpected count, rank or duplicate record {key!r}")
            wanted = pending.pop(key)
            if wanted != answer:
                raise ValueError(f"{key!r} gave {answer!r}, expected {wanted!r}")
    if pending:
        raise ValueError(f"Missing {len(pending)} records, including {next(iter(pending))!r}")
    print(f"Checked all {checked - 2} readings of {len(SMALL)} lines, {len(REJECT)} rejections, "
          f"and both endpoints among {2 * 3**40:,} readings. Checked every upper boundary.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
