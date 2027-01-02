"""Regenerate nominal spans, then count paths from left to right.

The spelling generator in test_declension starts with pre-contact
inflections. Try every possible base, without using the cut widths or
any of the nominal analyses exported by Lean. An optional second TSV
checks role constraints and supplied vocabularies.
"""

import csv
from itertools import product
from pathlib import Path
import sys

from test_declension import ADVERBS, ALPHABET, paradigm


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
HEADER = ["word", "count", "index", "adverb", "event", "verb", "agreement", "nouns"]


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


def count_paths(graph):
    counts = [1] + [0] * len(graph)
    for i, steps in enumerate(graph):
        for j, _, _ in steps:
            counts[j] += counts[i]
    return counts[-1]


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
    total = count_paths(graph)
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


def compare(path, header, pending):
    width = len(header) - 5
    with path.open(encoding="utf-8", newline="") as source:
        rows = csv.reader(source, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != header:
            raise ValueError(f"Wrong listen header in {path}")
        for row in rows:
            key, answer = tuple(row[:width]), tuple(row[width:])
            if key not in pending:
                raise ValueError(f"Unexpected count, rank or duplicate record {key!r}")
            wanted = pending.pop(key)
            if wanted != answer:
                raise ValueError(f"{key!r} gave {answer!r}, expected {wanted!r}")
    if pending:
        raise ValueError(f"Missing {len(pending)} records, including {next(iter(pending))!r}")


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

    compare(path, HEADER, pending)
    print(f"Checked all {checked - 2} readings of {len(SMALL)} lines, {len(REJECT)} rejections, "
          f"and both endpoints among {2 * 3**40:,} readings. Checked every upper boundary.")


def queries():
    pair = ("rāma:m", "aśva:m")
    word = "rāmośvamatrapaśyati"
    for plan in ("--book", "--core", "--pair"):
        yield plan, "rāmāvaśvāvatrapaśyataḥ", pair
        yield plan, "rāmośvamambareṇātrapaśyati", pair + ("ambara:n",)
        yield plan, "rāmośvamaśvetrapaśyati", pair
    for entries in (pair, pair * 2, pair + ("aśva:n",), ("rāma:m", "śva:m"), ("rāma:n", "aśva:m")):
        yield "--pair", word, entries
    yield "--pair", "rāmamaśvotrapaśyati", pair
    yield "--core", "rāmośvamaśvotrapaśyati", pair
    yield "--core", "rāmośvamaśvamatrapaśyati", pair
    yield "--book", "devebhyotrapaśyati", ("deva:m", "deva:n", "devebhya:m", "deva:m")
    yield "--book", "mitreatrapaśyati", ("mitra:n",)
    yield "--book", "mitreatrapaśyati", ("mitra:m",)
    yield "--book", "devānamarānatrapaśyati", ("deva:m", "amara:m")
    yield "--book", "teeetrapaśyati", ("ta:m", "aa:n", "tea:n")
    for bad in ((), ("rāma",), ("rāma:f",), ("rāma:m:n",), ("a:m",), ("rāmā:m",),
                ("ra\u0304ma:m",), pair + ("a?śva:n",)):
        yield "--book", word, bad
    for head in ("ta", "tea"):
        yield "--book", LONG, (head + ":m", head + ":n", "aa:m", "aa:n")


def vocabulary(raw):
    entries = set()
    for value in raw:
        stem, _, g = value.partition(":")
        if g not in ("m", "n") or len(stem) < 2 or not stem.endswith("a") or not ALPHABET.issuperset(stem):
            return set()
        entries.add((stem, "masculine" if g == "m" else "neuter"))
    return entries


def allowed(nouns, plan, book):
    roles = []
    for item in nouns.split("|"):
        stem, gender, _, role, _ = item.split()
        if (stem, gender) not in book:
            return False
        roles.append(role)
    if plan == "--book":
        return True
    if plan == "--pair":
        return sorted(roles) == ["agent", "object"]
    return roles.count("agent") == roles.count("object") == 1


def restricted_long(book):
    text = "t" + "e" * 41
    graph = [[step for step in edges(text, i, "atra", "singular")
              if allowed(step[2], "--book", book)] for i in range(len(text))]
    count = count_paths(graph)
    # These two vocabularies each force a unique segmentation. Each
    # nominal independently contributes one gender bit in rank order.
    first = "ta" if ("ta", "masculine") in book else "tea"
    stems = [first] + ["aa"] * (len(text) - len(first))
    if count != 2 ** len(stems):
        raise ValueError(f"Unexpected number of gender assignments for {book!r}")
    answers = {}
    for index in (0, count // 2, count - 1):
        bits = format(index, f"0{len(stems)}b")
        nouns = [f"{s} {'masculine' if b == '0' else 'neuter'} locative locus singular"
                 for s, b in zip(stems, bits)]
        answers[index] = ("atra", "see", "paśyati", "singular", "|".join(nouns))
    return count, answers


def check_books(path):
    pending = {}
    checked = empty = invalid = 0
    for plan, word, raw in queries():
        before, full = readings(word)
        key = (plan, "|".join(raw), str(before), word)
        book = vocabulary(raw)
        if not book:
            pending[key + ("invalid", "")] = ("",) * 5
            invalid += 1
            continue
        if word == LONG:
            count, answers = restricted_long(book)
        else:
            answers = dict(enumerate(r for r in full.values() if allowed(r[-1], plan, book)))
            count = len(answers)
            checked += count
            empty += count == 0
        for i, row in answers.items():
            pending[key + (str(count), str(i))] = row
        pending[key + (str(count), str(count))] = ("",) * 5
    compare(path, ["plan", "book", "before"] + HEADER, pending)
    print(f"Checked {checked} filtered readings, {empty} empty results, {invalid} invalid vocabularies, "
          "and first, middle and last ranks for both 2^41 and 2^40 readings.")


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("Supply the --check-all TSV and optionally the --check-books TSV.")
    check(Path(sys.argv[1]))
    if len(sys.argv) == 3:
        check_books(Path(sys.argv[2]))
