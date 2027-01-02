"""Check the Lean export using pre-contact inflections and written sandhi.

For each observation try *all* nonempty base prefixes, including bases
outside the test grid. No cut lengths or joined endings are read from Lean.
"""

import csv
from itertools import product
from pathlib import Path
import sys


BASES = ("dev", "phal", "rām", "rath", "kṛp", "kṛṣṇ", "ṣ", "ṝṃ", "k", "ebhy",
         "devebhy", "rāmebhy")
EXTRA = ("śubhetra", "putrebhyodhunā", "aābhyāmatra")
REJECT = ("", "etra", "eatra", "otra", "phale atra", "phaletri", "phal?etra", "Phaletra",
          "devo'tra", "devo’tra", "rāmenādhunā", "phalāṇiatra", "devātatra", "devānnatra",
          "devaṃatra", "rāmaḥatra", "phaleātra", "ra\u0304metra")
BAD_BASES = ("", "de?", "ra\u0304m")
ALPHABET = frozenset("aāiīuūṛṝḷeokgṅcjñṭḍṇtdnpbmyrlvśṣshṃ")
ADVERBS = ("atra", "adhunā")
NUMBERS = ("singular", "dual", "plural")

# Suffixes before contact, ordered by number. Final s and t are still present.
OBLIQUE = {
    "instrumental": ("ena", "ābhyām", "ais"),
    "dative": ("āya", "ābhyām", "ebhyas"),
    "ablative": ("āt", "ābhyām", "ebhyas"),
    "genitive": ("asya", "ayos", "ānām"),
    "locative": ("e", "ayos", "eṣu"),
}
ENDINGS = {
    "masculine": {"nominative": ("as", "au", "ās"), "accusative": ("am", "au", "ān"), **OBLIQUE},
    "neuter": {"nominative": ("am", "e", "āni"), "accusative": ("am", "e", "āni"), **OBLIQUE},
}


def retroflex(base):
    for char in reversed(base):
        if char in "rṣṛṝ":
            return True
        if char not in "aāiīuūḷeohyvkgṅpbmṃ":
            break
    return False


def join(ending, dual, adverb):
    """Return the alternatives from the end of the stem body onward."""
    if ending.endswith("as"):
        return (ending[:-2] + "o" + adverb[1:],)
    if ending.endswith("ās"):
        return (ending[:-1] + "y" + adverb, ending[:-1] + adverb)
    if ending.endswith("au"):
        return (ending[:-2] + "āv" + adverb,)
    if ending == "e" and not dual:
        return (ending + adverb[1:],)
    last = ending[-1]
    if last == "a":
        return (ending[:-1] + "ā" + adverb[1:],)
    if last in "iu":
        glide = {"i": "y", "u": "v"}[last]
        return (ending[:-1] + glide + adverb, ending + adverb)
    final = {"e": "e", "m": "m", "n": "n", "s": "r", "t": "d"}[last]
    return (ending[:-1] + final + adverb,)


def paradigm(base):
    if not base or not ALPHABET.issuperset(base):
        return
    change = retroflex(base)
    for (gender, cases), adverb in product(ENDINGS.items(), ADVERBS):
        for case, endings in cases.items():
            for number, ending in zip(NUMBERS, endings):
                if change:  # Word-final n stays dental.
                    ending = ending[:-1].replace("n", "ṇ") + ending[-1]
                forms = tuple(base + s for s in join(ending, number == "dual", adverb))
                yield (base + "a", gender, case, number, adverb), forms


def inverse(word):
    for cut in range(1, len(word)):
        for reading, forms in paradigm(word[:cut]):
            if word in forms:
                yield reading, forms


def expected():
    rows = {}
    words = set(EXTRA)
    for base in BASES:
        for reading, forms in paradigm(base):
            rows[("forward", "", *reading)] = forms
            words.update(forms)
    for base in BAD_BASES:
        rows["forward", "", base + "a", "masculine", "nominative", "singular", "atra"] = ()
    if words.intersection(REJECT):
        raise ValueError("Contradictory positive and negative probes")
    for word in words.union(REJECT):
        answers = list(inverse(word))
        if bool(answers) != (word in words):
            raise ValueError(f"Unexpected fixture result for {word!r}")
        if not answers:
            rows["reject", word, "", "", "", "", ""] = ()
        for reading, forms in answers:
            rows[("read", word, *reading)] = forms
    return rows


def check(path):
    pending = expected()
    forward = alternatives = readings = 0
    headwords = {}
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(reader, None) != ["kind", "word", "headword", "gender", "case", "number",
                                  "adverb", "forms"]:
            raise ValueError("Wrong declension header")
        for line, row in enumerate(reader, 2):
            key = tuple(row[:-1])
            if key not in pending:
                raise ValueError(f"Line {line} has an unexpected or repeated key {key!r}")
            wanted = pending.pop(key)
            actual = tuple(row[-1].split("|")) if row[-1] else ()
            if len(set(actual)) != len(actual) or actual != wanted:
                raise ValueError(f"Line {line} {key!r} gave {actual!r}, expected {wanted!r}")
            if key[0] == "forward" and actual:
                forward += 1
                alternatives += len(actual) - 1
            if key[0] == "read":
                readings += 1
                headwords.setdefault(key[1], set()).add(key[2])
    if pending:
        raise ValueError(f"Missing {len(pending)} records, including {next(iter(pending))!r}")
    collisions = sum(len(h) > 1 for h in headwords.values())
    print(f"Checked {forward} forward requests with {alternatives} second spellings, "
          f"{readings} readings of {len(headwords)} strings ({collisions} with multiple headwords), "
          f"and {len(BAD_BASES)} rejected bases and {len(REJECT)} rejected strings.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
