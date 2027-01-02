"""Test recovery of masculine nominal spans under the FordCatalog convention.

Each span contains the next initial a in its contact. After stripping the
adverb remainder, the next span therefore omits that a. The extra headword
in the negative control is synthetic, with no claim of attestation.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

from test_declension import NUMBERS, paradigm


# FordCatalog.inventory, transcribed independently of the Lean reader.
CATALOG = (
    "gocara", "saṃcara", "vaha", "vraja", "vyaja", "āpaṇa", "nigama", "kaṣa", "nikaṣa",
    "rāma", "ākara", "adhyāya", "nyāya", "udyāva", "saṃhāra", "ādhāra", "āvāya", "udaṅka",
    "udañcana", "ānāya", "ākhana", "ākhāna", "ākha", "ākhara", "ākhanika", "ākhanikavaka",
    "avatāra", "avastāra",
)
ROLES = {"nominative": "agent", "accusative": "object", "instrumental": "instrument",
         "dative": "recipient", "ablative": "source", "locative": "locus"}


def spans(words, medial):
    found = defaultdict(list)
    for head in words:
        if medial and not head.startswith("a"):
            continue
        for (stem, gender, case, number, cue), forms in paradigm(head[:-1]):
            if gender != "masculine" or case == "genitive" or cue != "atra":
                continue
            for form in forms:
                if stem != head or not form.endswith("tra") or not form.startswith(head[:-1]):
                    raise ValueError(f"Bad contact spelling {head!r} → {form!r}")
                text = form[int(medial):-3]
                found[text].append((head, number, ROLES[case]))
    return found


def check_spans(table, medial, initials):
    widths = {n: Counter() for n in NUMBERS}
    for text, labels in table.items():
        # Equal spans must agree on the lexical cut and the number.
        cuts = {(head, number) for head, number, _ in labels}
        if len(cuts) != 1 or len(labels) != len(set(labels)):
            raise ValueError(f"Conflicting or repeated labels for {text!r}: {labels}")
        head, number = cuts.pop()
        ending = text[len(head) - 1 - int(medial):]
        for verb in NUMBERS:
            roles = {r for _, _, r in labels if r != "agent" or number == verb}
            widths[verb][len(roles)] += 1
            shared = {"ābhyāma": {"instrument", "recipient", "source"},
                      "ebhyo": {"recipient", "source"},
                      "āva": {"agent", "object"} if verb == "dual" else {"object"}}
            if ending in shared:
                if roles != shared[ending]:
                    raise ValueError(f"Wrong roles for {text!r} with {verb} agreement: {roles}")
            elif len(roles) != 1 - int(ending in ("o", "āya", "āa") and number != verb):
                raise ValueError(f"Unexpected role ambiguity for {text!r} under {verb}")

    # Histograms per headword, including width zero for failed agreement.
    per_head = {"singular": (2, 12, 1, 1), "dual": (3, 10, 2, 1), "plural": (1, 13, 1, 1)}
    heads = 3 if medial else 28
    for verb, counts in per_head.items():
        if widths[verb] != {i: heads * n for i, n in enumerate(counts)}:
            raise ValueError(f"Wrong width distribution for {verb}: {widths[verb]}")

    # A proper prefix sorts before its extension. At end of input the
    # longer span cannot fit. Otherwise the residual must start a new span.
    prefixes = 0
    for short, long in combinations(sorted(table), 2):
        if long.startswith(short):
            prefixes += 1
            if long[len(short)] in initials:
                raise ValueError(f"Possible false cut after {short!r} in {long!r}")
    return prefixes


def pairs(text, words):
    """All two-mention cuts with a singular agent and an object, in either order."""
    first, later = spans(words, False), spans(words, True)
    for i in range(1, len(text)):
        for x, y in product(first.get(text[:i], ()), later.get(text[i:], ())):
            if {x[2], y[2]} == {"agent", "object"} and all(
                    number == "singular" for _, number, role in (x, y) if role == "agent"):
                yield text[:i] + "|" + text[i:], x, y


def main():
    first, later = spans(CATALOG, False), spans(CATALOG, True)
    initials = {s[0] for s in later}
    if len(set(CATALOG)) != 28 or (len(first), len(later)) != (448, 48) or initials != {"d", "v"}:
        raise ValueError("Unexpected vocabulary, span count or medial onset")
    prefixes = check_spans(first, False, initials) + check_spans(later, True, initials)

    # Keep the same adverb and verb across both cuts. The new m onset
    # lets the object finish two characters earlier in the second reading.
    word = "ākhānamadhyāyotrapaśyati"
    text = word.removesuffix("trapaśyati")
    old = ("ākhānama|dhyāyo", ("ākhāna", "singular", "object"), ("adhyāya", "singular", "agent"))
    new = ("ākhāna|madhyāyo", ("ākha", "plural", "object"), ("amadhyāya", "singular", "agent"))
    if list(pairs(text, CATALOG)) != [old] or list(pairs(text, CATALOG + ("amadhyāya",))) != [new, old]:
        raise ValueError("The added headword must introduce exactly one competing boundary")
    print(f"Checked {len(first)} initial and {len(later)} medial spans, {prefixes} strict prefixes "
          "and role widths under all three verb numbers.")
    print(f"Adding synthetic amadhyāya gives {word} two cuts, {old[0]} and {new[0]}.")


if __name__ == "__main__":
    main()
