"""Exact controls for single-answer lookup in the pinned Aṣṭādhyāyī.

Run from the repository root with Python 3.9+. No network or random seed.
This is a finite computation separate from the Lean retrieval theorems.
"""
import csv
from collections import Counter
from itertools import product
from math import factorial, perm, prod
from pathlib import Path


def placements(groups, multiplicities):
    """Count placements of repeated labels with no repetition inside a group.

    An entry is a position. Groups partition the positions by identical
    wording. Each repeated label may occupy at most one position per group.
    Singleton labels can fill the remaining slots in any order, so their
    common factorial cancels from the ratio. Missingness can be a label.
    """
    sizes = tuple(groups)
    limits = tuple(n for n in multiplicities if n > 1)
    if sum(limits) > sum(sizes):
        raise ValueError("More copies than positions")
    total = perm(sum(sizes), sum(limits)) // prod(factorial(k) for k in limits)
    # A state counts the copies used of each repeated label. Choose a
    # subset, then inject its distinct labels into the group's slots.
    counts = Counter({(0,) * len(limits): 1})
    subsets = list(product((0, 1), repeat=len(limits)))
    for size in sizes:
        choices = [(s, perm(size, sum(s))) for s in subsets if sum(s) <= size]
        following = Counter()
        for used, count in counts.items():
            for subset, ways in choices:
                new = tuple(a + b for a, b in zip(used, subset))
                if all(a <= b for a, b in zip(new, limits)):
                    following[new] += count * ways
        counts = following
    return counts[limits], total


def load_rows():
    with Path("tools/sutras.tsv").open(encoding="utf8", newline="") as f:
        refs, words = zip(*csv.reader(f, delimiter="\t"))
    with Path("reports/inheritance.csv").open(encoding="utf8", newline="") as f:
        links = list(csv.DictReader(f))
    with Path("reports/transcription.tsv").open(encoding="utf8", newline="") as f:
        transcript = list(csv.DictReader(f, delimiter="\t"))
    rank = {r: i for i, r in enumerate(refs)}
    if (len(rank) != len(refs) or tuple(r["sutra"] for r in links) != refs
            or tuple(r["sutra"] for r in transcript) != refs):
        raise ValueError("Mismatched edition or duplicate number")
    context = []
    for i, (row, tr) in enumerate(zip(links, transcript)):
        j = max((rank[r] for r in row["carried_sources"].split()), default=None)
        if j is not None and j >= i:
            raise ValueError("Expected an earlier source")
        if (refs[j] if j is not None else "") != tr["nearest_carried"] or words[i] != tr["devanagari"]:
            raise ValueError(f"Transcription and context differ at {refs[i]}")
        context.append(None if j is None else words[j])
    return refs, words, context


def statistics():
    refs, words, source = load_rows()
    freq = Counter(words)
    repeat = [i for i, w in enumerate(words) if freq[w] > 1]
    previous = (None,) + words[:-1]
    following = words[1:] + (None,)
    keys = [
        ("Wording alone", [None] * len(words)),
        ("Chapter number", [r.split(".")[0] for r in refs]),
        ("Chapter and quarter numbers", [r.rsplit(".", 1)[0] for r in refs]),
        ("Nearest recorded source text", source),
        ("Immediately preceding text", previous),
        ("Immediately following text", following),
    ]
    scores = [(label, len(set(zip(words, extra)))) for label, extra in keys]

    def shuffle(indices):
        groups = Counter(words[i] for i in indices)
        labels = Counter(source[i] for i in indices)
        return placements(groups.values(), labels.values())

    present = [i for i in repeat if source[i] is not None]
    missing_words = [words[i] for i in repeat if source[i] is None]
    # Two absences in one group would force failure in the fixed shuffle.
    fixed_good, fixed_total = shuffle(present)
    if len(set(missing_words)) < len(missing_words):
        fixed_good = 0
    return {
        "scores": scores,
        "histogram": Counter(freq.values()),
        "source_histogram": Counter(Counter(source[i] for i in repeat).values()),
        "missing": len(repeat) - len(present),
        "repeated": len(repeat),
        "all": shuffle(repeat),
        "fixed": (fixed_good, fixed_total),
    }


def report():
    stats = statistics()
    n = stats["repeated"]
    m = stats["missing"]
    lines = [
        "# Can a fragment of text identify a citation?", "",
        "Each position in [the edition](../tools/sutras.tsv) is queried once. "
        "The answer is a single citation. Within a group with the same key, "
        "any deterministic lookup can get at most one position right. "
        "Taking the first position in each group attains the bound.", "",
        "| Extra information paired with the current wording | Distinct keys | Misses at best |",
        "|---|---:|---:|",
    ]
    total = sum(k * v for k, v in stats["histogram"].items())
    for key, hits in stats["scores"]:
        lines.append(f"| {key} | {hits:,} | {total - hits:,} |")
    lines += [
        "", "Wording includes all signs and spaces exactly as recorded. "
        "The nearest source is the latest earlier entry in the edition's "
        "carried-wording field. Immediate neighbors follow the full catalog "
        "order across section boundaries. Missing values have a distinct symbol.",
        "", "## Shuffling context while holding the sūtras fixed", "",
        f"Only the {n} occurrences of [repeated wording](repeated.md) can collide. "
        f"Their source labels include {m} absences. The table counts placements "
        "of labels that occur at least twice. Every placement has the same "
        "number of completions by singleton labels, which cancel from the ratio.",
        "", "| Uniform shuffle | Perfect placements | All placements | Perfect share |",
        "|---|---:|---:|---:|",
    ]
    for key, label in [("all", f"All {n} labels, including absence"),
                       ("fixed", f"Only the {n-m} present labels, keeping absences fixed")]:
        good, all_ways = stats[key]
        lines.append(f"| {label} | {good:,} | {all_ways:,} | {good / all_ways:.4%} |")
    lines += [
        "", "A placement is perfect if two occurrences of the same wording never "
        "receive the same label. In the second experiment the observed missing "
        "positions already have different wordings. These shuffles test how easy "
        "it is to distinguish entries. They do not model Sanskrit derivations.",
        "", "## Reproduction", "",
        "Run `python3 tools/context_controls.py` from the repository root. "
        "The [calculation](../tools/context_controls.py) rebuilds the source text "
        "from the [links](inheritance.csv), checks it against the "
        "[transcription](transcription.tsv), and counts placements with integer "
        "arithmetic. The [tests](../tools/test_context_controls.py) compare the "
        "count with exhaustive shuffles on small examples.", "",
        "Lean proves the [wording-only bound and lookup with the recorded source]"
        "(../Panini/TextLookup.lean). Python computes the other comparisons "
        "and both shuffle counts.", "",
    ]
    return "\n".join(lines)


if __name__ == "__main__":
    print(report(), end="")
