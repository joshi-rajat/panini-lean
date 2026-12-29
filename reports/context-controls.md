# Can a fragment of text identify a citation?

Each position in [the edition](../tools/sutras.tsv) is queried once. The answer is a single citation. Within a group with the same key, any deterministic lookup can get at most one position right. Taking the first position in each group attains the bound.

| Extra information paired with the current wording | Distinct keys | Misses at best |
|---|---:|---:|
| Wording alone | 3,914 | 69 |
| Chapter number | 3,953 | 30 |
| Chapter and quarter numbers | 3,967 | 16 |
| Nearest recorded source text | 3,983 | 0 |
| Immediately preceding text | 3,983 | 0 |
| Immediately following text | 3,983 | 0 |

Wording includes all signs and spaces exactly as recorded. The nearest source is the latest earlier entry in the edition's carried-wording field. Immediate neighbors follow the full catalog order across section boundaries. Missing values have a distinct symbol.

## Shuffling context while holding the sūtras fixed

Only the 116 occurrences of [repeated wording](repeated.md) can collide. Their source labels include 5 absences. The table counts placements of labels that occur at least twice. Every placement has the same number of completions by singleton labels, which cancel from the ratio.

| Uniform shuffle | Perfect placements | All placements | Perfect share |
|---|---:|---:|---:|
| All 116 labels, including absence | 24,976,766,712,730,878,288 | 32,684,472,059,286,025,440 | 76.4178% |
| Only the 111 present labels, keeping absences fixed | 190,930,577,016 | 203,781,884,130 | 93.6936% |

A placement is perfect if two occurrences of the same wording never receive the same label. In the second experiment the observed missing positions already have different wordings. These shuffles test how easy it is to distinguish entries. They do not model Sanskrit derivations.

## Reproduction

Run `python3 tools/context_controls.py` from the repository root. The [calculation](../tools/context_controls.py) rebuilds the source text from the [links](inheritance.csv), checks it against the [transcription](transcription.tsv), and counts placements with integer arithmetic. The [tests](../tools/test_context_controls.py) compare the count with exhaustive shuffles on small examples.

Lean proves the [wording-only bound and lookup with the recorded source](../Panini/TextLookup.lean). Python computes the other comparisons and both shuffle counts.
