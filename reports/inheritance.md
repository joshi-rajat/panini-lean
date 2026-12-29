# How far back do the recorded sources lead?

**The longest chain visits 22 sūtras in 21 steps.** A chain starts at a sūtra and follows one recorded pointer to an earlier source at a time. The only starts that reach this length are **6.4.117, 6.4.118 and 7.3.115**.

For example, 4.2.112 points back to 4.2.111 for the lineage condition and to 4.2.110 for the affix. The [row table](inheritance.csv) lets you follow such links for every sūtra.

## What the theorem covers

The input is the two numerical source fields in the [chosen edition](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt). The field `an` points to material carried over from earlier rules. The field `ad` records the scope of headings. The table preserves repeated pointers. For the chain calculation we count each distinct earlier source once. A heading may identify itself, which contributes no step.

| Count from the exported data | Total |
|---|---:|
| Numbered rows | 3,983 |
| Carried source entries | 9,266 |
| Scope source entries | 14,323 |
| Self entries | 73 |
| Rows with a self entry | 71 |
| Distinct strict ordered links | 20,890 |
| Rows with no earlier source | 71 |

[Scope.lean](../Panini/Scope.lean) proves the recurrence for an arbitrary table satisfying the local checks. [ScopeAudit.lean](../Panini/ScopeAudit.lean) checks the rank at every row of [the numerical input](../Panini/ScopeData.lean). [Inheritance.lean](../Panini/Inheritance.lean) proves the maximum and the complete list of starting references. The descriptive counts above come from the export. The proof concerns the graph supplied by this edition. A chain may switch which words it follows. It gives no bound on the number of grammatical operations in a derivation or the distance a single word travels.

## One longest chain from each start

Equal-length continuations can tie. This table chooses the lowest ordinal in a tie.

### 6.4.117

6.4.117 → 6.4.116 → 6.4.115 → 6.4.114 → 6.4.113 → 6.4.112 → 6.4.111 → 6.4.110 → 6.4.108 → 6.4.107 → 6.4.106 → 6.4.105 → 6.4.104 → 6.4.98 → 6.4.89 → 6.4.77 → 6.4.22 → 6.4.1 → 6.3.139 → 6.3.114 → 6.3.111 → 6.3.1

### 6.4.118

6.4.118 → 6.4.116 → 6.4.115 → 6.4.114 → 6.4.113 → 6.4.112 → 6.4.111 → 6.4.110 → 6.4.108 → 6.4.107 → 6.4.106 → 6.4.105 → 6.4.104 → 6.4.98 → 6.4.89 → 6.4.77 → 6.4.22 → 6.4.1 → 6.3.139 → 6.3.114 → 6.3.111 → 6.3.1

### 7.3.115

7.3.115 → 7.3.114 → 7.3.113 → 7.3.111 → 7.3.108 → 7.3.106 → 7.3.105 → 7.3.104 → 7.3.103 → 7.3.102 → 7.3.101 → 7.3.87 → 7.3.86 → 7.3.84 → 7.3.82 → 7.3.75 → 7.3.74 → 6.4.1 → 6.3.139 → 6.3.114 → 6.3.111 → 6.3.1

## Depth distribution

| Maximum steps | Sūtras |
|---:|---:|
| 0 | 71 |
| 1 | 170 |
| 2 | 277 |
| 3 | 279 |
| 4 | 161 |
| 5 | 167 |
| 6 | 284 |
| 7 | 321 |
| 8 | 295 |
| 9 | 299 |
| 10 | 336 |
| 11 | 442 |
| 12 | 375 |
| 13 | 233 |
| 14 | 162 |
| 15 | 51 |
| 16 | 22 |
| 17 | 17 |
| 18 | 12 |
| 19 | 4 |
| 20 | 2 |
| 21 | 3 |

## Reproduction

Run `./verify.sh`. It exports the table from Lean and compares every rank to an independent calculation. To compare directly to the source, download the pinned file linked above and run `python3 tools/scope_data.py --source /path/to/data.txt` after verification. The script checks its SHA-256 and reconstructs all numerical rows. The verification script performs this comparison automatically if the file is present as `.tools/panini-3983.json`.
