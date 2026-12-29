# Duration and vowel grades

The [Lean model](../Panini/GradeNames.lean) tests each reading on 168 pronunciations. Long ā in the first definition stays long in all four experiments. Each accepted vowel length allows three accents and two choices for nasality.

| Duration restriction | Vṛddhi | Guṇa |
|---|---:|---:|
| Both sides | 18 | 18 |
| Following group only | 18 | 30 |
| First vowel only | 30 | 30 |
| Neither side | 30 | 42 |

## The ordinary reading

Each H or L stands for one half-mātrā of high or low pitch. The base in column one omits duration. Run `lake env lean --run tools/Grades.lean a HLLL` to try a long vowel. The table gives one oral example per base and duration. A dash means the inventory excludes that duration.

| Base | HL | HLLL | HLLLLL |
|---|---|---|---|
| a | guṇa (1.1.2) | vṛddhi (1.1.1) | neither grade |
| i | neither grade | neither grade | neither grade |
| u | neither grade | neither grade | neither grade |
| ṛ | neither grade | neither grade | neither grade |
| ḷ | neither grade | — | neither grade |
| e | — | guṇa (1.1.2) | neither grade |
| o | — | guṇa (1.1.2) | neither grade |
| ai | — | vṛddhi (1.1.1) | neither grade |
| au | — | vṛddhi (1.1.1) | neither grade |
