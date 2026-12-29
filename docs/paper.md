# How much context identifies a sūtra?

*Citation lookup and local proofs in Pāṇini’s Aṣṭādhyāyī*

[joshi-rajat/panini-lean](https://github.com/joshi-rajat/panini-lean) · Research note · 29 December 2026

**Abstract.** Can a reader recover a sūtra number from its wording? In one edition of Pāṇini’s grammar, a program returning a single citation per text can identify at most 3,914 of 3,983 entries. We prove this bound in Lean 4. Adding the wording of the nearest source listed by the editors, or a mark for its absence, identifies all 3,983 entries. So does adding the next sūtra instead. Even after shuffling the source labels among entries with repeated wording, 76.42% of assignments still succeed. We use this distinction between locating a rule and interpreting it to state exactly what our 3,983 local proofs establish.

## 1. One phrase, eleven locations

The phrase *bahulaṃ chandasi* occurs eleven times. At [7.3.97](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.97.htm) the Kāśikā discusses whether a long *ī* appears before an ending. At [7.4.78](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.78.htm) the issue is a short *i* in the repeated part of a verb. In both places the phrase points to variation in Vedic usage. A reader looking for the second rule cannot select it from the phrase alone.

We use the [Ashtadhyayi.com data](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt) at revision `1ad4bfd`. A citation such as 7.3.97 gives the chapter, quarter and rule number. We compare the literal Devanagari strings in the text field, retaining spaces and punctuation. Roman spellings here are for readability.

### Table 1. How often does each wording occur?

| Occurrences per wording | 1 | 2 | 3 | 4 | 7 | 11 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Distinct wordings | 3,867 | 38 | 6 | 1 | 1 | 1 | 3,914 |
| Numbered entries | 3,867 | 76 | 18 | 4 | 7 | 11 | 3,983 |

**Proposition 1.** Query each entry once. A deterministic function of the wording alone, returning one number or abstaining, makes at least 69 errors when abstentions count as misses. This bound is sharp.

**Proof.** Entries with the same wording receive the same answer. At most one occurrence in each group can receive its own number. Choosing the first occurrence in every group attains 3,914 correct answers, leaving 3,983 − 3,914 = 69 misses. The 47 repeated wordings account for 116 entries. This bound leaves open searches that return a list of candidates.

**A second bound.** Suppose we can append a tag to each occurrence and reuse tags across different wordings. Eleven distinct tag values are necessary for *bahulaṃ chandasi*. Eleven suffice for the entire edition by numbering occurrences within each group.

**Evidence.** [All repeated texts](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/reports/repeated.md) · [Lean proofs of the inventory and tag bound](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/Panini/Identification.lean) · [Proof of Proposition 1](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/Panini/TextLookup.lean#L36-L75)

<!-- page -->

## 2. Does inherited wording explain the result?

A sūtra can leave words understood from earlier rules (*anuvṛtti*). We select the last of the [recorded sources](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/reports/inheritance.csv) in catalog order. For the two occurrences of *bahulaṃ chandasi* above, the sources are 7.3.96 and 7.4.76 respectively. We give the program the full text of the source, or a special symbol if there is none. It sees no rule numbers.

**Proposition 2.** For every valid citation, the current wording and this source label retrieve the same proof as lookup by number. Lean checks that no two entries share this pair, then proves that the returned entry carries the matching local theorem.

### Table 2. Best single answer per key, with one query per entry

| Information added to the wording | Correct | Missed |
|---|---:|---:|
| None | 3,914 | 69 |
| Chapter number | 3,953 | 30 |
| Chapter and quarter numbers | 3,967 | 16 |
| Nearest recorded source text | 3,983 | 0 |
| Immediately preceding text | 3,983 | 0 |
| Immediately following text | 3,983 | 0 |

The last two rows use adjacent entries in the whole book, with a boundary symbol where needed. Even a later neighbor, which cannot be the earlier source, separates every pair. We therefore asked how often arbitrary assignments of the observed source labels would do the same.

### An exact shuffle test

Only the 116 positions in repeated groups can collide. Hold those positions and their sūtra texts fixed. Shuffle their source labels uniformly. Of the 109 different labels, 105 occur once, three occur twice and the absence symbol occurs five times.

Write *m* for the size of a group of identical sūtras. For each group, choose any subset of the four recurring labels. If the subset has size *k* ≤ *m*, it can occupy *m*! / (*m* − *k*)! distinct slots. Multiply these counts across groups and sum over choices that use the four labels 5, 2, 2 and 2 times. This counts every successful placement once. There are 116! / (105! × 5! × (2!)³) unrestricted placements. The 105 singleton labels fill the remaining slots in 105! ways in every case, so that factor cancels.

**Result.** The share of successful placements is **76.42%** (24,976,766,712,730,878,288 out of 32,684,472,059,286,025,440). Holding the five absences fixed and shuffling the other 111 labels raises the share to **93.69%**. Perfect identification is common even after the links are scrambled. It gives little evidence by itself for a grammatical explanation of the links.

**Evidence.** [Lean retrieval proof](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/Panini/TextLookup.lean#L77-L90) · [Python counts](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/reports/context-controls.md) · [Independent inclusion-exclusion check](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/tools/test_context_controls.py)

<!-- page -->

## 3. What does the retrieved proof establish?

For each citation we specify a question, an executable test and a logical condition for the answers that a chosen reading permits. A question can include a proposed output. For [1.1.7](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/Panini/Certified/Opening.lean), for example, the test asks whether a whole sequence forms a consonant cluster. It accepts *kr* and rejects both *k* and *kar*. The proof covers every sequence in the model.

> For every query, the test accepts if and only if the stated condition holds. At least one query passes and at least one fails.

The [Lean index](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/reports/CertifiedIndex.lean#L7500-L7541) checks that each valid number occurs exactly once with a proof of this form. The [proof obligation](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/Panini/RuleExact.lean#L13-L17) allows programs and specifications to share definitions. A mistaken interpretation can therefore pass. Separate AI agents wrote and reviewed the formalizations. Independent validation by Sanskrit specialists remains open.

### A prediction that changes with the reading

Under [3.3.120](https://avg-sanskrit.org/sutras/3-3-120.html), does the suffix *ghañ* apply to a river crossing described without giving it an established name? The strict formulation requires a name. The Kāśikā discusses *avatāro nadyāḥ* outside that restriction. We compare the strict program with one that adds this example. Both columns refer only to the contribution of 3.3.120.

### Table 3. Masculine place expressions formed from ava + tṝ

| Use | Names only | With river example |
|---|---:|---:|
| Established name, either place | Yes | Yes |
| Description of a river crossing | No | Yes |
| Description of another place | No | No |

The [comparison theorem](https://github.com/joshi-rajat/panini-lean/blob/a28290e764d83911715f4db825744a09d3221b88/Panini/ReadingContrast.lean#L54-L85) covers every input in the shared model. They disagree exactly when *ava* + *tṝ* forms a masculine expression for a place and the expression describes a river crossing without naming it. Changing any one of these conditions restores agreement. The theorem leaves open which other exceptions a commentator would admit.

### Relation to earlier work

[Petersen and Soubusta (2013)](https://user.phil-fak.uni-duesseldorf.de/~petersen/paper/2013Sanskrit.pdf) model links in a digital edition. [Prasad (2024)](https://aclanthology.org/2024.iscls-1.7/) generates Sanskrit derivations. [Māheśvara](https://github.com/akulasairohit/mahesvara/blob/854e91dd0f3de9b13b9886802ca44ad27b7e4d37/PROJECT_SUMMARY.md) indexes 3,983 entries and proves [rule-graph properties](https://github.com/akulasairohit/mahesvara/blob/854e91dd0f3de9b13b9886802ca44ad27b7e4d37/lean/PaniniProofs/RuleGraph.lean#L33-L50) in Lean. We attach a local proof to each numbered entry, prove bounds on lookup, and isolate the exact disagreement between two readings of 3.3.120. A proof of complete derivations across the grammar would also need to justify input analyses, rule priority and termination.

**Reproduction.** [Source revision `a28290e`](https://github.com/joshi-rajat/panini-lean/tree/a28290e764d83911715f4db825744a09d3221b88) · Lean 4.19.0 · Python 3.9 or later · Run `./verify.sh`.
