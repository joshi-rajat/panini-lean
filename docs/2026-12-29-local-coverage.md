# A local proof for every sūtra in the working edition

**29 December 2026** · **3,983 of 3,983** · **8 chapters** · **32 sections**

The [previous checkpoint](2026-12-29-nine-tenths.md) had 3,947
approved local readings. All 36 remaining numbers now have one as
well. Of these, 27 already had additional checks and nine had only a
first pass. The [register](../reports/certificates.csv) now has 3,983
distinct passing certificate names and no pending or held entries.

**What is complete?** For each number there is an executable local
test and a proof that it accepts exactly what the stated reading
permits, given its inputs. The review of the reading was performed
by a separate AI agent. An error shared by the test and its
specification can survive the proof. Verification of one grammar
combining all the readings, and independent validation by Sanskrit
specialists, remain open.

## Coverage by chapter

| Chapter | Previous | Added | Reviewed now | In the edition |
|---:|---:|---:|---:|---:|
| 1 | 351 | 0 | 351 | 351 |
| 2 | 268 | 0 | 268 | 268 |
| 3 | 611 | 20 | 631 | 631 |
| 4 | 633 | 2 | 635 | 635 |
| 5 | 552 | 3 | 555 | 555 |
| 6 | 732 | 4 | 736 | 736 |
| 7 | 431 | 7 | 438 | 438 |
| 8 | 369 | 0 | 369 | 369 |
| **All** | **3,947** | **36** | **3,983** | **3,983** |

The [Lean index](../reports/CertifiedIndex.lean) checks distinctness,
the empty list of missing numbers and an entry for every valid number.
The theorems `lookupExact` and `lookupByWording` connect an actual
lookup to the corresponding program, specification and proof.
`bestTextOnly` proves that a single answer based on the literal text
alone must miss at least 69 entries and that the bound is attainable.

## Which readings changed during review?

The first two cases below had been held at the previous checkpoint.
The next three were held during this round. All five revisions
required another review of their entire source modules.

| Rule | Problem | What the revised test checks |
|---|---|---|
| [5.3.14](../Panini/Certified/Diminutives.lean) | The standing examples did not settle how to admit other pronouns. | Keep the attested *tad* paradigm. For further hosts, match the stem, case, accompanying honorific, register and normalized adverb against an independent citation. |
| [6.1.35](../Panini/Certified/RootReplacements.lean) | An unconstrained later operation could hide the difference between the two candidate spellings. | Keep the surrounding material fixed and compare the entire word. Missing or conflicting evidence is inconclusive. |
| [3.2.101](../Panini/Certified/VerbalAttestations.lean) | Checking the first preverb in a sequence could give credit twice for 3.2.100. | Compare *pra-anu-jan* with *anu-pra-jan* and check the preverb next to *jan*. |
| [6.1.34](../Panini/Certified/VedicLoss.lean) | Always starting with *hve* missed a change required before some suffixes. | Use 6.1.45 to distinguish *hve* and *hvā*. The route to *huve* needs *huā* at the intermediate step even if the final spelling masks the difference. |
| [7.1.39](../Panini/Certified/EndingUsage.lean) | A shared spelling such as *devau* could be mistaken for evidence that one case ending replaced another. | Require a different technical ending and contrast against every supplied ordinary source form. Keep both supported analyses of *dakṣiṇāyāḥ*. |

Some Vedic rules concern patterns found in particular passages.
For those readings, the proof checks which possibilities the
supplied evidence supports. It assumes a correct analysis and
alignment of those passages. See the [interpretation guide](interpretations.md)
and [method](certification.md) for the consequences.

## The last 36 numbers

| Source | Sūtras added to the count | Number |
|---|---|---:|
| [VedicAlternation](../Panini/Certified/VedicAlternation.lean) | 3.1.34, 3.1.85, 3.4.117 | 3 |
| [VedicGerundives](../Panini/Certified/VedicGerundives.lean) | 3.1.42, 3.1.123 | 2 |
| [AffixCompetition](../Panini/Certified/AffixCompetition.lean) | 3.1.94, 3.2.188 | 2 |
| [VerbalAttestations](../Panini/Certified/VerbalAttestations.lean) | 3.2.75, 3.2.81, 3.2.88, 3.2.101, 3.2.178 | 5 |
| [UnadiUsage](../Panini/Certified/UnadiUsage.lean) | 3.3.1, 3.3.2, 3.3.3 | 3 |
| [NominalUsage](../Panini/Certified/NominalUsage.lean) | 3.3.104, 3.3.108, 3.3.113, 3.3.118, 3.3.130 | 5 |
| [RegionalUsage](../Panini/Certified/RegionalUsage.lean) | 4.1.160, 4.3.99, 5.2.122 | 3 |
| [Diminutives](../Panini/Certified/Diminutives.lean) | 5.3.14 | 1 |
| [FinalMembers](../Panini/Certified/FinalMembers.lean) | 5.4.128 | 1 |
| [VedicLoss](../Panini/Certified/VedicLoss.lean) | 6.1.34, 6.1.70, 6.1.133 | 3 |
| [RootReplacements](../Panini/Certified/RootReplacements.lean) | 6.1.35 | 1 |
| [EndingUsage](../Panini/Certified/EndingUsage.lean) | 7.1.8, 7.1.10, 7.1.39, 7.1.103 | 4 |
| [VelarClass](../Panini/Certified/VelarClass.lean) | 7.3.53, 7.3.97, 7.4.78 | 3 |

## Reproducing the result

Run [verify.sh](../verify.sh) with Lean 4.19.0. The audit checked 710
project modules, including 157 [reviewed modules](../tools/reviewers.csv).
The theorem dependency check admitted only Lean's standard
`propext`, `Classical.choice` and `Quot.sound`. The 32 automated
tests passed. The [reader](../reports/explorer.html) locates all 10,588
indexed theorem declarations. This total includes first passes,
certificates and additional results, including the new
[comparison at 3.3.120](../Panini/ReadingContrast.lean).

The previous 10,553 indexed theorem names are all still linked to the
same numbers. The 3,947 prior approvals retain their theorem names,
input descriptions, sources and readings. Fresh reviews of the two
previously held modules also refreshed the written explanations for
41 earlier approvals. The offline reader passed 131 checks at each of
two window sizes, including links to all 36 new readings and both
programs' answers for the four displayed cases of 3.3.120.

We ran the verification again in a separate directory, starting with
an empty reports folder and the build cache of an earlier 694-module
copy. The second run rebuilt the changed sources, repeated the audit
and generated all 22 reports. Each matched the first run byte for byte,
including the Lean index and offline reader.

See [the research comparison](research-contribution.md) for the
scope of the contribution and the remaining questions.
