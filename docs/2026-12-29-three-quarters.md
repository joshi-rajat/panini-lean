# Pāṇini in Lean · 29 December 2026

## More than three out of four rules have a certified local reading

Lean checked **3,224 of the 3,983 sūtras (80.94%)** against
a precise interpretation of each rule. This adds **1,210** to the
[previous 2,014](2026-12-29.md). Each of those earlier proofs is still
present. The percentage counts sūtra numbers. It says little about how
much effort remains to connect the rules into a complete grammar.

For example, in the reading of [7.4.41](../Panini/Certified/EchoVowels.lean),
the root *śā* can keep its long *ā* or change it to *i* before a particular
kind of suffix. In the context of a vow, that choice disappears and *i*
is required. Try looking up **7.4.41** in the [offline reader](../reports/explorer.html).
Its proof compares the computer's answers with the alternatives allowed
by the interpretation, for every input in its domain.

## How the count works

The [Lean index](../reports/CertifiedIndex.lean) associates each
approved proof with a number from our edition and checks that all the
numbers are distinct. The theorem `atLeastThreeQuarters` proves that
four times the number of entries is at least three times the total
number of sūtras. That takes **2,988** entries. A second proof of a
sūtra would add nothing to this total.

| Chapter | Sūtras | Earlier local proofs | New local proofs | Now certified locally | More checks, still partial | First pass only |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 351 | 351 | 0 | 351 | 0 | 0 |
| 2 | 268 | 261 | 0 | 261 | 7 | 0 |
| 3 | 631 | 246 | 278 | 524 | 107 | 0 |
| 4 | 635 | 286 | 290 | 576 | 59 | 0 |
| 5 | 555 | 379 | 123 | 502 | 16 | 37 |
| 6 | 736 | 115 | 304 | 419 | 89 | 228 |
| 7 | 438 | 193 | 116 | 309 | 49 | 80 |
| 8 | 369 | 183 | 99 | 282 | 26 | 61 |
| **All** | **3,983** | **2,014** | **1,210** | **3,224** | **353** | **406** |

A first pass might prove a property of one example. An additional study
can check more cases while leaving part of the rule open. Of the newly
certified numbers, **772** already had additional studies
and **438** had just a first pass. The last three columns
account for every number exactly once.

## Where review changed an answer

A second AI agent read the Sanskrit sources and checked each proposed
interpretation against the code. Review initially flagged **25**
of the new entries. The authors revised the affected rules and the
reviewers checked the revisions again.

* **[6.3.56](../Panini/Certified/WordJoins.lean)** concerns compounds
  beginning with *pāda*. One earlier rule needs the meaning “foot.”
  The first version carried that restriction too far. The corrected
  reading allows *pāda* or *pad* before *ghoṣa*, *miśra* and *śabda*
  even when *pāda* means a quarter.
* **[7.3.47](../Panini/Certified/VrddhiBases.lean)** allows a choice of
  *a* or *i*. The first version assumed that the vowel before *k* always
  came from a shortened feminine ending. On *eṣā* and *dvā* it comes
  from the suffix *akac*. The proof now distinguishes both sources.
* **[7.4.43–44](../Panini/Certified/EchoVowels.lean)** can change the
  root meaning “abandon” to *hi* before the suffix *ktvā*. The first
  version also changed an intensive form whose suffix had disappeared.
  The [Nyāsa](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.4.43.htm)
  gives *jāhātvā* as a counterexample. The proof `intensiveHa`
  now excludes that change in both registers.

The following new numbers went through revision and a second check.

3.1.118, 3.2.5–7, 3.2.11, 3.2.31, 3.2.50, 3.3.37, 4.1.138, 4.1.149, 4.1.157, 4.3.102–106, 4.3.108–109, 5.1.28, 5.2.9, 5.2.23, 6.3.56, 7.3.47, 7.4.43–44.

**[5.3.14](../Panini/Certified/Diminutives.lean)** still awaits evidence
about attested usage. It remains in the partial column even though its
Lean statement compiles. See the [review register](../reports/certificates.md)
for each source, assumption and verdict.

## New local proofs by source file

The [verification script](../verify.sh) checked 655 modules and 26 tests.
The [reader](../reports/explorer.html) links 9,829 different indexed
theorems to their source. The totals below count only new certified
sūtra numbers.

| Lean file | Newly certified numbers | Count |
|---|---|---:|
| [PastStems](../Panini/Certified/PastStems.lean) | 3.1.43–84 | 42 |
| [KrtFormation](../Panini/Certified/KrtFormation.lean) | 3.1.96–100, 3.1.102, 3.1.104–113, 3.1.115–122, 3.1.124–125, 3.1.127–128, 3.1.130–133, 3.1.135–137, 3.1.139, 3.1.141–150 | 46 |
| [AgentNouns](../Panini/Certified/AgentNouns.lean) | 3.2.3, 3.2.5–7, 3.2.9–20, 3.2.22–25, 3.2.27–29, 3.2.31–36, 3.2.38–52, 3.2.54–58, 3.2.60–63 | 53 |
| [RecurringActs](../Panini/Certified/RecurringActs.lean) | 3.2.65–70, 3.2.72–74, 3.2.76–80, 3.2.82–87, 3.2.89–94, 3.2.177, 3.2.179–187 | 36 |
| [ActionNouns](../Panini/Certified/ActionNouns.lean) | 3.3.16–18, 3.3.21–72 | 55 |
| [ActionRelations](../Panini/Certified/ActionRelations.lean) | 3.3.73–103, 3.3.105–107, 3.3.110–112, 3.3.114–117, 3.3.124, 3.3.126–129 | 46 |
| [FeminineAffixes](../Panini/Certified/FeminineAffixes.lean) | 4.1.31–36, 4.1.38–39, 4.1.44–61, 4.1.65–72, 4.1.74–75, 4.1.77–79, 4.1.81 | 40 |
| [Lineage](../Panini/Certified/Lineage.lean) | 4.1.121–147, 4.1.149–150, 4.1.152–159, 4.1.161–178 | 55 |
| [Schools](../Panini/Certified/Schools.lean) | 4.2.55–59, 4.2.61–65, 4.2.67–91, 4.2.93–110 | 53 |
| [RegionalNames](../Panini/Certified/RegionalNames.lean) | 4.2.111–115, 4.2.117–137, 4.2.139–145 | 33 |
| [RegionalSense](../Panini/Certified/RegionalSense.lean) | 4.3.53, 4.3.55–87, 4.3.89–98, 4.3.100–109 | 54 |
| [Materials](../Panini/Certified/Materials.lean) | 4.3.110–119, 4.3.121–154, 4.3.157–166, 4.3.168 | 55 |
| [Exchange](../Panini/Certified/Exchange.lean) | 5.1.3, 5.1.5–17, 5.1.19–58 | 54 |
| [MeasuresOfTime](../Panini/Certified/MeasuresOfTime.lean) | 5.1.79–94, 5.2.120–121, 5.2.123–126, 5.2.128–140 | 35 |
| [Fields](../Panini/Certified/Fields.lean) | 5.2.1–34 | 34 |
| [AccentBases](../Panini/Certified/AccentBases.lean) | 6.1.143–156, 6.1.158–159, 6.1.162–168, 6.1.172, 6.1.179–181, 6.1.186, 6.1.189–202, 6.1.204–211 | 50 |
| [CompoundPitch](../Panini/Certified/CompoundPitch.lean) | 6.2.45–48, 6.2.55–63, 6.2.65–80, 6.2.82–84, 6.2.86–89, 6.2.93–102 | 46 |
| [WordJoins](../Panini/Certified/WordJoins.lean) | 6.3.21–31, 6.3.34–60, 6.3.62, 6.3.65–67, 6.3.69–74, 6.3.77–83 | 55 |
| [FirstMembers](../Panini/Certified/FirstMembers.lean) | 6.3.84–91, 6.3.93–106, 6.3.108, 6.3.110–113, 6.3.115–120, 6.3.123–132, 6.3.134–136, 6.3.138–139 | 48 |
| [StemChanges](../Panini/Certified/StemChanges.lean) | 6.4.23–45, 6.4.48–61, 6.4.63–72, 6.4.74, 6.4.77–83 | 55 |
| [StemElisions](../Panini/Certified/StemElisions.lean) | 6.4.84–119, 6.4.130–143 | 50 |
| [AugmentChoices](../Panini/Certified/AugmentChoices.lean) | 7.2.35–63, 7.2.65–68, 7.2.70–79 | 43 |
| [VrddhiBases](../Panini/Certified/VrddhiBases.lean) | 7.3.1–3, 7.3.5, 7.3.11–18, 7.3.21–50 | 42 |
| [EchoVowels](../Panini/Certified/EchoVowels.lean) | 7.4.16–24, 7.4.27–48 | 31 |
| [WordEndings](../Panini/Certified/WordEndings.lean) | 8.2.4–23, 8.2.67–75, 8.2.84–85, 8.2.87–108 | 53 |
| [SibilantLimits](../Panini/Certified/SibilantLimits.lean) | 8.3.1–14, 8.3.49–51, 8.3.53–54, 8.3.56, 8.3.59–62, 8.3.95–97, 8.3.99–107, 8.3.110–119 | 46 |

## What the result leaves open

A [local proof](certification.md) checks a rule given an analysis of
its input. The analysis might specify which root a word contains, which
suffix follows, or which meaning is intended. The proof alone cannot
establish that this analysis is right. The readings still need review
by Sanskrit scholars. The wider project also has to derive the input
facts, resolve conflicts and check how the output of each step becomes
the input to the next.
