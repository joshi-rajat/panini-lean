# Pāṇini in Lean · 29 December 2026

## More than 99% of sūtras have a certified local reading

**3,947 of the 3,983 sūtras (99.10%)** now have a reviewed local proof.
That adds **723** to the [previous 3,224](2026-12-29-three-quarters.md).
All earlier certificates remain in place. **36 numbers** still lack a
certified local reading. We list them below so that readers can see
exactly what remains.

A local proof answers a question about one rule. Given a particular
analysis of a word, does the program give every answer permitted by
the stated interpretation, and only those answers? For instance,
two words can sound the same but come from different roots.
[Rule 7.1.48](../Panini/Certified/NasalPositions.lean) illustrates why
knowing which root we started with matters.

The percentage counts distinct sūtra numbers. It cannot tell us how
close we are to deriving whole words from start to finish. The input
analysis, the choice among competing rules and the way one step feeds
the next are separate questions. A second AI agent reviewed each
reading. Sanskrit scholars have yet to validate the interpretations.

## Coverage by chapter

| Chapter | Sūtras | Earlier local proofs | New local proofs | Now certified locally | Further checks, still partial | First pass only | Left to certify |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 351 | 351 | 0 | 351 | 0 | 0 | 0 |
| 2 | 268 | 261 | 7 | 268 | 0 | 0 | 0 |
| 3 | 631 | 524 | 87 | 611 | 20 | 0 | 20 |
| 4 | 635 | 576 | 57 | 633 | 2 | 0 | 2 |
| 5 | 555 | 502 | 50 | 552 | 1 | 2 | 3 |
| 6 | 736 | 419 | 313 | 732 | 1 | 3 | 4 |
| 7 | 438 | 309 | 122 | 431 | 3 | 4 | 7 |
| 8 | 369 | 282 | 87 | 369 | 0 | 0 | 0 |
| **All** | **3,983** | **3,224** | **723** | **3,947** | **27** | **9** | **36** |

All 3,983 sūtras have at least one checked claim. A first pass might
cover one example. A further check can treat more cases without
establishing the whole local rule. The last column adds these two
groups. Of the 723 newly certified numbers, 327 had additional
checks and 396 had only a first pass.

The [Lean index](../reports/CertifiedIndex.lean) checks every entry
in the certified list against a proof. It checks the exact count with `total` and the shortfall with `remainingTotal`.
The [partition proof](../Panini/LocalCoverage.lean) shows that combining
the certified numbers with the numbers still open gives exactly the
edition's list, up to order, with no duplicates. The theorem
`every_number_iff` relates a local proof at every valid number to a
count of 3,983. The theorem `atLeast99Percent` also checks the 99% threshold of 3,944.

### Local proofs for every number in Chapters 1, 2 and 8

Lean checks all 351 numbers in Chapter 1, 268 in Chapter 2 and 369 in
Chapter 8 with `chapter_1`, `chapter_2` and `chapter_8`. The last
gap in Chapter 2 was [2.1.57](../Panini/Certified/AttributeUsage.lean).
Think of a blue lotus. *Blue* narrows the set of possible lotuses,
and *lotus* narrows the set of possible blue things. The Nyāsa reading
tests both directions. A further check distinguishes situations where
a compound is required, where the words stand separately and where
either form can occur. Unlisted cases depend on supplied usage records.

[8.4.28 and 8.4.39](../Panini/Certified/NasalExceptions.lean) were the
last two in Chapter 8. The former identifies a pattern of
variation between *n* and *ṇ* across uses of *nas*. Selecting the
pronunciation for an individual verse is a different problem. The
latter checks when a proposed change must be blocked, with lexical
evidence as an input for the open part of the list.

## Which numbers are still open?

Open the [reader](../reports/explorer.html) and type a number to see
the Sanskrit text and the claims already checked. Ranges stay within
one quarter of a chapter. For example, 3.3.1–3 means 3.3.1, 3.3.2 and 3.3.3.

| Chapter | Count | Sūtra numbers awaiting certification |
|---|---:|---|
| 1 | 0 | None |
| 2 | 0 | None |
| 3 | 20 | 3.1.34, 3.1.42, 3.1.85, 3.1.94, 3.1.123, 3.2.75, 3.2.81, 3.2.88, 3.2.101, 3.2.178, 3.2.188, 3.3.1–3, 3.3.104, 3.3.108, 3.3.113, 3.3.118, 3.3.130, 3.4.117 |
| 4 | 2 | 4.1.160, 4.3.99 |
| 5 | 3 | 5.2.122, 5.3.14, 5.4.128 |
| 6 | 4 | 6.1.34–35, 6.1.70, 6.1.133 |
| 7 | 7 | 7.1.8, 7.1.10, 7.1.39, 7.1.103, 7.3.53, 7.3.97, 7.4.78 |
| 8 | 0 | None |

### Where the evidence runs out

* **[5.3.14](../Panini/Certified/Diminutives.lean)** has a Lean proof,
  but the reviewer asked for evidence that the proposed extension really
  occurs in accepted usage. The present model would allow Vedic *ha*
  with nominative *kim* and *bhavat* on the inherited conditions alone.
  Such a hold counts toward the numbers still open.
* **4.1.160** contains *bahulam*, indicating variation in usage.
  Examples of exceptions do not tell us all the conditions. In the
  reading of [2.4.73](../Panini/Certified/UsageConditions.lean), the
  program checks possible forms against supplied textual evidence.
  That result depends on the evidence provided. The proof cannot
  establish that a collection of citations is exhaustive.
* For **5.4.128**, the forms and conventional meanings in the lexical
  list still need to be reconciled before we can check every member.
* **[6.1.35](../Panini/Certified/RootReplacements.lean)** remains on
  hold. The revised model can match the sounds in the three example
  passages. If a later change makes two different roots sound alike,
  that match alone cannot tell us which root the rule allows.

## What the reviewers changed

The reviewers initially questioned **13** of the new candidates.
We revised and rechecked **12** that now pass.
The [review register](../reports/certificates.md) gives the source,
input assumptions and decision for every candidate.

* **[7.1.48](../Panini/Certified/NasalPositions.lean)** concerns a Vedic
  change to the ending of *iṣṭvā*. The spelling alone admitted a word
  from *iṣ* “desire” as well as one from *yaj* “sacrifice.” The proof
  `homograph` checks that the former cannot use this change.
* **[7.1.70](../Panini/Certified/NasalPositions.lean)** can insert *n*
  into a form of *añc*. The first version allowed a second *n* even
  when the first was still there. The revised proof asks whether the
  original nasal had disappeared.
* **[8.2.62](../Panini/Certified/ConsonantChoice.lean)** replaces the
  final *h* of *uṣṇih* with *gh* in the adopted reading. The next step
  can change that sound again. The proof distinguishes the immediate
  replacement from a later result.
* **[3.3.120](../Panini/Certified/InstrumentNames.lean)** illustrates
  why specifying a reading matters. The [Kāśikā and Tattvabodhinī](https://avg-sanskrit.org/sutras/3-3-120.html)
  describe a rule about names. The Kāśikā also mentions a river crossing
  outside that use. One example cannot determine all exceptions. The
  proof checks the strict naming reading and leaves that broader
  distribution open.

Three readings entered the count after the 3,944 checkpoint.
Along with 2.1.57, [6.1.7](../Panini/Certified/ObservedLength.lean)
checks an otherwise unexplained long vowel against a cited Vedic
form with the same root and suffix. [7.2.34](../Panini/Certified/VedicInsertions.lean)
covers nineteen cited forms under the specified interpretation, up
to the stated boundary before nominal inflection.

The following numbers passed after revision.

3.3.119–120, 3.3.125, 4.2.66, 4.3.54, 6.1.177, 6.2.24, 6.4.11, 7.1.38, 7.1.48, 7.1.70, 8.2.62.

## New local proofs by source file

Running [`./verify.sh`](../verify.sh) with Lean 4.19.0 checked **697**
modules and **29 tests**. The [reader](../reports/explorer.html) links
**10,553** indexed theorems to their source. Multiple theorems about
one sūtra still count as one number. The table includes only numbers
added since the earlier checkpoint.

| Lean file | New sūtra numbers | Count |
|---|---|---:|
| [AttributeUsage](../Panini/Certified/AttributeUsage.lean) | 2.1.57 | 1 |
| [UsageConditions](../Panini/Certified/UsageConditions.lean) | 2.3.62–63, 2.4.39, 2.4.73–74, 2.4.76 | 6 |
| [ClassMarkers](../Panini/Certified/ClassMarkers.lean) | 3.1.22–23, 3.1.41, 3.1.86–90, 3.1.92, 3.1.101, 3.1.103, 3.1.114, 3.1.126, 3.1.129, 3.1.134, 3.1.138, 3.1.140 | 17 |
| [KrtQualifications](../Panini/Certified/KrtQualifications.lean) | 3.2.1–2, 3.2.4, 3.2.8, 3.2.21, 3.2.26, 3.2.30, 3.2.37, 3.2.53, 3.2.64, 3.2.71, 3.2.108–109, 3.2.124–126, 3.2.138, 3.2.167 | 18 |
| [VerbScopes](../Panini/Certified/VerbScopes.lean) | 3.2.59, 3.4.9, 3.4.74, 3.4.77 | 4 |
| [FutureActions](../Panini/Certified/FutureActions.lean) | 3.3.4–15, 3.3.131–142, 3.3.163–164, 3.3.169–172, 3.4.1–8, 3.4.14 | 39 |
| [ActionNames](../Panini/Certified/ActionNames.lean) | 3.3.19–20, 3.3.109, 3.3.122 | 4 |
| [InstrumentNames](../Panini/Certified/InstrumentNames.lean) | 3.3.119–121, 3.3.123, 3.3.125 | 5 |
| [FeminineDerivations](../Panini/Certified/FeminineDerivations.lean) | 4.1.7, 4.1.13, 4.1.15, 4.1.18, 4.1.20, 4.1.37, 4.1.41–42, 4.1.62–64, 4.1.73, 4.1.76, 4.1.80, 4.1.82–83, 4.1.86, 4.1.88, 4.1.96, 4.1.99–100, 4.1.104–105, 4.1.110, 4.1.112, 4.1.148, 4.1.151 | 27 |
| [RegionalDerivation](../Panini/Certified/RegionalDerivation.lean) | 4.2.60, 4.2.66, 4.2.92, 4.2.116, 4.2.138, 4.3.1–7, 4.3.54, 4.3.88, 4.3.120, 4.3.155–156 | 17 |
| [OriginUsage](../Panini/Certified/OriginUsage.lean) | 4.3.37, 4.3.167 | 2 |
| [SpecialRelations](../Panini/Certified/SpecialRelations.lean) | 4.4.1–2, 4.4.29–31, 4.4.34–38, 4.4.40, 5.4.56, 5.4.77 | 13 |
| [SecondaryQualities](../Panini/Certified/SecondaryQualities.lean) | 5.1.1–2, 5.1.4, 5.1.18, 5.1.59, 5.1.63, 5.2.37–39, 5.2.47, 5.2.59–62, 5.2.71–74, 5.2.77 | 19 |
| [TemporalScope](../Panini/Certified/TemporalScope.lean) | 5.1.78, 5.2.93, 5.2.100, 5.2.107, 5.2.112, 5.2.116, 5.2.127 | 7 |
| [PossessiveClasses](../Panini/Certified/PossessiveClasses.lean) | 5.2.36, 5.2.115 | 2 |
| [CompoundSuffixes](../Panini/Certified/CompoundSuffixes.lean) | 5.4.1–5, 5.4.22, 5.4.25, 5.4.29, 5.4.34, 5.4.38, 5.4.68–72, 5.4.74, 5.4.83–85, 5.4.107 | 20 |
| [ObservedLength](../Panini/Certified/ObservedLength.lean) | 6.1.7 | 1 |
| [RootReplacements](../Panini/Certified/RootReplacements.lean) | 6.1.12, 6.1.15–17, 6.1.36 | 5 |
| [LexicalChanges](../Panini/Certified/LexicalChanges.lean) | 6.1.33, 6.1.37–69, 6.1.71–72 | 36 |
| [VowelJunctions](../Panini/Certified/VowelJunctions.lean) | 6.1.84–86, 6.1.98–100, 6.1.102–106, 6.1.111, 6.1.123, 6.1.134–136 | 16 |
| [LengthConditions](../Panini/Certified/LengthConditions.lean) | 6.1.157, 6.3.61, 6.3.92, 6.3.109, 6.3.122, 6.3.133, 6.3.137 | 7 |
| [AccentDomains](../Panini/Certified/AccentDomains.lean) | 6.1.160, 6.1.203, 6.2.111, 6.2.143, 6.2.147, 6.2.176, 6.2.184, 6.2.199 | 8 |
| [AccentRemainders](../Panini/Certified/AccentRemainders.lean) | 6.1.161, 6.1.169–171, 6.1.173, 6.1.183–184, 6.1.212–223 | 19 |
| [PitchConditions](../Panini/Certified/PitchConditions.lean) | 6.1.174–178, 6.1.182, 6.1.185, 6.1.187–188 | 9 |
| [FirstAccent](../Panini/Certified/FirstAccent.lean) | 6.2.1–36, 6.2.38–41, 6.2.43–44 | 42 |
| [FurtherPitch](../Panini/Certified/FurtherPitch.lean) | 6.2.37, 6.2.42, 6.2.49–54, 6.2.64, 6.2.81, 6.2.85, 6.2.90–92, 6.2.103–109 | 21 |
| [FinalAccent](../Panini/Certified/FinalAccent.lean) | 6.2.110, 6.2.112–142, 6.2.144–146, 6.2.148–155 | 43 |
| [PitchExceptions](../Panini/Certified/PitchExceptions.lean) | 6.2.156–175, 6.2.177–183, 6.2.185–198 | 41 |
| [NominalBases](../Panini/Certified/NominalBases.lean) | 6.3.1, 6.3.14, 6.3.32–33, 6.3.63–64, 6.3.68, 6.3.75–76, 6.3.107, 6.3.114, 6.3.121, 6.4.1, 6.4.11–13, 6.4.22, 6.4.46–47, 6.4.62, 6.4.73, 6.4.75–76 | 23 |
| [StemEndings](../Panini/Certified/StemEndings.lean) | 6.4.120–129, 6.4.144–175 | 42 |
| [NasalPositions](../Panini/Certified/NasalPositions.lean) | 7.1.37, 7.1.48, 7.1.51, 7.1.53, 7.1.70–75, 7.1.77–82 | 16 |
| [VedicSubstitutes](../Panini/Certified/VedicSubstitutes.lean) | 7.1.38, 7.1.43, 7.1.49, 7.1.76 | 4 |
| [AugmentBans](../Panini/Certified/AugmentBans.lean) | 7.2.1–33, 7.2.64, 7.2.69 | 35 |
| [VedicInsertions](../Panini/Certified/VedicInsertions.lean) | 7.2.34 | 1 |
| [VerbAlternation](../Panini/Certified/VerbAlternation.lean) | 7.2.106–118, 7.3.83–96, 7.3.98–100, 7.3.107 | 31 |
| [InitialGrade](../Panini/Certified/InitialGrade.lean) | 7.3.4, 7.3.6–10, 7.3.19–20, 7.4.1–15 | 23 |
| [RootDoubling](../Panini/Certified/RootDoubling.lean) | 7.4.25–26, 7.4.65, 7.4.74, 7.4.90–97 | 12 |
| [Repetition](../Panini/Certified/Repetition.lean) | 8.1.1–18, 8.1.35, 8.1.46, 8.1.56–74 | 39 |
| [ConsonantChoice](../Panini/Certified/ConsonantChoice.lean) | 8.2.1–3, 8.2.29–30, 8.2.36–39, 8.2.44, 8.2.55, 8.2.60–65, 8.2.76–83, 8.2.86, 8.4.45, 8.4.53, 8.4.55–56 | 30 |
| [SibilantCases](../Panini/Certified/SibilantCases.lean) | 8.3.52, 8.3.55, 8.3.57–58, 8.3.63–71, 8.3.98, 8.3.108–109 | 16 |
| [NasalExceptions](../Panini/Certified/NasalExceptions.lean) | 8.4.28, 8.4.39 | 2 |
| **Total** | | **723** |
