# Which local proofs do these derivations use?

The 1,377 selected theorems have paths to 3,983 distinct local rule proofs among 3,983 catalog entries.

Each row starts at a theorem. The [path table](whole-support.csv) gives one shortest chain of Lean references from that theorem to each local certificate it reaches. The [derivation guide](../docs/whole-grammar.md) describes the inputs and the open problems.

## Share of catalog entries reached by the selected theorems

Count each sūtra number once, even if several results use it. These percentages track dependency paths. A whole-grammar theorem still needs a shared domain and proofs of all allowed interactions, including termination and rejection of invalid derivations.

| Chapter | Reached | Catalog entries | Share | Still outside the paths |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 351 | 351 | 100.00% | 0 |
| 2 | 268 | 268 | 100.00% | 0 |
| 3 | 631 | 631 | 100.00% | 0 |
| 4 | 635 | 635 | 100.00% | 0 |
| 5 | 555 | 555 | 100.00% | 0 |
| 6 | 736 | 736 | 100.00% | 0 |
| 7 | 438 | 438 | 100.00% | 0 |
| 8 | 369 | 369 | 100.00% | 0 |
| **All** | **3,983** | **3,983** | **100.00%** | **0** |

Every local proof has at least one path. The [gap table](whole-gaps.csv) contains just its header. The next question is how much of that support occurs together in a single result.

## How many selected theorems are needed together?

The minimum is exactly **565** to reach all 3,983 local proofs in the current paths. This number depends on the list of selected theorems.

* The [cover](whole-cover.csv) lists 565 theorems whose paths together reach every one of these proofs.
* The same file lists 565 witness sūtras. No theorem among **all 1,377 selected theorems** reaches two of those witnesses. Any cover therefore needs at least 565 theorems.

The Python audit checks both lists against the Lean dependency graph. A new theorem connecting previously separate results could change the minimum.

## How much of a quarter does one theorem reach?

Each chapter has four quarters (*pādas*). Compare the union of all selected paths with the largest count achieved by any one theorem in that quarter. The final column links one such theorem. Even a full row leaves questions about which branches run together and whether their assumptions hold.

| Quarter | Reached | Entries | Share | Outside | Most in one theorem | Example |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1.1 | 75 | 75 | 100.00% | 0 | 18 | [`DeclAdjacent.exact`](../Panini/Whole/DeclAdjacent.lean) |
| 1.2 | 73 | 73 | 100.00% | 0 | 18 | [`RetentionWindow.grade_iff`](../Panini/Whole/RetentionWindow.lean) |
| 1.3 | 93 | 93 | 100.00% | 0 | 33 | [`VerbVoiceSelection.simple_iff`](../Panini/Whole/VerbVoiceSelection.lean) |
| 1.4 | 110 | 110 | 100.00% | 0 | 58 | [`DeclAdjacent.exact`](../Panini/Whole/DeclAdjacent.lean) |
| 2.1 | 72 | 72 | 100.00% | 0 | 30 | [`CaseHead.exact_run`](../Panini/Whole/CaseHead.lean) |
| 2.2 | 38 | 38 | 100.00% | 0 | 18 | [`CompoundJoinOrder.orders_iff`](../Panini/Whole/CompoundJoinOrder.lean) |
| 2.3 | 73 | 73 | 100.00% | 0 | 18 | [`CellEvidence.bound`](../Panini/Whole/CellEvidenceRead.lean) |
| 2.4 | 85 | 85 | 100.00% | 0 | 20 | [`CollectiveNumber.endings_iff`](../Panini/Whole/CollectiveNumber.lean) |
| 3.1 | 150 | 150 | 100.00% | 0 | 25 | [`PastStemChoice.aorist_iff`](../Panini/Whole/PastStemChoice.lean) |
| 3.2 | 188 | 188 | 100.00% | 0 | 25 | [`CustomaryAgent.run_iff`](../Panini/Whole/CustomaryAgent.lean) |
| 3.3 | 176 | 176 | 100.00% | 0 | 32 | [`EventGrants.sound_complete`](../Panini/Whole/EventGrants.lean) |
| 3.4 | 117 | 117 | 100.00% | 0 | 12 | [`LeaveStem.sound_complete`](../Panini/Whole/LeaveStem.lean) |
| 4.1 | 178 | 178 | 100.00% | 0 | 29 | [`TradeDescent.succession_progress`](../Panini/Whole/TradeDescent.lean) |
| 4.2 | 145 | 145 | 100.00% | 0 | 38 | [`SchoolFrontier.complete`](../Panini/Whole/SchoolFrontier.lean) |
| 4.3 | 168 | 168 | 100.00% | 0 | 41 | [`BirthHome.complete`](../Panini/Whole/BirthHome.lean) |
| 4.4 | 144 | 144 | 100.00% | 0 | 41 | [`SpecialWork.complete`](../Panini/Whole/SpecialWork.lean) |
| 5.1 | 136 | 136 | 100.00% | 0 | 23 | [`DistanceFee.complete`](../Panini/Whole/DistanceFee.lean) |
| 5.2 | 140 | 140 | 100.00% | 0 | 21 | [`Appetite.complete`](../Panini/Whole/Appetite.lean) |
| 5.3 | 119 | 119 | 100.00% | 0 | 22 | [`DeclAdjacent.exact`](../Panini/Whole/DeclAdjacent.lean) |
| 5.4 | 160 | 160 | 100.00% | 0 | 34 | [`Samasanta.derivation`](../Panini/Whole/EndingJoint.lean) |
| 6.1 | 223 | 223 | 100.00% | 0 | 25 | [`DeclAdjacent.exact`](../Panini/Whole/DeclAdjacent.lean) |
| 6.2 | 199 | 199 | 100.00% | 0 | 23 | [`FirstToneChoice.exact_run`](../Panini/Whole/FirstToneChoice.lean) |
| 6.3 | 139 | 139 | 100.00% | 0 | 35 | [`StemJoining.contact_iff`](../Panini/Whole/StemJoining.lean) |
| 6.4 | 175 | 175 | 100.00% | 0 | 12 | [`StemElisionChoice.medial_iff`](../Panini/Whole/StemElisionChoice.lean) |
| 7.1 | 103 | 103 | 100.00% | 0 | 8 | [`AugmentPlaces.Roots.nasal_iff`](../Panini/Whole/AugmentPlaces.lean) |
| 7.2 | 118 | 118 | 100.00% | 0 | 44 | [`ItArbitration.participles_iff`](../Panini/Whole/ItArbitration.lean) |
| 7.3 | 120 | 120 | 100.00% | 0 | 21 | [`DerivedGrade.complete`](../Panini/Whole/DerivedGrade.lean) |
| 7.4 | 97 | 97 | 100.00% | 0 | 26 | [`DoubledBase.desire_iff`](../Panini/Whole/DoubledBase.lean) |
| 8.1 | 74 | 74 | 100.00% | 0 | 47 | [`AfterVerb.languages`](../Panini/Whole/GotraCensure.lean) |
| 8.2 | 108 | 108 | 100.00% | 0 | 21 | [`FinalChoice.sound_complete`](../Panini/Whole/FinalChoice.lean) |
| 8.3 | 119 | 119 | 100.00% | 0 | 16 | [`FordCounted.contrast`](../Panini/Whole/FordCounted.lean) |
| 8.4 | 68 | 68 | 100.00% | 0 | 24 | [`ClusterWindow.surface_iff`](../Panini/Whole/ClusterWindow.lean) |

## Which individual results draw on all eight chapters?

Among the selected theorems, **160** each reach at least one local proof in every chapter. Together their paths reach **322** different entries. The largest single set among them contains **268** entries.

The table groups theorems with exactly the same set of local dependencies and links the first theorem in each group. Different groups can overlap or concern the same construction. A proof can refer to a general lemma whose branches are unused in a given example. These counts do not measure how many rules fire or how much of the whole grammar is proved.

| Example result | Theorems with this set | Local proofs | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`DeclPitchReport.standard`](../Panini/Whole/DeclPitchReport.lean) | 3 | 268 | 85 | 9 | 19 | 7 | 31 | 28 | 16 | 73 |
| [`DeclPitchReport.exact`](../Panini/Whole/DeclPitchReport.lean) | 2 | 266 | 83 | 9 | 19 | 7 | 31 | 28 | 16 | 73 |
| [`DeclStory.exact`](../Panini/Whole/DeclStory.lean) | 14 | 226 | 85 | 9 | 19 | 7 | 31 | 28 | 16 | 31 |
| [`DeclJointPath.exact`](../Panini/Whole/DeclJointPath.lean) | 5 | 224 | 83 | 9 | 19 | 7 | 31 | 28 | 16 | 31 |
| [`DeclFollow.exact`](../Panini/Whole/DeclFollow.lean) | 1 | 219 | 78 | 9 | 19 | 7 | 31 | 28 | 16 | 31 |
| [`DeclPitch.exact`](../Panini/Whole/DeclPitch.lean) | 2 | 154 | 32 | 7 | 4 | 1 | 22 | 22 | 6 | 60 |
| [`TripFord.complete`](../Panini/Whole/TripFord.lean) | 1 | 152 | 64 | 9 | 19 | 7 | 9 | 13 | 12 | 19 |
| [`DeclScopeChoice.independent`](../Panini/Whole/DeclScopeChoice.lean) | 3 | 135 | 32 | 7 | 15 | 1 | 31 | 22 | 9 | 18 |
| [`TripContinuous.run_iff`](../Panini/Whole/TripContinuous.lean) | 3 | 130 | 64 | 9 | 8 | 7 | 9 | 9 | 9 | 15 |
| [`Trip.exact`](../Panini/Whole/TripClause.lean) | 8 | 126 | 64 | 9 | 8 | 7 | 9 | 8 | 9 | 12 |
| [`FordAdverb.run_iff`](../Panini/Whole/FordAdverb.lean) | 2 | 121 | 15 | 7 | 15 | 7 | 31 | 21 | 9 | 16 |
| [`DeclRecover.determine`](../Panini/Whole/DeclRecover.lean) | 3 | 121 | 27 | 7 | 15 | 1 | 22 | 22 | 9 | 18 |
| [`DeclResolve.exact`](../Panini/Whole/DeclResolve.lean) | 5 | 114 | 34 | 7 | 4 | 1 | 22 | 22 | 6 | 18 |
| [`DeclIntent.complete`](../Panini/Whole/DeclIntent.lean) | 8 | 112 | 32 | 7 | 4 | 1 | 22 | 22 | 6 | 18 |
| [`DeclPair.preserves`](../Panini/Whole/DeclPair.lean) | 1 | 109 | 27 | 7 | 4 | 1 | 22 | 22 | 6 | 20 |
| [`DeclLine.complete`](../Panini/Whole/DeclLine.lean) | 20 | 107 | 27 | 7 | 4 | 1 | 22 | 22 | 6 | 18 |
| [`Tied.exact`](../Panini/Whole/TiedRead.lean) | 6 | 106 | 15 | 7 | 4 | 7 | 30 | 21 | 6 | 16 |
| [`DeclRefine.possible_iff`](../Panini/Whole/DeclRefine.lean) | 2 | 106 | 27 | 7 | 4 | 1 | 22 | 23 | 6 | 16 |
| [`DeclClause.inverse`](../Panini/Whole/DeclClause.lean) | 5 | 105 | 27 | 7 | 4 | 1 | 22 | 22 | 6 | 16 |
| [`Liquid.exact`](../Panini/Whole/LiquidRun.lean) | 27 | 104 | 15 | 7 | 4 | 7 | 30 | 21 | 6 | 14 |
| [`Carrier.exact`](../Panini/Whole/CarrierClause.lean) | 4 | 100 | 59 | 8 | 7 | 7 | 9 | 4 | 4 | 2 |
| [`FordCounted.exact`](../Panini/Whole/FordCounted.lean) | 4 | 100 | 16 | 7 | 15 | 7 | 9 | 7 | 5 | 34 |
| [`Quench.exact`](../Panini/Whole/QuenchRun.lean) | 8 | 84 | 13 | 7 | 4 | 1 | 21 | 20 | 6 | 12 |
| [`VowelScene.run_iff`](../Panini/Whole/VowelScene.lean) | 7 | 81 | 27 | 7 | 4 | 1 | 22 | 12 | 6 | 2 |
| [`FordLanguage.closure`](../Panini/Whole/FordLanguage.lean) | 5 | 78 | 15 | 7 | 15 | 7 | 9 | 7 | 5 | 13 |
| [`Adhya.exact`](../Panini/Whole/AdhyaDerive.lean) | 4 | 75 | 29 | 7 | 11 | 1 | 5 | 10 | 1 | 11 |
| [`FordJoined.exact`](../Panini/Whole/FordJoined.lean) | 3 | 75 | 15 | 7 | 15 | 7 | 9 | 7 | 5 | 10 |
| [`FordProtection.front_choices`](../Panini/Whole/FordProtection.lean) | 1 | 72 | 26 | 7 | 4 | 7 | 9 | 7 | 5 | 7 |
| [`FordProtection.clause_join`](../Panini/Whole/FordProtection.lean) | 1 | 66 | 26 | 7 | 4 | 7 | 9 | 4 | 5 | 4 |
| [`FordSight.exact`](../Panini/Whole/FordSight.lean) | 2 | 65 | 15 | 7 | 15 | 7 | 9 | 3 | 5 | 4 |

### Where is the work still separate?

Count each entry once across all results that draw on every chapter. For each chapter the last two columns show a selected theorem reaching the most entries outside that union, counting only entries in that chapter. A shared input and a compatible interpretation would still have to be established before combining any of these results.

| Chapter | In the union | Outside the union | Separate result | Outside entries it reaches |
| ---: | ---: | ---: | --- | ---: |
| 1 | 98 | 253 | [VerbVoiceSelection.simple_iff](../Panini/Whole/VerbVoiceSelection.lean) | 30 |
| 2 | 9 | 259 | [CaseHead.exact_run](../Panini/Whole/CaseHead.lean) | 32 |
| 3 | 27 | 604 | [EventGrants.sound_complete](../Panini/Whole/EventGrants.lean) | 32 |
| 4 | 7 | 628 | [GenderBase.sound_complete](../Panini/Whole/GenderBase.lean) | 67 |
| 5 | 36 | 519 | [Samasanta.derivation](../Panini/Whole/EndingJoint.lean) | 34 |
| 6 | 33 | 703 | [StemJoining.contact_iff](../Panini/Whole/StemJoining.lean) | 37 |
| 7 | 19 | 419 | [ItArbitration.participles_iff](../Panini/Whole/ItArbitration.lean) | 41 |
| 8 | 93 | 276 | [ClusterWindow.surface_iff](../Panini/Whole/ClusterWindow.lean) | 22 |

## Selected theorems

| What was checked | Result | Local proofs reached |
| --- | --- | ---: |
| Direct replay of short-a histories | [`Evidence.validates`](../Panini/Whole/LocalWitness.lean) | 11 |
| Replay with case selection across both stem families | [`Nouns.replay_iff`](../Panini/Whole/Replay.lean) | 18 |
| Inverse with unknown stem and supplied context | [`Unknown.all_analyses`](../Panini/Whole/Unknown.lean) | 10 |
| Visibility after loss of n | [`An.different`](../Panini/Whole/An.lean) | 8 |
| Ordinary arguments and prior expression | [`Arguments.ordinary_word`](../Panini/Whole/Arguments.lean) | 12 |
| Exceptions and optional case for objects | [`Objects.complete`](../Panini/Whole/Object.lean) | 9 |
| Alternatives in separation | [`Alternatives.separation_count`](../Panini/Whole/Alternatives.lean) | 6 |
| Ordinary and teasing pairs of marked endings | [`Agreement.pair_iff`](../Panini/Whole/Agreement.lean) | 10 |
| From the lexical entry for bhū to a finished path | [`Origin.certified`](../Panini/Whole/EndToEnd.lean) | 14 |
| Histories recovered from the observed spelling | [`Lexical.replay_iff`](../Panini/Whole/Lexical.lean) | 18 |
| Distinguishing covered extent from attainment | [`Extent.recover`](../Panini/Whole/Extent.lean) | 12 |
| Property versus substance in a means expression | [`Means.reading`](../Panini/Whole/Means.lean) | 18 |
| Event data, source and recipient | [`Participants.generated`](../Panini/Whole/Participants.lean) | 36 |
| Prior expression after anger changes role | [`Promotion.anger_target`](../Panini/Whole/Marks.lean) | 27 |
| Promoted location in posture and dwelling | [`Promotion.place`](../Panini/Whole/Marks.lean) | 28 |
| Entry with a registered location | [`Entering.forms`](../Panini/Whole/Entering.lean) | 27 |
| From ranked goals and effects to object cases | [`ObjectsFromEvents.complete`](../Panini/Whole/ObjectsFromEvents.lean) | 17 |
| Alternative roles in a fixed-term exchange | [`Hire.hidden_iff`](../Panini/Whole/Hire.lean) | 27 |
| Agent and object in the causative | [`Causee.distinguish`](../Panini/Whole/Causee.lean) | 28 |
| Five source readings under the dependency heading | [`Source.form`](../Panini/Whole/Source.lean) | 31 |
| Relative motion and the source endpoint | [`Separation.aligned`](../Panini/Whole/Separation.lean) | 31 |
| Two case projections from a simultaneous designation | [`Joint.no_intersection`](../Panini/Whole/Joint.lean) | 27 |
| Both members of a causative event | [`Instigation.outputs`](../Panini/Whole/CausativePair.lean) | 30 |
| Two nouns and a verb in a joined clause | [`Frame.certified`](../Panini/Whole/EndToEnd.lean) | 25 |
| From instigation and benefit to a joined causative | [`Cooking.certified`](../Panini/Whole/CookClause.lean) | 41 |
| When two causative events can give the same sentence | [`Cooking.shared`](../Panini/Whole/CookInverse.lean) | 22 |
| Genitive competition, vetoes and restorations | [`Dependent.form`](../Panini/Whole/Dependent.lean) | 24 |
| When the finite alternative survives | [`Participle.stay_iff`](../Panini/Whole/SatChoice.lean) | 3 |
| The origin of sat and the case of its object | [`Participle.certified`](../Panini/Whole/SatObject.lean) | 37 |
| Replay an object analysis at every compatible count | [`Participle.every_count`](../Panini/Whole/SatReader.lean) | 37 |
| Exactly when two live dependents can both take genitive | [`Dependent.attainable`](../Panini/Whole/Coarguments.lean) | 24 |
| Past ingestion event, two genitives and the inflected place head | [`Meal.certified`](../Panini/Whole/MealPhrase.lean) | 40 |
| Three recoverable numbers in the joined place phrase | [`Meal.shared`](../Panini/Whole/MealInverse.lean) | 31 |
| From an unlabelled joined expression to a compatible replay | [`Phrases.complete`](../Panini/Whole/PhraseReplay.lean) | 45 |
| All noun schedules for the three phrase families | [`Phrases.inventory_iff`](../Panini/Whole/ReaderOrder.lean) | 60 |
| Genitive compound permissions, bans and restorations | [`GenitiveJoin.plans_iff`](../Panini/Whole/GenitiveJoin.lean) | 10 |
| Compounds after competition under a shared governor | [`GovernedJoin.coarguments`](../Panini/Whole/GovernedJoin.lean) | 24 |
| Both structural decisions for a joined place spelling | [`Meal.read_structure`](../Panini/Whole/MealStructure.lean) | 47 |
| A recovered participial object remains separate | [`Participle.structure_iff`](../Panini/Whole/SatStructure.lean) | 44 |
| Agent expression, lexical restoration and special use of aka | [`Aka.compound_iff`](../Panini/Whole/Aka.lean) | 24 |
| Residual genitive under a specified governor | [`Residual.routes_iff`](../Panini/Whole/Residual.lean) | 11 |
| Member order, stem status, gender and internal endings | [`Internal.modes`](../Panini/Whole/Internal.lean) | 11 |
| Separate words and genitive compounds before p | [`Pairs.certified`](../Panini/Whole/PairReplay.lean) | 49 |
| Recover compatible histories in the combined reader | [`Joined.complete`](../Panini/Whole/Joined.lean) | 65 |
| Meaning, scope and case for a genitive node | [`Nested.eligible_iff`](../Panini/Whole/Nested.lean) | 18 |
| All segmentations and bracketings of a nominal sequence | [`Nested.exact_outputs`](../Panini/Whole/Grouping.lean) | 18 |
| Bounding compound ambiguity by whole readings | [`Nested.ambiguity_bound`](../Panini/Whole/Meanings.lean) | 18 |
| Reconstruction from meanings versus complete search | [`Nested.agrees`](../Panini/Whole/FastGrouping.lean) | 18 |
| Ordering and deleting internal endings at arbitrary depth | [`CompoundText.build_iff`](../Panini/Whole/CompoundText.lean) | 27 |
| Checking a grouping, case assignment and inflection together | [`CompoundText.checks`](../Panini/Whole/Bracketings.lean) | 44 |
| Recovering every licensed grouping with the same final history | [`CompoundText.exact_ambiguity`](../Panini/Whole/Bracketings.lean) | 44 |
| Counting inflected paths in terms of bracketings and pause alternatives | [`CompoundText.multiply`](../Panini/Whole/Multiplicity.lean) | 38 |
| Recovering lexical boundaries, grouping, case and number from a word | [`CompoundText.parse_generate`](../Panini/Whole/Unpack.lean) | 38 |
| Witnessing each unsegmented reading by a replayable inflection | [`CompoundText.parse_check`](../Panini/Whole/Unpack.lean) | 44 |
| Counting precisely the hidden number choices for each reading | [`CompoundText.how_many`](../Panini/Whole/Pool.lean) | 24 |
| Transactional div with the preverb option and register override | [`Stake.surface`](../Panini/Whole/Stake.lean) | 13 |
| Exactly when different object cases can share a final spelling | [`Stake.cross`](../Panini/Whole/StakeWord.lean) | 13 |
| Three word tests decide correctness of four priorities | [`Stake.complete`](../Panini/Whole/ThreeTests.lean) | 14 |
| No two verbal frames determine agreement for all inputs | [`Stake.insufficient`](../Panini/Whole/TooFew.lean) | 14 |
| All priority scores that exclude extra spellings | [`Stake.safe`](../Panini/Whole/ScoreErrors.lean) | 14 |
| All priority scores that preserve every expected spelling | [`Stake.covers`](../Panini/Whole/ScoreErrors.lean) | 14 |
| Replaying a role and transmitted reading through noun inflection | [`Citation.checks`](../Panini/Whole/CitedRun.lean) | 16 |
| Recovering a cited case slot and number without a raw count | [`Citation.readback`](../Panini/Whole/CitedRead.lean) | 10 |
| Exactly when one more witness adds a spelling | [`Citation.gained`](../Panini/Whole/NewCitation.lean) | 10 |
| Marked second singular imperative | [`Directive.marked`](../Panini/Whole/HiMarks.lean) | 16 |
| When marking changes the imperative slot | [`Directive.exposes`](../Panini/Whole/MarkerEffect.lean) | 10 |
| Three ordinary imperative forms and prefix contact | [`Directive.spells_iff`](../Panini/Whole/CommandVerb.lean) | 12 |
| Oblation and default object in isolation | [`Oblation.isolated`](../Panini/Whole/CommandPair.lean) | 27 |
| Recover the stem, object case, number and command | [`Oblation.roundtrip`](../Panini/Whole/CommandRead.lean) | 31 |
| Check the imperative history and retain the other mood | [`Oblation.evidence`](../Panini/Whole/CommandReplay.lean) | 35 |
| When a role and its relation give the same word | [`Related.common`](../Panini/Whole/RoleReading.lean) | 28 |
| Overlapping reasons for a specific genitive | [`Related.simultaneous`](../Panini/Whole/ReasonPair.lean) | 8 |
| When counting an action gives two possible affix edits | [`Repetition.two`](../Panini/Whole/Repetition.lean) | 4 |
| Pre-sandhi agreement on dvis, tris and pañcakṛtvas | [`Repetition.agrees`](../Panini/Whole/CountCompare.lean) | 9 |
| Every counted adverb can extend to a noun reading | [`Repetition.every_branch`](../Panini/Whole/TimeCase.lean) | 34 |
| Exactly when the two time expressions coincide | [`Repetition.both_iff`](../Panini/Whole/TimeReader.lean) | 32 |
| Recover attainment from extent inflection on interval evidence | [`Measure.achievement`](../Panini/Whole/ExtentWords.lean) | 12 |
| Characterize when extent and interval readings share a spelling | [`Between.same_word`](../Panini/Whole/IntervalContrast.lean) | 28 |
| Recover eight combinations at two independent causative events | [`Between.exact_cube`](../Panini/Whole/CauseInterval.lean) | 29 |
| Check designation and case prediction for a dependent on the base side | [`Particles.base`](../Panini/Whole/ParticleCase.lean) | 20 |
| Exactly when pooling possible particle dependencies loses a word | [`Particles.detects`](../Panini/Whole/ParticleWords.lean) | 30 |
| Index each legal placement reading exactly once around a root | [`Stack.bijective`](../Panini/Whole/StackIndex.lean) | 22 |
| Infer the preverbs of div before selecting the object form | [`DivSpan.words`](../Panini/Whole/DivTests.lean) | 36 |
| Two positioned contexts cannot certify all four scores | [`DivSpan.two_fail`](../Panini/Whole/DivTests.lean) | 36 |
| Solve ordinary spans with overlapping gati rules and recover all names | [`Gati.enumerate_iff`](../Panini/Whole/GatiReading.lean) | 43 |
| Find all structural reasons for rejecting an ordinary placement | [`Gati.obstruction`](../Panini/Whole/GatiErrors.lean) | 43 |
| Enumerate Vedic spans with the same lexical restrictions | [`Gati.vedic_iff`](../Panini/Whole/GatiVedic.lean) | 43 |
| Separate a gati-only intervener from the prefix that licenses two cases | [`Gati.Div.both_forms`](../Panini/Whole/GatiDiv.lean) | 57 |
| Recover all formal readings of a short-a address | [`Address.inverse`](../Panini/Whole/AddressReader.lean) | 9 |
| Initial high tone at all three numbers | [`Address.accent`](../Panini/Whole/AddressAccent.lean) | 10 |
| From calling a referent to a word with sentence accent | [`Calls.certified`](../Panini/Whole/AddressSentence.lean) | 15 |
| Sharp limit on effective-context histories | [`Calls.bound`](../Panini/Whole/AddressPaths.lean) | 3 |
| Every possible pitch from two tests of the left context | [`Calls.quick_iff`](../Panini/Whole/AddressQuick.lean) | 15 |
| When the visibility choice changes what is heard | [`Calls.contrast`](../Panini/Whole/AddressDifference.lean) | 15 |
| Derive weight from quantity and the actual right context | [`Pluta.weights`](../Panini/Whole/PlutaWeight.lean) | 4 |
| Distant call from word formation to the choice of a carrier | [`Pluta.certified`](../Panini/Whole/PlutaCall.lean) | 23 |
| When protraction erases a difference of pitch | [`Pluta.indistinguishable`](../Panini/Whole/PlutaAudible.lean) | 23 |
| Three morae without the split or its dependent glide | [`Pluta.timing`](../Panini/Whole/PlutaDuration.lean) | 26 |
| Interpret overlapping headings for an address | [`Headings.vocative`](../Panini/Whole/Headings.lean) | 4 |
| Interpret overlapping headings for finite-word lowering | [`Headings.finite`](../Panini/Whole/Headings.lean) | 4 |
| Left context before a nonvocative | [`Headings.ordinary`](../Panini/Whole/Headings.lean) | 3 |
| Full personal pronouns with three independently replayed edits | [`Personal.certified`](../Panini/Whole/PersonalWords.lean) | 23 |
| All suffix pairs that conceal differing pronoun stems | [`Personal.contact`](../Panini/Whole/PersonalComparison.lean) | 20 |
| All case ambiguities of independent full pronouns | [`Personal.sound`](../Panini/Whole/PersonalReader.lean) | 20 |
| Whole personal pronoun, its pitch and the short substitute | [`Clitic.certified`](../Panini/Whole/CliticSentence.lean) | 38 |
| All attainable pronoun spellings in any fixed context | [`Clitic.inventory`](../Panini/Whole/CliticGrid.lean) | 38 |
| At most three ordinary cells per spelling with context | [`Clitic.maximum`](../Panini/Whole/CliticCounts.lean) | 38 |
| Which object cases agree even in pitch | [`Clitic.common_output`](../Panini/Whole/CliticMotion.lean) | 42 |
| When all surface forms fail to distinguish different permissions | [`Clitic.same_language`](../Panini/Whole/CliticLanguage.lean) | 42 |
| Finite accent after visibility and competing protections | [`Tin.certified`](../Panini/Whole/TinSentence.lean) | 42 |
| When a blanket veto changes the observable pitches | [`Tin.distinguishes`](../Panini/Whole/TinVeto.lean) | 39 |
| Attached preverbs and the pitch of each group member | [`VerbalGroup.group`](../Panini/Whole/AccentSpan.lean) | 89 |
| When four accent histories give three different groups | [`VerbalGroup.exactly_three`](../Panini/Whole/GroupContrast.lean) | 46 |
| When competing readings survive the later group operations | [`VerbalGroup.audible_iff`](../Panini/Whole/GroupShift.lean) | 46 |
| Agreement, prefix identities and tone counts in three commands | [`VerbalGroup.Commands.alignment`](../Panini/Whole/AccentVerb.lean) | 108 |
| A unique lookup index for each correlated finite pitch pattern | [`CausalHi.retrieve`](../Panini/Whole/HiFast.lean) | 43 |
| An upper gap once one member has a fixed contour | [`CausalHi.gap_bound`](../Panini/Whole/HiBounds.lean) | 43 |
| All possible counts from retuning one fully flexible series | [`CausalHi.spectrum`](../Panini/Whole/HiSpectrum.lean) | 43 |
| Teasing and serious singular endings, junctions and accent | [`Manye.exact`](../Panini/Whole/ManyeRun.lean) | 56 |
| Ending-based participants can mask the special accent rule | [`Manye.identical`](../Panini/Whole/ManyeCompare.lean) | 56 |
| Conditions distinguishing the special rule on discourse participants | [`Manye.separates`](../Panini/Whole/ManyeCompare.lean) | 56 |
| Recover a joking or serious reading from two word forms | [`Manye.reads`](../Panini/Whole/ManyeRead.lean) | 56 |
| Pitch pairs for a finite group and its following noun | [`AfterVerb.outputs`](../Panini/Whole/GotraPair.lean) | 87 |
| A shared contour pair under two analyses of criticism | [`AfterVerb.recognition`](../Panini/Whole/GotraCensure.lean) | 87 |
| When the pitch sets match across two kinds of criticism | [`AfterVerb.languages`](../Panini/Whole/GotraCensure.lean) | 87 |
| From 26 compound endings through vetoes and stem change to pitch | [`Samasanta.derivation`](../Panini/Whole/EndingJoint.lean) | 38 |
| Exactly when source priority affects the compound | [`Samasanta.distinction`](../Panini/Whole/EndingOverlap.lean) | 31 |
| Two fixed rankings detect every change in the accented compound set | [`Samasanta.probe`](../Panini/Whole/EndingJoint.lean) | 38 |
| Direct praise by su or ati gives a bare compound and low pitch | [`Samasanta.praise_effect`](../Panini/Whole/EndingExamples.lean) | 38 |
| Whole-form doubling of a vocative and both expressive length rules | [`Echo.derivation`](../Panini/Whole/EchoCalls.lean) | 16 |
| Ordinary sentence accent cannot account for the second low copy | [`Echo.cause`](../Panini/Whole/EchoAddress.lean) | 16 |
| Exactly when the pair follows the inherited sentence-final rule | [`Echo.sentence`](../Panini/Whole/EchoDefault.lean) | 17 |
| At most one protraction of exactly three morae per repeated call | [`Echo.duration`](../Panini/Whole/EchoDuration.lean) | 21 |
| Overlap of length and pitch readings for differing attitudes | [`Echo.compare`](../Panini/Whole/EchoPitch.lean) | 19 |
| Recover phone spelling, stem, number and attitude with one replay | [`Echo.complete_reader`](../Panini/Whole/EchoAmbiguity.lean) | 19 |
| Check the realized metre from the actual internal repetition boundary | [`Verse.scansion`](../Panini/Whole/VerseLine.lean) | 12 |
| Count once to find every possible repetition site in order | [`Verse.identical`](../Panini/Whole/VersePositions.lean) | 12 |
| No further metrical repetition from any resulting scan | [`Verse.finished`](../Panini/Whole/VersePositions.lean) | 12 |
| When the two metrical readings differ about eligibility | [`Verse.disagreement`](../Panini/Whole/VerseTally.lean) | 12 |
| All pairs of distinct verse positions giving one spelling | [`Verse.ambiguity`](../Panini/Whole/VerseSpelling.lean) | 12 |
| One dependency controls optional repetition and the actual inflected noun | [`Pari.derivation`](../Panini/Whole/PariGrammar.lean) | 34 |
| Recover the original edge and noun history after erasing written boundaries | [`Pari.complete`](../Panini/Whole/PariReadback.lean) | 34 |
| Exactly which observations are added by independent recombination | [`Pari.spurious`](../Panini/Whole/PariProduct.lean) | 34 |
| The case and the particle count cannot both be ambiguous | [`Pari.exclusive`](../Panini/Whole/PariReadback.lean) | 24 |
| Sharp maximum of 24 analyses with a single free pari | [`Pari.one`](../Panini/Whole/PariSharp.lean) | 24 |
| Sharp maximum of four analyses with repeated pari | [`Pari.two`](../Panini/Whole/PariSharp.lean) | 24 |
| Competing ru observers classify the next edit on every ordinary onset and at pause | [`Ru.total`](../Panini/Whole/RuCompetition.lean) | 8 |
| Short as through glide treatments and seven grounds of preservation | [`Ru.sound_complete`](../Panini/Whole/RuGrammar.lean) | 24 |
| Exactly which observation sets identify every final-as policy behavior | [`Ru.necessary`](../Panini/Whole/RuData.lean) | 24 |
| Recover the unchanged body even with unknown visibility and priority | [`Ru.collision`](../Panini/Whole/RuExtract.lean) | 24 |
| Five ordinary noun candidates suffice before a known next word | [`Ru.Noun.inverse`](../Panini/Whole/RuInverse.lean) | 27 |
| Positive and contrasting role histories in a connected spelling | [`Ru.Noun.histories`](../Panini/Whole/RuTests.lean) | 34 |
| Pitch of the second adhas and preservation at the internal contact | [`Near.adhas`](../Panini/Whole/NearAdhas.lean) | 32 |
| Glides or hiatus and two edits to repeated adhas before a soft onset | [`Near.surface`](../Panini/Whole/NearBoundary.lean) | 36 |
| Exactly when a proximity phrase with accusative dependent is productive | [`Near.productive`](../Panini/Whole/NearGrammar.lean) | 41 |
| Identify the repeated adverb and recover the noun across both contacts | [`Near.inverse`](../Panini/Whole/NearInverse.lean) | 41 |
| Which licensed proximity readings with the same noun can share a spelling | [`Near.distinguish`](../Panini/Whole/NearMeaning.lean) | 41 |
| All contextual readings of a short-a stem with lexical visarga or a listed alternating stem | [`VisargaStem.every`](../Panini/Whole/VisargaStemContext.lean) | 10 |
| Complete proximity construction from supplied lexical visarga to all nominal readings | [`VisargaStem.Proximity.inverse`](../Panini/Whole/VisargaStemRecover.lean) | 41 |
| Submitted paths with lexical visarga replay against a case test at any positive compatible count | [`VisargaStem.follows`](../Panini/Whole/VisargaStemCase.lean) | 16 |
| Six replayable histories exactly at the supported dual in ābhyām in the wider reader | [`VisargaStem.sharp`](../Panini/Whole/VisargaStemBound.lean) | 10 |
| Exactly which observations are indispensable to distributive repetition | [`Vipsa.essential`](../Panini/Whole/VipsaCoverage.lean) | 4 |
| One singular realization repeated across a set of referents and joined to its predicate | [`Vipsa.productive`](../Panini/Whole/VipsaLanguage.lean) | 32 |
| One proposed cut for each pair of lengths recovers every realizable quality clause | [`Vipsa.whole`](../Panini/Whole/VipsaText.lean) | 32 |
| Arbitrarily many distinct subject stems attain the bound from the joined length | [`Vipsa.tight`](../Panini/Whole/VipsaText.lean) | 32 |
| An admissible visarga treatment must outrank every applicable competitor | [`Khar.maximal`](../Panini/Whole/KharWinner.lean) | 4 |
| Four contact types are necessary and sufficient to identify all ten sets of outputs | [`Khar.four`](../Panini/Whole/KharIdentify.lean) | 6 |
| The exact three-example minimum for positively identifiable visarga behaviors | [`Khar.sharp`](../Panini/Whole/KharThree.lean) | 6 |
| Forty combined behaviors at final as with four ranked visarga treatments | [`Khar.Edge.classes`](../Panini/Whole/KharBehavior.lean) | 30 |
| A minimal separating panel of six complete output lists across both stages | [`Khar.Edge.six`](../Panini/Whole/KharSix.lean) | 30 |
| Exactly sixteen combined behaviors can be forced by positive observations | [`Khar.Edge.exact_count`](../Panini/Whole/KharFive.lean) | 30 |
| The supplied adādi entry, live middle grounds, time and personal controller jointly select the active singular | [`Eti.eligible`](../Panini/Whole/EtiRequest.lean) | 14 |
| Grade of iṇ after śap has disappeared and the marked tip remains available | [`Eti.grade`](../Panini/Whole/EtiCore.lean) | 7 |
| All joint spans at short a and e for a governed motion root or an ordinary root | [`Eti.unique`](../Panini/Whole/EtiJunction.lean) | 2 |
| Recover the preverb from a complete prefixed eti word and check the entire path | [`Eti.inverse`](../Panini/Whole/EtiRead.lean) | 25 |
| A following ending can change without changing the previous consonant-initial contact | [`Approach.sameContact`](../Panini/Whole/ApproachStem.lean) | 30 |
| The shared action reading, actual noun histories and common agreement yield exactly the four grammatical words | [`Approach.audit`](../Panini/Whole/ApproachEvidence.lean) | 40 |
| Distribute one action over the targets and join the full sentence with all three licensed contacts | [`Approach.exact`](../Panini/Whole/ApproachSurface.lean) | 70 |
| Distinct spellings of one action clause and exact conditions for eight | [`Approach.count`](../Panini/Whole/ApproachGrammar.lean) | 70 |
| Every order visiting the n sites once yields the entire same language at final as | [`Line.all_orders`](../Panini/Whole/LineSchedule.lean) | 30 |
| Exact factorial multiplicity of each attainable unspaced spelling in arbitrary length runs | [`Line.per_word`](../Panini/Whole/LineFactorial.lean) | 30 |
| The exact number of texts and complete histories from the list of initial onsets | [`Line.line_counts`](../Panini/Whole/LineBound.lean) | 30 |
| Check a schedule and text from proposed stems through case selection and all boundary moves | [`Line.exact`](../Panini/Whole/LineCheck.lean) | 34 |
| Direct access by output index and edit order without exhaustive derivation search | [`Line.arbitrary`](../Panini/Whole/LineIndex.lean) | 30 |
| Arbitrarily many unchanged printed lines before the final change at pause | [`Line.invisible_run`](../Panini/Whole/LineWitness.lean) | 30 |
| Continuous primary actions with third singular endings, pitch and exterior degree | [`Nitya.exact`](../Panini/Whole/NityaGrammar.lean) | 40 |
| Exact range of episode counts for every compatible spelling and interval | [`Nitya.compatible`](../Panini/Whole/NityaDuration.lean) | 40 |
| Both endings of the second singular command of ṇīñ with four linked preverbs | [`Naya.exact`](../Panini/Whole/NayaGrammar.lean) | 42 |
| All compatible rule answers behind a written command | [`Naya.reading`](../Panini/Whole/NayaReader.lean) | 42 |
| Necessity of three isolated evidence tests even with adaptive observation | [`Naya.optimal`](../Panini/Whole/NayaAdaptive.lean) | 42 |
| Distributive commands with degree and singular case inside both copies | [`Adhya.exact`](../Panini/Whole/AdhyaDerive.lean) | 75 |
| Distinct alternatives from degree, voice and both nasal contacts | [`Adhya.number`](../Panini/Whole/AdhyaCount.lean) | 75 |
| All 72 joined texts, with an input witness for every spelling | [`Adhya.language_iff`](../Panini/Whole/AdhyaVocabulary.lean) | 75 |
| A short list of blocking targets for each impossible degree | [`Adhya.explains`](../Panini/Whole/AdhyaReport.lean) | 75 |
| Same-agent prior actions with recurrence, veto and all joined boundaries | [`Bhuj.exact`](../Panini/Whole/BhujGrammar.lean) | 51 |
| Distinct spellings as a power of five for fixed modifier chains | [`Bhuj.number`](../Panini/Whole/BhujCount.lean) | 51 |
| Recover the suffix and nasal choices directly from the joined string | [`Bhuj.reader`](../Panini/Whole/BhujRead.lean) | 51 |
| Recover every prior-action grouping at a unique rank from continuous text at the episode bound | [`Group.index_iff`](../Panini/Whole/GroupReplay.lean) | 51 |
| Construct a timed request for the selected grouping and verify its spelling | [`Group.replays`](../Panini/Whole/GroupReplay.lean) | 51 |
| A finite inverse for joined prior-action phrases with unrestricted episode counts | [`Loose.exact`](../Panini/Whole/LoosePlans.lean) | 51 |
| Every compatible count of earlier episodes from one string with no supplied roots or grouping | [`Loose.fast_iff`](../Panini/Whole/LooseFast.lean) | 51 |
| Build a concrete timed input with the requested episode count and replay it | [`Loose.sound`](../Panini/Whole/LooseReplay.lean) | 51 |
| Temporal or participant priority, two scopes of the closed-clause veto, and an explicit deferral outcome | [`FirstAction.exact`](../Panini/Whole/FirstAction.lean) | 52 |
| Precisely which ṇamul proposals distinguish the two veto policies | [`FirstAction.difference`](../Panini/Whole/FirstAction.lean) | 5 |
| From the meaning of bhuj to the middle or active third singular and its spelling | [`BhujVoice.exact`](../Panini/Whole/BhujVoice.lean) | 33 |
| Recover the initial bathing action and every subsequent modifier from a joined expression | [`Bath.reader`](../Panini/Whole/Bath.lean) | 54 |
| Choose ktvā or lyap from the compound, register and root through the final word pair | [`Lyap.derives_iff`](../Panini/Whole/Lyap.lean) | 31 |
| Resolve the stem before lyap and realize supported prefix contacts | [`GerundStem.words_iff`](../Panini/Whole/GerundStem.lean) | 7 |
| Distinguish four contexts of kṛ and retain the permitted first members and suffixes | [`FirstKrt.sound_complete`](../Panini/Whole/FirstKrt.lean) | 8 |
| Derive object and measure compounds with a recorded suffix source | [`ObjectKrt.complete`](../Panini/Whole/ObjectKrt.lean) | 10 |
| Insert the augment, lose the glide and check grading in the wetting example | [`ObjectKrt.wet_grade`](../Panini/Whole/ObjectKrt.lean) | 3 |
| Check the onset and loss of causative i before ṇamul | [`ObjectKrt.no_ni`](../Panini/Whole/ObjectKrt.lean) | 8 |
| Match the verb to its accompanying occurrence and construct the object compound | [`Samula.complete`](../Panini/Whole/Samula.lean) | 11 |
| Rank instruments and recover the inflected or compounded members with their verb | [`ToolKrt.run_iff`](../Panini/Whole/ToolKrt.lean) | 41 |
| Check five sources and the same-verb requirement before forming a compound | [`SameRoot.answers_iff`](../Panini/Whole/SameRoot.lean) | 8 |
| Resolve overlapping ṇamul grounds and possible compound structures | [`NearKrt.run_iff`](../Panini/Whole/NearKrt.lean) | 17 |
| Derive cases, repetition and compound options from separation, haste or interval evidence | [`RushKrt.complete`](../Panini/Whole/RushKrt.lean) | 35 |
| Retain the source and marker history for each suffix and structure | [`PairedKrt.run_iff`](../Panini/Whole/PairedKrt.lean) | 18 |
| Recover the one infinitive spelling from possibly overlapping grounds | [`CapacityTumun.words_iff`](../Panini/Whole/CapacityTumun.lean) | 18 |
| Resolve the role expressed by the head before inflecting an argument | [`KrtRole.words_iff`](../Panini/Whole/KrtRole.lean) | 34 |
| Determine when both dependents can surface together as genitives | [`KrtRole.double_words_iff`](../Panini/Whole/KrtRole.lean) | 34 |
| Apply copying, gender transfer and inflection to the selected singular forms | [`EkaCopy.complete`](../Panini/Whole/EkaCopy.lean) | 10 |
| Compare two routes for repeated qualities with a licensed first member | [`QualityCopy.sound_complete`](../Panini/Whole/QualityCopy.lean) | 11 |
| Derive both instrumental forms with and without repetition | [`EasyCopy.sound_complete`](../Panini/Whole/EasyCopy.lean) | 12 |
| Derive yathāyatham and dvandvam with neuter agreement | [`IdiomCopy.sound_complete`](../Panini/Whole/IdiomCopy.lean) | 12 |
| Derive accent from the same context that governs the prior actions | [`YadAccent.exact`](../Panini/Whole/YadAccent.lean) | 88 |
| Identify the finite bearer and the number of accent positions on the joined string | [`YadAccent.bearer`](../Panini/Whole/YadAccent.lean) | 82 |
| Build the compound site from actual particle and verb occurrences | [`GatiLyap.exact_run`](../Panini/Whole/GatiLyap.lean) | 43 |
| Predict precisely which pra and kṛ sequences survive through vrajati | [`Prakrtya.exact`](../Panini/Whole/Prakrtya.lean) | 73 |
| Check inherited nominal, feminine and principal conditions at any catalog location | [`Striya.site_iff`](../Panini/Whole/StriyaScope.lean) | 3 |
| Find the source of each initial feminine proposal and the correct underlying case slot | [`Striya.exact`](../Panini/Whole/StriyaSlot.lean) | 7 |
| Attach the case ending to each remaining body after a veto or a restoration | [`Striya.resolved`](../Panini/Whole/StriyaResolved.lean) | 12 |
| Follow the final affix of the age and lineage alternatives into the case inventory | [`Striya.age`](../Panini/Whole/StriyaResolved.lean) | 15 |
| Settle competing ṅīp, replacement and suppression histories on a single stem | [`VanStem.results`](../Panini/Whole/VanStem.lean) | 8 |
| Recover all and only the audible affix chains for a given age or descent reading | [`AgeStem.outcomes`](../Panini/Whole/AgeStem.lean) | 11 |
| Characterize the disagreements between the two school readings | [`AgeStem.school_split`](../Panini/Whole/AgeStem.lean) | 11 |
| Choose a feminine form after compound analysis, suppression and weak stem changes | [`DviguStem.complete`](../Panini/Whole/DviguStem.lean) | 20 |
| Connect a possession or wife reading to the licensed operation and resulting stem | [`WifeStem.complete`](../Panini/Whole/WifeStem.lean) | 14 |
| Trace ordinary and Vedic colour expressions to their vowel junctions | [`ColorStem.complete`](../Panini/Whole/ColorStem.lean) | 12 |
| Resolve the compound reading and realize the surviving feminine suffix | [`ClassStem.complete`](../Panini/Whole/ClassStem.lean) | 21 |
| Resolve the competing named and ordinary feminine endings for selected patronymics | [`NamedStem.complete`](../Panini/Whole/NamedStem.lean) | 10 |
| Choose the default or an exception and distinguish earlier loss from new loss | [`DefaultAn.derive_iff`](../Panini/Whole/DefaultAn.lean) | 11 |
| Identify exactly which gotra results can give both treatments in the next generation | [`Descendant.transmitted_iff`](../Panini/Whole/Descendant.lean) | 15 |
| Derive the licensed descendant stems and their recorded lineage histories | [`FamilyWomen.complete`](../Panini/Whole/FamilyWomen.lean) | 21 |
| Derive a kinship term after displacement of the ordinary suffix | [`KinName.exact`](../Panini/Whole/KinName.lean) | 10 |
| Derive the retained or elided constituents of the supported territorial names | [`RegionClan.forms`](../Panini/Whole/RegionClan.lean) | 7 |
| Select and treat a suffix in the readings for colour and time | [`DyeCalendar.complete`](../Panini/Whole/DyeCalendar.lean) | 24 |
| Keep each winning proposal for a grounded deity or collective reading | [`DeityGroup.effective`](../Panini/Whole/DeityGroup.lean) | 31 |
| Classify derivative outcomes under the study and title readings | [`SchoolStudy.effect_iff`](../Panini/Whole/SchoolStudy.lean) | 8 |
| Resolve the inherited and regional alternatives for locality and school | [`SchoolPlace.complete`](../Panini/Whole/SchoolPlace.lean) | 26 |
| Select regional suffixes from the lexical evidence for a place name | [`PlaceNames.derive_iff`](../Panini/Whole/PlaceNames.lean) | 12 |
| Resolve pronoun and time treatments on a shared analysis | [`TimeRegion.complete`](../Panini/Whole/TimeRegion.lean) | 17 |
| Choose the eligible suffix, replacement or loss for a source or birth reading | [`BirthPlace.complete`](../Panini/Whole/BirthPlace.lean) | 32 |
| Rank competing suffix sources for place of origin, residence or topic | [`Residence.complete`](../Panini/Whole/Residence.lean) | 38 |
| Derive transferred and title readings through lineage and loss | [`TransferName.sound_complete`](../Panini/Whole/TransferName.lean) | 19 |
| Select the effective derivative or loss for a food plant | [`Substances.complete`](../Panini/Whole/Substances.lean) | 12 |
| Carry fruit agreement into a proposed modifier path | [`Substances.adjective`](../Panini/Whole/Substances.lean) | 13 |
| Check a case expression and apply the work-related suffix or its deletion | [`SpecialWork.complete`](../Panini/Whole/SpecialWork.lean) | 48 |
| Realize the suffix of a supported occupation or habit | [`DutyName.complete`](../Panini/Whole/DutyName.lean) | 38 |
| Trace suitable and Vedic readings to their stem treatments | [`Worthy.complete`](../Panini/Whole/Worthy.lean) | 17 |
| Resolve the selected Vedic readings against ordinary alternatives and spell the stem | [`VedicName.complete`](../Panini/Whole/VedicName.lean) | 9 |
| Inherit the competing suffixes for benefit and resolve special lexical readings | [`BenefitName.complete`](../Panini/Whole/BenefitName.lean) | 17 |
| Retain exact price, unit, augment and loss histories | [`CoinPrice.complete`](../Panini/Whole/CoinPrice.lean) | 20 |
| Resolve a field, payment or measure through inherited price instructions | [`FieldPrice.outcomes_iff`](../Panini/Whole/FieldPrice.lean) | 16 |
| Distinguish reward, distance and fee readings on the same source | [`DistanceFee.complete`](../Panini/Whole/DistanceFee.lean) | 23 |
| Resolve age and duration readings with their time units | [`TimeUnit.sound_complete`](../Panini/Whole/TimeUnit.lean) | 12 |
| Determine what the governing event authorizes and realize the suffix | [`Occasion.complete`](../Panini/Whole/Occasion.lean) | 20 |
| Resolve qualities and offices through the final suffix choice | [`AbstractName.complete`](../Panini/Whole/AbstractName.lean) | 14 |
| Characterize simultaneous alternatives in the abstract use | [`AbstractName.pair_iff`](../Panini/Whole/AbstractName.lean) | 10 |
| Derive suffixes from field, road and related uses with selected edits | [`FieldUse.derivation_iff`](../Panini/Whole/FieldUse.lean) | 21 |
| Apply indeclinability and case loss after the selected terrain treatments | [`Terrain.outcomes`](../Panini/Whole/Terrain.lean) | 10 |
| Carry the quantity reading through designation and the first plural ending | [`Quantifier.complete`](../Panini/Whole/Quantifier.lean) | 16 |
| Recover exactly the ordinal stems allowed by the supplied analysis | [`Ordinal.stems_iff`](../Panini/Whole/Ordinal.lean) | 10 |
| Generate the surviving stems with their desire and related readings | [`Appetite.complete`](../Panini/Whole/Appetite.lean) | 21 |
| Trace an observation about a bearer to the suffix and the edited base | [`Possess.complete`](../Panini/Whole/Possess.lean) | 9 |
| Derive class and material alternatives with regional loss | [`TraitName.derive_iff`](../Panini/Whole/TraitName.lean) | 12 |
| Resolve selected ini alternatives and obligatory readings | [`ViniName.run_iff`](../Panini/Whole/ViniName.lean) | 12 |
| Recover the licensed isolated words from the pronoun and context | [`TimeWord.complete`](../Panini/Whole/TimeWord.lean) | 26 |
| Use spatial readings to derive case and number slots | [`DirectionWord.sound_complete`](../Panini/Whole/DirectionWord.lean) | 14 |
| Derive numerical shares and resolve distributive affixes | [`Shares.complete`](../Panini/Whole/Shares.lean) | 11 |
| Realize the exceptional bases of vowel-initial degree formations | [`BetterBase.forms_iff`](../Panini/Whole/BetterBase.lean) | 13 |
| Derive short names and evaluative alternatives on one base | [`ShortName.derive_iff`](../Panini/Whole/ShortName.lean) | 21 |
| Trace a selected comparison through the realized stem | [`Replica.answers`](../Panini/Whole/Replica.lean) | 19 |
| Derive the surviving group name with plural loss | [`Replica.collectives`](../Panini/Whole/Replica.lean) | 9 |
| Derive the specified partial or animal readings through actual noun inflection | [`DerivativeKa.words`](../Panini/Whole/DerivativeKa.lean) | 13 |
| Realize the selected manner treatments and changes of state | [`Manner.sound_complete`](../Panini/Whole/Manner.lean) | 6 |
| Resolve and realize compound endings under competing grounds | [`CompoundEnd.complete`](../Panini/Whole/CompoundEnd.lean) | 18 |
| Resolve the selected compound body terms and the contact within the last member | [`BodyEnd.results`](../Panini/Whole/BodyEnd.lean) | 7 |
| Determine when a compound takes the residual suffix or a prior treatment | [`FinalKap.complete`](../Panini/Whole/FinalKap.lean) | 21 |
| Realize four slots at pause after a surviving ṭāp | [`Striya.spell`](../Panini/Whole/StriyaRead.lean) | 21 |
| Prove the only collision of distinct slots in the four-form feminine reader | [`Striya.ambiguity`](../Panini/Whole/StriyaRead.lean) | 21 |
| Derive the nominative in rī on the unblocked ṛ-final branch | [`Striya.agentWords`](../Panini/Whole/StriyaAgent.lean) | 15 |
| Follow observed possession into feminine formation and the distinction between mat and vat | [`Gomati.exact`](../Panini/Whole/GomatiWord.lean) | 23 |
| Removing the u marker erases every reading along this derivation | [`Gomati.erasure`](../Panini/Whole/GomatiWord.lean) | 23 |
| Check the complete subject and predicate against one event and participant | [`Carrier.exact`](../Panini/Whole/CarrierClause.lean) | 100 |
| Count the sentences including register and show every output is distinct | [`Carrier.counts`](../Panini/Whole/CarrierCount.lean) | 100 |
| Recover the item and earlier-action suffix and test the entire input | [`Carrier.inverse`](../Panini/Whole/CarrierReader.lean) | 100 |
| Characterize every possible text in this construction by six exact spellings | [`Carrier.completeLanguage`](../Panini/Whole/CarrierReader.lean) | 100 |
| Resolve special titles and lexical class grounds against the first feminine grant | [`EarlyOverride.complete`](../Panini/Whole/EarlyOverride.lean) | 14 |
| Determine the licensed stem under the supplied school and body-part analysis | [`BodyStem.complete`](../Panini/Whole/BodyStem.lean) | 22 |
| Follow a genitive through maternal or earlier feminine history to the chosen stem | [`WomenAfter.complete`](../Panini/Whole/WomenAfter.lean) | 33 |
| Compare descent and evaluative readings before removing an eligible suffix | [`KulaAfter.exact`](../Panini/Whole/KulaAfter.lean) | 20 |
| Resolve professional and regional alternatives with visible derivational history | [`TradeDescent.sound_complete`](../Panini/Whole/TradeDescent.lean) | 23 |
| Use family rank and social evidence to determine the subsequent lineage result | [`HonorClan.derivation`](../Panini/Whole/HonorClan.lean) | 22 |
| Identify exactly which social and family histories admit both subsequent treatments | [`HonorClan.twin_iff`](../Panini/Whole/HonorClan.lean) | 22 |
| Compare naming a practice with studying a title | [`SchoolEntry.output_iff`](../Panini/Whole/SchoolEntry.lean) | 13 |
| Feed regional evidence to the inherited locality derivation | [`SchoolFrontier.complete`](../Panini/Whole/SchoolFrontier.lean) | 41 |
| Resolve temporal and northern readings from the linked case expression | [`NorthPlace.complete`](../Panini/Whole/NorthPlace.lean) | 30 |
| Select the surviving suffixes for further named towns and places | [`RankPlace.derive_iff`](../Panini/Whole/RankPlace.lean) | 32 |
| Extend the temporal alternatives with the spatial readings | [`MiddleRegion.complete`](../Panini/Whole/MiddleRegion.lean) | 26 |
| Compare origin, current home and allegiance under the supplied ancestry | [`BirthHome.complete`](../Panini/Whole/BirthHome.lean) | 44 |
| Carry earlier title and author evidence to the realized reading | [`AncientBook.sound_complete`](../Panini/Whole/AncientBook.lean) | 16 |
| Choose between a connection to an object or group and a material reading | [`Belonging.complete`](../Panini/Whole/Belonging.lean) | 15 |
| Derive the selected material and food changes with their register | [`GrainUse.complete`](../Panini/Whole/GrainUse.lean) | 20 |
| Follow the material, the new form and its further use through elision | [`MaterialUse.complete`](../Panini/Whole/MaterialUse.lean) | 32 |
| Follow a relation to the vehicle or load through the selected suffix | [`CartDuty.complete`](../Panini/Whole/CartDuty.lean) | 34 |
| Recover the appropriate derivative from case and affix evidence | [`WorthyUse.complete`](../Panini/Whole/WorthyUse.lean) | 17 |
| Resolve further Vedic readings through lexical and semantic evidence | [`VedicCurrent.complete`](../Panini/Whole/VedicCurrent.lean) | 17 |
| Realize the licensed Vedic place forms with their pitch | [`VedicCurrent.local_iff`](../Panini/Whole/VedicCurrent.lean) | 9 |
| Recover the ritual layer and the actual suppressed possessive | [`VedicCurrent.brick_iff`](../Panini/Whole/VedicCurrent.lean) | 4 |
| Carry the material reading into a price construction and trace the amount | [`MaterialUse.amount_complete`](../Panini/Whole/MaterialUse.lean) | 21 |
| Characterize both Kuru histories that can feed a later generation | [`TradeDescent.succession_progress`](../Panini/Whole/TradeDescent.lean) | 30 |
| Recover the source case and competing readings for one observed stem | [`WorthyUse.recover_iff`](../Panini/Whole/WorthyUse.lean) | 34 |
| Determine when a name and a study reading can yield the same result | [`SchoolEntry.coincidence_iff`](../Panini/Whole/SchoolEntry.lean) | 13 |
| Shared participant and finite verb across an arbitrary list of earlier actions | [`Trip.exact`](../Panini/Whole/TripClause.lean) | 126 |
| Recovery of the original three-word language with no intervening blocks | [`Trip.bare`](../Panini/Whole/TripClause.lean) | 126 |
| Recovering a whole trace from the sentence and the input | [`Trip.reader`](../Panini/Whole/TripReader.lean) | 126 |
| Distinct spellings with both register and repeated-action choices | [`Trip.count`](../Panini/Whole/TripCount.lean) | 126 |
| Agreement and temporal precedence of every individual episode | [`Trip.allAgents`](../Panini/Whole/TripCount.lean) | 126 |
| All possible episode totals given just the spelling and register | [`Trip.counts`](../Panini/Whole/TripReplay.lean) | 126 |
| Constructing a complete admissible input at every predicted size | [`Trip.sound`](../Panini/Whole/TripReplay.lean) | 126 |
| Selecting and changing the repeated portion of a prepared host | [`CopyStem.sound_complete`](../Panini/Whole/CopyStem.lean) | 12 |
| Recovering the host after reduplication | [`CopyStem.replay`](../Panini/Whole/CopyStem.lean) | 12 |
| Lexical alternatives before applying the perfect copy | [`PerfectBase.effective`](../Panini/Whole/PerfectBase.lean) | 9 |
| Voice and copying in the third singular perfect of hveñ | [`CallingBase.exact_trace`](../Panini/Whole/CallingBase.lean) | 22 |
| Disappearance of the competing ending site | [`CallingBase.lost_au_site`](../Panini/Whole/CallingBase.lean) | 10 |
| Effective base selection for motion and causation in six lexical entries | [`MotionBase.exact_forms`](../Panini/Whole/MotionBase.lean) | 16 |
| Causative forms of bhī and vi-smiṅ with their voice conditions | [`FearBase.exact`](../Panini/Whole/FearBase.lean) | 12 |
| Nominative histories and loss at pause | [`FinalLoss.exact`](../Panini/Whole/FinalLoss.lean) | 10 |
| Timing and insertion at a vowel followed by ch | [`TukJoin.complete`](../Panini/Whole/TukJoin.lean) | 8 |
| Marked yat, grade and contact for five transitive roots | [`SaleContact.complete`](../Panini/Whole/SaleContact.lean) | 11 |
| Alternative outcomes at iti with identical sounds | [`GradeContact.contrast`](../Panini/Whole/GradeContact.lean) | 5 |
| Case and number through the high-vowel contacts | [`DualVowel.sound_complete`](../Panini/Whole/DualVowel.lean) | 11 |
| Resolving competing contacts after go | [`CowJoin.join_iff`](../Panini/Whole/CowJoin.lean) | 8 |
| Protected vowels and alternatives before five following words | [`VerseJoin.realized`](../Panini/Whole/VerseJoin.lean) | 14 |
| Pitch of the derivative from prefixed kṝ | [`LexPitch.complete`](../Panini/Whole/LexPitch.lean) | 31 |
| Family names with or without an audible outer suffix | [`SuffixPitch.exact`](../Panini/Whole/SuffixPitch.lean) | 13 |
| Instrumental formation and the compound pitch veto | [`PitchControl.derive_iff`](../Panini/Whole/PitchControl.lean) | 15 |
| Ending history and subsequent lowering in context | [`EndingTone.surface`](../Panini/Whole/EndingTone.lean) | 53 |
| Last accents from competing stem histories | [`LastTone.run_iff`](../Panini/Whole/LastTone.lean) | 11 |
| Compound formation and preservation of the first accent | [`FirstTone.exact_run`](../Panini/Whole/FirstTone.lean) | 10 |
| Genitive formation and authority readings of pati | [`AgentTone.complete`](../Panini/Whole/AgentTone.lean) | 15 |
| Exceptional lexical accents against the compound default | [`GodsTone.run_iff`](../Panini/Whole/GodsTone.lean) | 29 |
| Resolving the particle and case before pitch assignment | [`GatiTone.exact_run`](../Panini/Whole/GatiTone.lean) | 71 |
| Object-conditioned aṇ and the joined primary accent | [`KeeperTone.run_iff`](../Panini/Whole/KeeperTone.lean) | 10 |
| Accent of pura names and regional derivation | [`CityTone.run_iff`](../Panini/Whole/CityTone.lean) | 34 |
| Directional compound formation and the surviving pitch | [`DirectionTone.complete`](../Panini/Whole/DirectionTone.lean) | 8 |
| Gender and shortening in the accent of śālā and kanthā | [`EndTone.exact`](../Panini/Whole/EndTone.lean) | 20 |
| Negative compound readings with a surviving accent | [`DenialTone.complete`](../Panini/Whole/DenialTone.lean) | 62 |
| Compound ending and pitch on two-member possessives | [`FaceTone.complete`](../Panini/Whole/FaceTone.lean) | 31 |
| Prefix pitch and its lexical veto | [`PrefixTone.complete`](../Panini/Whole/PrefixTone.lean) | 9 |
| Retaining or losing a locative with two analyses of bandha | [`KeptCase.run_iff`](../Panini/Whole/KeptCase.lean) | 12 |
| Ordering two members before final loss and retroflexion | [`KinJoin.run_iff`](../Panini/Whole/KinJoin.lean) | 16 |
| Feminines before bhāryā and degree suffixes | [`GenderJoin.sound_complete`](../Panini/Whole/GenderJoin.lean) | 53 |
| Additive numerals through ending loss and the genitive | [`NumberJoin.complete`](../Panini/Whole/NumberJoin.lean) | 13 |
| Instrumental participation to the contracted saha compound | [`HiddenJoin.exact_run`](../Panini/Whole/HiddenJoin.lean) | 8 |
| Vowel contact after a compound-ending veto | [`StudentJoin.complete`](../Panini/Whole/StudentJoin.lean) | 9 |
| Licensing the compound before changing pathin | [`RoadJoin.derivation_iff`](../Panini/Whole/RoadJoin.lean) | 15 |
| Vowel length feeding s and n changes | [`LengthJoin.surface_iff`](../Panini/Whole/LengthJoin.lean) | 10 |
| Case and augment priority before length and retroflexion | [`LongStem.words`](../Panini/Whole/LongStem.lean) | 14 |
| Nasal loss and surviving alternatives in finite and ktvā forms | [`LostNasal.words_iff`](../Panini/Whole/LostNasal.lean) | 29 |
| Case and prior expression through the two kṣi outcomes | [`LostCause.surface_iff`](../Panini/Whole/LostCause.lean) | 19 |
| Prohibition and sma in the choice of past augment | [`PastContext.result_iff`](../Panini/Whole/PastContext.lean) | 8 |
| Twelve present cells through optional stem changes | [`RootLoss.word_iff`](../Panini/Whole/RootLoss.lean) | 49 |
| Weak -an stems and eligibility of the actual following ending | [`WeakStem.derive_iff`](../Panini/Whole/WeakStem.lean) | 11 |
| Reading the actual neighbor or predicting the same initial sound | [`Agenda.visible`](../Panini/Whole/AgendaState.lean) | 44 |
| Each permitted edit leaves a complete reading possible | [`Agenda.progress`](../Panini/Whole/AgendaStrategy.lean) | 36 |
| Generation in every adaptive order agrees with the recursive grammar | [`Agenda.exact`](../Panini/Whole/AgendaRun.lean) | 51 |
| No repeated history even with an adaptive schedule | [`Agenda.once`](../Panini/Whole/AgendaUnique.lean) | 49 |
| The sentence and trace lists agree up to a permutation for every policy | [`Agenda.exchange`](../Panini/Whole/AgendaSentence.lean) | 102 |
| Same multiplicity and distinct sentences under every policy | [`Agenda.number`](../Panini/Whole/AgendaSentence.lean) | 126 |
| Exactly one step per block with immediate termination at the last | [`Agenda.steps`](../Panini/Whole/AgendaSentence.lean) | 36 |
| Agent and action suffixes through grade and vowel contact | [`YuVuStem.sound_complete`](../Panini/Whole/YuVuStem.lean) | 7 |
| Instrumentals of idam with and without the internal affix | [`CaseChoice.complete`](../Panini/Whole/CaseChoice.lean) | 35 |
| Neuter endings through actual final contact | [`NeuterEnd.sound_complete`](../Panini/Whole/NeuterEnd.lean) | 15 |
| Active plural directives for śru and su | [`VedicEnd.exact_run`](../Panini/Whole/VedicEnd.lean) | 10 |
| Masculine numeral genitives through accent, length and retroflexion | [`CountNum.words_iff`](../Panini/Whole/CountNum.lean) | 7 |
| Augment placement and nasal realization in labh | [`NasalPlace.paths_iff`](../Panini/Whole/NasalPlace.lean) | 22 |
| Participial theme and gender through nasal insertion and accent | [`PartNasal.derive_iff`](../Panini/Whole/PartNasal.lean) | 22 |
| Strong and oblique cells of sakhi and go | [`FriendStem.complete`](../Panini/Whole/FriendStem.lean) | 16 |
| Final long ṝ through contact with niṣṭhā | [`FinalR.exact_run`](../Panini/Whole/FinalR.lean) | 7 |
| Aorist substitution through iṭ and vowel grade | [`AccentIt.run_iff`](../Panini/Whole/AccentIt.lean) | 8 |
| Lexical blocking of iṭ followed by grade and contact | [`NisthaBlock.sound_complete`](../Panini/Whole/NisthaBlock.lean) | 14 |
| Direct kta and ktavatu with optional and blocked iṭ | [`SuffixIt.exact_output`](../Panini/Whole/SuffixIt.lean) | 10 |
| Desiderative iṭ and the fate of the repeated portion | [`SanIt.sound_complete`](../Panini/Whole/SanIt.lean) | 19 |
| Perfect second singular iṭ and word accent | [`ThalIt.complete`](../Panini/Whole/ThalIt.lean) | 9 |
| Middle endings for second-person īś and īḍ | [`VerbIt.forms_iff`](../Panini/Whole/VerbIt.lean) | 22 |
| Genitive and locative pronoun stems before their actual endings | [`DeicticStem.complete`](../Panini/Whole/DeicticStem.lean) | 15 |
| Descent and affix loss through initial strengthening | [`VrddhiStem.sound_complete`](../Panini/Whole/VrddhiStem.lean) | 20 |
| Geographic readings through strengthening and internal contact | [`EasternBase.run_iff`](../Panini/Whole/EasternBase.lean) | 36 |
| Joint deity names through member order and vowel junction | [`CompoundGrade.exact_join`](../Panini/Whole/CompoundGrade.lean) | 7 |
| Causatives of sphāy, śad and ruh in the third singular | [`FeminineGrade.exact`](../Panini/Whole/FeminineGrade.lean) | 4 |
| Motion and bending senses of vañc before ṇyat or anīyar | [`StopChange.complete`](../Panini/Whole/StopChange.lean) | 11 |
| Six present readings through stem changes and personal endings | [`PresentGrade.surface_iff`](../Panini/Whole/PresentGrade.lean) | 21 |
| Present and imperfect grade for yu and ūrṇu | [`WeakGrade.run_iff`](../Panini/Whole/WeakGrade.lean) | 20 |
| Short i and u stems in the dative and locative | [`ObliqueGrade.complete`](../Panini/Whole/ObliqueGrade.lean) | 13 |
| Third-person perfect grade and glide formation for seven roots | [`PerfectGrade.exact`](../Panini/Whole/PerfectGrade.lean) | 8 |
| Shortening of final ā and dental hardening | [`ShortContact.sound_complete`](../Panini/Whole/ShortContact.lean) | 13 |
| Consonant, grade and length exceptions on a derived copy | [`CopyChanges.sound_complete`](../Panini/Whole/CopyChanges.lean) | 19 |
| Comparing visibility of later operations in earlier accent decisions | [`EarlyPitch.derive_iff`](../Panini/Whole/EarlyPitch.lean) | 9 |
| Two final consonants with deletion and subsequent treatment | [`FinalCluster.exact`](../Panini/Whole/FinalCluster.lean) | 5 |
| Final consonants of dah, duh and druh at pause or before a stop | [`HardenStem.complete`](../Panini/Whole/HardenStem.lean) | 7 |
| Direct kta and ktavatu after chid, nud and mad | [`LostStop.exact_run`](../Panini/Whole/LostStop.lean) | 9 |
| Meanings of debt through the effective kta stem | [`DebtStem.sound_complete`](../Panini/Whole/DebtStem.lean) | 13 |
| Length in inflections of dhur and two bearer stems | [`LongFinal.exact_run`](../Panini/Whole/LongFinal.lean) | 45 |
| Final hi in replies and challenges | [`ReplyLength.complete`](../Panini/Whole/ReplyLength.lean) | 4 |
| Length for two linked singular imperatives | [`CallLength.complete`](../Panini/Whole/CallLength.lean) | 14 |
| Nasal treatments through visarga and subsequent contact | [`EarlyRu.sound_complete`](../Panini/Whole/EarlyRu.lean) | 11 |
| Nasal contact and optional augments across a boundary | [`JoinNasal.complete`](../Panini/Whole/JoinNasal.lean) | 7 |
| Lexical visarga before absolutives of kṛñ | [`LexVisarga.exact`](../Panini/Whole/LexVisarga.lean) | 62 |
| Intervening sounds in retroflexion before the locative plural | [`NamedRetro.history_iff`](../Panini/Whole/NamedRetro.lean) | 4 |
| Prefix and exception before skand | [`RootRetro.output_iff`](../Panini/Whole/RootRetro.lean) | 15 |
| Kinship and word contact in a genitive construction | [`WordRetro.readings_iff`](../Panini/Whole/WordRetro.lean) | 23 |
| Retroflexion vetoes on prefixed and repeated roots | [`VetoRetro.sound_complete`](../Panini/Whole/VetoRetro.lean) | 24 |
| Named nāsikā compounds and blocking sounds | [`NameN.exact_run`](../Panini/Whole/NameN.lean) | 19 |
| Four present cells of han with preverbs | [`VerbN.complete`](../Panini/Whole/VerbN.lean) | 33 |
| Retroflexion of n in prefixed anīyar forms | [`CompoundN.surface_iff`](../Panini/Whole/CompoundN.lean) | 7 |
| Consonant repetition after a vowel with school-specific choices | [`CopyStop.complete`](../Panini/Whole/CopyStop.lean) | 6 |
| Dental alternatives in ud with sthā or stambh | [`LastContact.sound_complete`](../Panini/Whole/LastContact.lean) | 6 |
| Inflecting ṣaṣ before a noun and resolving the dental contact | [`DentalJoin.complete`](../Panini/Whole/DentalJoin.lean) | 16 |
| Actual agent expression and case choice for each of two nominal occurrences | [`Sight.names`](../Panini/Whole/SightRoles.lean) | 17 |
| Two nouns and a present predicate with either participant as agent | [`Sight.exact`](../Panini/Whole/SightSentence.lean) | 36 |
| Both directions of admission for either role assignment | [`Sight.progress`](../Panini/Whole/SightSentence.lean) | 36 |
| Exactly which spellings allow the participants to exchange roles | [`Sight.reversal`](../Panini/Whole/SightRead.lean) | 36 |
| Different number categories force a unique agent | [`Sight.verb_decides`](../Panini/Whole/SightRead.lean) | 36 |
| Existence of an ambiguous sentence from the input alone | [`Sight.criterion`](../Panini/Whole/SightCriterion.lean) | 36 |
| Complete role ambiguity test after one successful reading | [`Sight.every`](../Panini/Whole/SightTest.lean) | 36 |
| Grade and cluster tests on kṛ and hṛ before three suffixes | [`VowelScope.complete`](../Panini/Whole/VowelScope.lean) | 14 |
| Protected final o and the contact before iti | [`ProtectedO.realized`](../Panini/Whole/ProtectedO.lean) | 10 |
| Ghu designation feeding the imperative before hi | [`GhuScope.sound_complete`](../Panini/Whole/GhuScope.lean) | 26 |
| Pronoun status into actual plural affix competition | [`PronounVeto.complete`](../Panini/Whole/PronounVeto.lean) | 17 |
| Optional designation and outer ending on a compound | [`OptionScope.complete`](../Panini/Whole/OptionScope.lean) | 22 |
| Replacement site in active blessings | [`TargetChoice.path_exact`](../Panini/Whole/TargetChoice.lean) | 11 |
| Visibility of the lost singular ending on ahan | [`InheritLoss.run_iff`](../Panini/Whole/InheritLoss.lean) | 16 |
| Patronymic scope and suffix loss | [`SpanChoice.complete`](../Panini/Whole/SpanChoice.lean) | 11 |
| Desiderative eligibility and the intervening material for eight roots | [`KitSan.run_iff`](../Panini/Whole/KitSan.lean) | 7 |
| Denial of kit and grade in seven seṭ pairings | [`KitBlock.forms_iff`](../Panini/Whole/KitBlock.lean) | 5 |
| Register and pitch exceptions in timed samples | [`AccentQuantity.complete`](../Panini/Whole/AccentQuantity.lean) | 7 |
| Eligibility of ati and nis compounds with long final members | [`StemEligibility.run_iff`](../Panini/Whole/StemEligibility.lean) | 5 |
| Two occurrences to a surviving dual across case rows | [`PairSurvivor.run_iff`](../Panini/Whole/PairSurvivor.lean) | 13 |
| Kinship and the odana exception through a surviving dual | [`FamilySurvivor.run_iff`](../Panini/Whole/FamilySurvivor.lean) | 7 |
| Five roots with prefix conditions and active or middle endings | [`PrefixVoice.run_iff`](../Panini/Whole/PrefixVoice.lean) | 24 |
| Third singular forms of kram and the role of its preverb | [`StrideVoice.exact`](../Panini/Whole/StrideVoice.lean) | 24 |
| Voice through paired finite endings for six roots | [`SanVoice.sound_complete`](../Panini/Whole/SanVoice.lean) | 22 |
| Future insertion and second-person endings | [`SpecialVoice.complete`](../Panini/Whole/SpecialVoice.lean) | 14 |
| Gender and stem designation through plural cells of śrī, bhrū and strī | [`StrongName.sound_complete`](../Panini/Whole/StrongName.lean) | 15 |
| Measure compounds through their initial sounds and case | [`MeasureJoin.complete`](../Panini/Whole/MeasureJoin.lean) | 9 |
| Boundary readings through a compound or separate ablative | [`LimitJoin.complete`](../Panini/Whole/LimitJoin.lean) | 27 |
| Descriptive kta compounds after case selection | [`PartJoin.sound_complete`](../Panini/Whole/PartJoin.lean) | 18 |
| Departure through ending loss or retention in compounds | [`SourceJoin.run_iff`](../Panini/Whole/SourceJoin.lean) | 16 |
| Comparison with a genitive through pitch selection | [`ChargeJoin.run_iff`](../Panini/Whole/ChargeJoin.lean) | 21 |
| Resolving mahat before the compound ending | [`PraiseJoin.exact_run`](../Panini/Whole/PraiseJoin.lean) | 34 |
| Half and genitive readings against the same whole | [`HalfJoin.derivation_iff`](../Panini/Whole/HalfJoin.lean) | 42 |
| Mutual combat through the surviving compound ending | [`BattleJoin.exact_run`](../Panini/Whole/BattleJoin.lean) | 9 |
| Svasti and ordinary blessings with four head lemmas | [`AddressCase.sound_complete`](../Panini/Whole/AddressCase.lean) | 8 |
| Genitive and locative of distinct individuals | [`SeparationCase.complete`](../Panini/Whole/SeparationCase.lean) | 11 |
| Lunar suffix loss through agreement and outer case | [`StarCase.complete`](../Panini/Whole/StarCase.lean) | 26 |
| Tree, grass and grain pairs through the choice of number | [`GroupCount.sound_complete`](../Panini/Whole/GroupCount.lean) | 11 |
| Gender and inflection of padma and śaṅkha | [`GroupGender.exact`](../Panini/Whole/GroupGender.lean) | 6 |
| Accusatives of simplex idam and etad with discourse evidence | [`EnaStem.complete`](../Panini/Whole/EnaStem.lean) | 8 |
| Substitution in han with and without āṅ | [`HanStem.sound_complete`](../Panini/Whole/HanStem.lean) | 16 |
| Effective plural descent names after suffix loss | [`LineageLoss.sound_complete`](../Panini/Whole/LineageLoss.lean) | 9 |
| Separate and coordinated descent names through affix loss | [`PairLoss.sound_complete`](../Panini/Whole/PairLoss.lean) | 22 |
| Third plural aorists through ending replacement and augment choice | [`SignLoss.run_iff`](../Panini/Whole/SignLoss.lean) | 16 |
| Retaining the outer ending on two indeclinable compound types | [`EndingLoss.complete`](../Panini/Whole/EndingLoss.lean) | 17 |
| Third-person middle forms of adhi with iṅ and a linked prohibition | [`StudyStem.output_iff`](../Panini/Whole/StudyStem.lean) | 16 |
| All lexical and role choices compatible with the three words | [`Hearing.recover`](../Panini/Whole/HearingParse.lean) | 36 |
| Exact inverse with no fixed dictionary or count bound | [`Hearing.complete`](../Panini/Whole/HearingReplay.lean) | 36 |
| Each possible pair of population sizes and its agent | [`Hearing.numbers`](../Panini/Whole/HearingReplay.lean) | 36 |
| Lexical restriction preserves precisely the intended analyses | [`Hearing.vocabulary`](../Panini/Whole/HearingDictionary.lean) | 36 |
| Which groups can be the agent in a given dictionary | [`Hearing.agents_iff`](../Panini/Whole/HearingDictionary.lean) | 36 |
| Testing the earlier feminine stem against independent evidence of skill or blessing | [`WishCompare.licenses`](../Panini/Whole/WishCompare.lean) | 17 |
| When the ordinary feminine survives alongside the exceptional one | [`WishCompare.separates`](../Panini/Whole/WishCompare.lean) | 17 |
| Lexical san and designation on gup and mān | [`AffixScope.sound_complete`](../Panini/Whole/AffixScope.lean) | 23 |
| Nominal wishes and object comparisons on short-a stems | [`DesireBase.outputs_iff`](../Panini/Whole/DesireBase.lean) | 6 |
| Five senses of taking and causative grah in the present | [`MakerBase.exact`](../Panini/Whole/MakerBase.lean) | 9 |
| Intensive designation through changes in the copy | [`IntenseBase.sound_complete`](../Panini/Whole/IntenseBase.lean) | 18 |
| Choosing the auxiliary in a third-person perfect | [`PerfectAux.exact`](../Panini/Whole/PerfectAux.lean) | 11 |
| Aorist priority for lip and sic | [`AoristStem.run_iff`](../Panini/Whole/AoristStem.lean) | 14 |
| Aorist endings for kṛñ and dṛ | [`AoristVeda.forms_iff`](../Panini/Whole/AoristVeda.lean) | 8 |
| Class choices on akṣū and takṣū in the present | [`DivStem.words_iff`](../Panini/Whole/DivStem.lean) | 43 |
| Thematic nasal choices in singular and dual forms | [`TanStem.forms_iff`](../Panini/Whole/TanStem.lean) | 21 |
| Object and instrument evidence in vah and sah | [`DutyStem.complete`](../Panini/Whole/DutyStem.lean) | 9 |
| Special environments and ordinary yat after vi-nī | [`DigStem.complete`](../Panini/Whole/DigStem.lean) | 6 |
| Object and conveyance readings of yuj and duh | [`FixedKrt.complete`](../Panini/Whole/FixedKrt.lean) | 8 |
| Loss of ā and insertion of yuk | [`AgentKrt.sound_complete`](../Panini/Whole/AgentKrt.lean) | 6 |
| Performance and wishes through the feminine vowel and four inflectional cells | [`WishKrt.sound_complete`](../Panini/Whole/WishKrt.lean) | 17 |
| The object of ā-hṛ through compound and vowel contact | [`GatherKrt.words_iff`](../Panini/Whole/GatherKrt.lean) | 11 |
| Seventeen object heads to a feminine stem | [`MakeKrt.sound_complete`](../Panini/Whole/MakeKrt.lean) | 13 |
| Fifteen noun and root pairs with subsequent shortening | [`BodyKrt.sound_complete`](../Panini/Whole/BodyKrt.lean) | 14 |
| Name and descriptive readings with gam | [`GoingKrt.complete`](../Panini/Whole/GoingKrt.lean) | 10 |
| Vedic vah through object evidence and grade | [`OfferingKrt.words_iff`](../Panini/Whole/OfferingKrt.lean) | 6 |
| Long ā before kvanip and vanip to the feminine form | [`LongKrt.sound_complete`](../Panini/Whole/LongKrt.lean) | 16 |
| Calls to soma sacrificers and sellers | [`PastKrt.sound_complete`](../Panini/Whole/PastKrt.lean) | 15 |
| Vedic past readings through contraction, insertion and length | [`HymnPast.sound_complete`](../Panini/Whole/HymnPast.lean) | 10 |
| Alternatives for past gam in a question | [`NearPast.surface_iff`](../Panini/Whole/NearPast.lean) | 20 |
| Direct present readings and participial outcomes | [`LivingKrt.derive_iff`](../Panini/Whole/LivingKrt.lean) | 9 |
| Habitual activity and competing stem choices | [`HabitKrt.sound_complete`](../Panini/Whole/HabitKrt.lean) | 5 |
| Seven present agent roots through insertion and pitch | [`FamiliarKrt.run_iff`](../Panini/Whole/FamiliarKrt.lean) | 8 |
| Markers to grade and pitch in bhī, īś and pis | [`MarkKrt.sound_complete`](../Panini/Whole/MarkKrt.lean) | 8 |
| Past and current states to case of the actor | [`StateKrt.sound_complete`](../Panini/Whole/StateKrt.lean) | 27 |
| Alternatives for a prospective arrival | [`FutureTime.complete`](../Panini/Whole/FutureTime.lean) | 19 |
| Five roots with optional preverbs through surface selection | [`ActionGhan.sound_complete`](../Panini/Whole/ActionGhan.lean) | 17 |
| Lexical competition in five masculine nominal analyses | [`JoinedGhan.sound_complete`](../Panini/Whole/JoinedGhan.lean) | 9 |
| Instrumental singular on four prefixed grah inputs | [`ActionName.sound_complete`](../Panini/Whole/ActionName.lean) | 29 |
| Instrument readings of gad, paṭh and kvaṇ | [`InstrumentName.sound_complete`](../Panini/Whole/InstrumentName.lean) | 25 |
| Genitive support and collection through inflection | [`MassName.sound_complete`](../Panini/Whole/MassName.lean) | 4 |
| Action and instrument contrasts on iṣu and yaj | [`DesireName.sound_complete`](../Panini/Whole/DesireName.lean) | 30 |
| Nine names and rāma through grade and case | [`QuestionName.sound_complete`](../Panini/Whole/QuestionName.lean) | 8 |
| Two nasal positions after su or dur | [`YucName.sound_complete`](../Panini/Whole/YucName.lean) | 12 |
| Objections to forecasts with middle labh | [`NearTime.sound_complete`](../Panini/Whole/NearTime.lean) | 16 |
| Linked sma and plural endings | [`RespectTime.trace_iff`](../Panini/Whole/RespectTime.lean) | 11 |
| Coordinated events through segmented stem and suffix | [`LinkedTime.trace_iff`](../Panini/Whole/LinkedTime.lean) | 10 |
| Yaj through voice and the Vedic endings | [`MoodEnding.complete`](../Panini/Whole/MoodEnding.lean) | 21 |
| Two active liṅ readings with counted controllers | [`MoodAugment.sound_complete`](../Panini/Whole/MoodAugment.lean) | 24 |
| An earlier replacement of khan rules out an optional later vowel | [`DigStem.displaced`](../Panini/Whole/DigStem.lean) | 4 |
| Agent choice from a sentence with two fixed referents | [`Series.clause`](../Panini/Whole/SeriesRead.lean) | 36 |
| All shared lexical pairs in a sequence of arbitrary length | [`Series.readings`](../Panini/Whole/SeriesRead.lean) | 36 |
| Exact sequences of agent positions with unknown nouns and populations | [`Series.complete`](../Panini/Whole/SeriesHistory.lean) | 36 |
| A shared pair exists exactly when the entire sequence can replay | [`Series.progress`](../Panini/Whole/SeriesHistory.lean) | 36 |
| Every lexical and directional explanation has concrete witnesses | [`Series.exact`](../Panini/Whole/SeriesTotal.lean) | 36 |
| Either forced or reversible at every position | [`Series.width`](../Panini/Whole/SeriesCount.lean) | 36 |
| The number of histories without enumerating the agent assignments | [`Series.fast`](../Panini/Whole/SeriesTotal.lean) | 36 |
| Inconsistent sequences have a witness of at most three clauses | [`Series.refute`](../Panini/Whole/SeriesShort.lean) | 36 |
| Exact count from the length and at most three observations | [`Series.count_all`](../Panini/Whole/SeriesShort.lean) | 36 |
| Honorific group and plural loss to four case histories | [`LineageHome.complete`](../Panini/Whole/LineageHome.lean) | 36 |
| Family evidence to accent and nominative agreement | [`FamilyPitch.sound_complete`](../Panini/Whole/FamilyPitch.lean) | 24 |
| Local adjective and gender inflection on village names | [`PlaceRead.sound_complete`](../Panini/Whole/PlaceRead.lean) | 41 |
| Territory readings of Pañcāla and Madra | [`RegionWord.complete`](../Panini/Whole/RegionWord.lean) | 43 |
| Shortening before bhāryā through nominative agreement | [`WomanStem.sound_complete`](../Panini/Whole/WomanStem.lean) | 60 |
| Actor evidence for past ās through two plural forms of strī | [`TwoWomen.sound_complete`](../Panini/Whole/TwoWomen.lean) | 40 |
| Family pair and the accusative demonstrative | [`BloodPair.exact`](../Panini/Whole/BloodPair.lean) | 12 |
| Plant group counts and case through word contact | [`GroupRole.sound_complete`](../Panini/Whole/GroupRole.lean) | 63 |
| The measured limit through the neuter ending | [`BoundRole.sound_complete`](../Panini/Whole/BoundRole.lean) | 33 |
| Past nud from the object to a compound | [`ObjectWord.sound_complete`](../Panini/Whole/ObjectWord.lean) | 37 |
| Cluster reduction at the boundary of two generated words | [`LastWord.sound_complete`](../Panini/Whole/LastWord.lean) | 27 |
| Drinking pā in nine cells before a neighbor | [`DrinkGrade.sound_complete`](../Panini/Whole/DrinkGrade.lean) | 74 |
| Prefix evidence and the voice of krīḍ through pause | [`StrideContact.exact`](../Panini/Whole/StrideContact.lean) | 51 |
| Deriving pratiśuśrūṣati when the first two root inventories are disjoint | [`VoicePrefix.sound_complete`](../Panini/Whole/VoicePrefix.lean) | 59 |
| Singular commands with a counted object | [`ImperativeEnd.words_iff`](../Panini/Whole/ImperativeEnd.lean) | 42 |
| Past context and the quotation boundary | [`PastReading.output_iff`](../Panini/Whole/PastReading.lean) | 23 |
| Actor case from the lexical choice of kṣita or kṣīṇa | [`LoanRole.sound_complete`](../Panini/Whole/LoanRole.lean) | 34 |
| Qualifier order and a name in the instrumental | [`NamedPair.sound_complete`](../Panini/Whole/NamedPair.lean) | 26 |
| Retroflexion after vi or pari with past skand | [`PrefixBlock.sound_complete`](../Panini/Whole/PrefixBlock.lean) | 37 |
| Vocative and particle boundaries before vowel-initial words | [`AddressEdge.checked`](../Panini/Whole/AddressEdge.lean) | 14 |
| The numeral prohibition cannot suppress a present participle | [`PartNasal.unblocked`](../Panini/Whole/PartNasal.lean) | 4 |
| The actual case of a herder in a construction about a cow | [`PassiveWitness.complete`](../Panini/Whole/PassiveWitness.lean) | 16 |
| An ordinary present or borrowed ending versus the perfect of vid | [`VidWitness.surface_iff`](../Panini/Whole/VidWitness.lean) | 4 |
| Allocation and recipient number through case realization | [`RecipientWitness.sound_complete`](../Panini/Whole/RecipientWitness.lean) | 7 |
| Four infinitives and their Vedic interpretation | [`VedaWitness.sound_complete`](../Panini/Whole/VedaWitness.lean) | 3 |
| Order in fire compounds and the resulting contact | [`OrderWitness.sound_complete`](../Panini/Whole/OrderWitness.lean) | 24 |
| Two ways to describe a female student and the evidence for effort | [`PresentWitness.derive_iff`](../Panini/Whole/PresentWitness.lean) | 18 |
| Three readings of sṛ with the form of a dependent | [`QuantityWitness.sound_complete`](../Panini/Whole/QuantityWitness.lean) | 24 |
| Measured products and material substitution on sahasra | [`MatterWitness.sound_complete`](../Panini/Whole/MatterWitness.lean) | 30 |
| A defect of a limb and attribution to its bearer | [`DativeWitness.complete`](../Panini/Whole/DativeWitness.lean) | 7 |
| An action repeated on four objects through nasal retroflexion | [`HabitWitness.sound_complete`](../Panini/Whole/HabitWitness.lean) | 17 |
| Vedic dāti and dhāti and the status of the sign | [`SignWitness.sound_complete`](../Panini/Whole/SignWitness.lean) | 45 |
| Forecasts for pac with a mixed calendar | [`ForecastWitness.complete`](../Panini/Whole/ForecastWitness.lean) | 2 |
| A single faulty recitation and repeated recitation | [`BenefitWitness.sound_complete`](../Panini/Whole/BenefitWitness.lean) | 13 |
| Worship and the case of its target | [`NounVerbWitness.sound_complete`](../Panini/Whole/NounVerbWitness.lean) | 13 |
| The disappearing affix in two Vedic uses of vah | [`EmptyWitness.run_iff`](../Panini/Whole/EmptyWitness.lean) | 5 |
| Spouse or deity in six direct cells | [`YaWitness.complete`](../Panini/Whole/YaWitness.lean) | 3 |
| Two sources of i in the middle aorist | [`AoristWitness.output_iff`](../Panini/Whole/AoristWitness.lean) | 4 |
| Lexical pitch before tatra or kva | [`PitchWitness.sound_complete`](../Panini/Whole/PitchWitness.lean) | 26 |
| An account of weaving after tantre | [`WeaveWitness.output_iff`](../Panini/Whole/WeaveWitness.lean) | 21 |
| A blessing and the form śatruhaḥ | [`SlayWitness.words_iff`](../Panini/Whole/SlayWitness.lean) | 7 |
| Case and connected pronunciation from the same counted controller | [`Quench.exact`](../Panini/Whole/QuenchRun.lean) | 84 |
| Which inputs have a joined predicate | [`Quench.progress`](../Panini/Whole/QuenchRun.lean) | 84 |
| Recovering a joined predicate and its two possible cues | [`Quench.restores`](../Panini/Whole/QuenchRead.lean) | 84 |
| All analyses of the joined unit and the two overt nouns | [`Quench.hear`](../Panini/Whole/QuenchRead.lean) | 84 |
| Every nonempty parse can be generated | [`Quench.complete`](../Panini/Whole/QuenchRead.lean) | 84 |
| Mixed histories with bare and joined predicates | [`Quench.transfer`](../Panini/Whole/QuenchSeries.lean) | 84 |
| Exact pairing without a pause flag or dictionary | [`Quench.all_pairs`](../Panini/Whole/QuenchSeries.lean) | 84 |
| When a sequence has any shared reading | [`Quench.recover`](../Panini/Whole/QuenchSeries.lean) | 84 |
| Exact count for mixtures of bare and joined words | [`Quench.fast`](../Panini/Whole/QuenchSeries.lean) | 36 |
| Identifying which affected part permits the instrumental | [`DativeWitness.recover_iff`](../Panini/Whole/DativeWitness.lean) | 8 |
| The action and enduring agent interpretations in the earlier test | [`QuantityWitness.agreement`](../Panini/Whole/QuantityWitness.lean) | 2 |
| Feminine ending and loss in the two readings of sūrya | [`YaWitness.losses`](../Panini/Whole/YaWitness.lean) | 2 |
| When recitation counts as doing something wrong again | [`BenefitWitness.ledger_agrees`](../Panini/Whole/BenefitWitness.lean) | 1 |
| When a stem vowel is lost while an augment survives | [`AoristWitness.loss_iff`](../Panini/Whole/AoristWitness.lean) | 1 |
| Two case decisions and two contacts in a continuous sentence | [`Liquid.exact`](../Panini/Whole/LiquidRun.lean) | 104 |
| The permitted inputs to the drinking construction | [`Liquid.progress`](../Panini/Whole/LiquidRun.lean) | 104 |
| The object form leaves gender unresolved | [`Liquid.genders`](../Panini/Whole/LiquidRun.lean) | 104 |
| All lexical and contextual inputs behind an unsegmented spelling | [`Liquid.recover`](../Panini/Whole/LiquidReplay.lean) | 104 |
| Construct a grammatical input from the spelling and either gender | [`Liquid.replay`](../Panini/Whole/LiquidReplay.lean) | 104 |
| Complete recognition without a proposed object or adverb | [`Liquid.all_genders`](../Panini/Whole/LiquidReplay.lean) | 104 |
| Which lexical choices are fixed by the complete spelling | [`Liquid.same`](../Panini/Whole/LiquidReplay.lean) | 104 |
| Exactly four distinct spellings for every admitted input | [`Liquid.four`](../Panini/Whole/LiquidReplay.lean) | 104 |
| Genitive measure and preservation of the first accent | [`MeasureTone.sound_complete`](../Panini/Whole/MeasureTone.lean) | 16 |
| Resemblance to either parent and genitive evidence | [`KinMeasure.run_iff`](../Panini/Whole/KinMeasure.lean) | 24 |
| Youth and qualification under two formation paths | [`YoungTone.exact_run`](../Panini/Whole/YoungTone.lean) | 10 |
| Pupil suffix loss and the order of school names | [`SchoolTone.complete`](../Panini/Whole/SchoolTone.lean) | 45 |
| Two high vowels across a glide or boundary | [`TurnTone.complete`](../Panini/Whole/TurnTone.lean) | 57 |
| Apposition, genitive and final nasal loss | [`GoldTone.run_iff`](../Panini/Whole/GoldTone.lean) | 27 |
| Genitive and vowel contraction before the accent of duty | [`DueTone.run_iff`](../Panini/Whole/DueTone.lean) | 18 |
| Region and genitive conditions in names of games | [`PlayTone.run_iff`](../Panini/Whole/PlayTone.lean) | 17 |
| Birth after twelve possible first members | [`RiderTone.sound_complete`](../Panini/Whole/RiderTone.lean) | 12 |
| Village resident and proprietor readings | [`HamletTone.run_iff`](../Panini/Whole/HamletTone.lean) | 15 |
| Ellipsis of miśra, vowel fusion and accent | [`WaterTone.complete`](../Panini/Whole/WaterTone.lean) | 12 |
| Direction and school evidence through the nominative | [`DirectionName.complete`](../Panini/Whole/DirectionName.lean) | 13 |
| Exclusion with pari or apa | [`MindTone.complete`](../Panini/Whole/MindTone.lean) | 30 |
| Praise and comparison in cloth compounds | [`ClothTone.spoken_iff`](../Panini/Whole/ClothTone.lean) | 7 |
| Genitive retention and the prohibition on a son compound | [`ChildTone.run_iff`](../Panini/Whole/ChildTone.lean) | 23 |
| Association and vowel loss in five Indra pairs | [`DivineTone.sound_complete`](../Panini/Whole/DivineTone.lean) | 12 |
| Pitch distinguishes overt and implicit mixture | [`MixedTone.complete`](../Panini/Whole/MixedTone.lean) | 8 |
| Three positions of an ordinal in a possessive compound | [`NameTone.sound_complete`](../Panini/Whole/NameTone.lean) | 25 |
| Two readings before vana and the spelling of its nasal | [`ForestTone.complete`](../Panini/Whole/ForestTone.lean) | 10 |
| Nominal prefix accent and a relational restriction | [`AbhiTone.sound_complete`](../Panini/Whole/AbhiTone.lean) | 8 |
| Possession, stem change and the pitch of saktha | [`ThighTone.complete`](../Panini/Whole/ThighTone.lean) | 25 |
| Instrumental of the means or mind before a past participle | [`BodyCase.run_iff`](../Panini/Whole/BodyCase.lean) | 35 |
| Retained case before a lexical name and the following vowel | [`DueCase.run_iff`](../Panini/Whole/DueCase.lean) | 10 |
| Locative retention in the description of birth | [`TimeBirth.complete`](../Panini/Whole/TimeBirth.lean) | 21 |
| Place and dye with the same feminine markers | [`GenderBase.sound_complete`](../Panini/Whole/GenderBase.lean) | 83 |
| Alternatives for the last member of suhṛdaya | [`HeartWord.complete`](../Panini/Whole/HeartWord.lean) | 52 |
| The role of water in a grinding construction | [`OneWord.sound_complete`](../Panini/Whole/OneWord.lean) | 44 |
| Night and the availability of nasal insertion | [`NightWord.outputs_iff`](../Panini/Whole/NightWord.lean) | 14 |
| Shared participation through naming and later contact | [`CompanionWord.exact_run`](../Panini/Whole/CompanionWord.lean) | 17 |
| Varying the number of courses in an altar | [`SacredLength.sound_complete`](../Panini/Whole/SacredLength.lean) | 31 |
| Keeping the genitive also activates the accent prohibition | [`ChildTone.retained_peak`](../Panini/Whole/ChildTone.lean) | 25 |
| Why the proposal for yuvan cannot license kumāra | [`YoungTone.no_yuvan`](../Panini/Whole/YoungTone.lean) | 1 |
| One valid clause without any supplied boundary | [`StreamCut.read`](../Panini/Whole/StreamCutFrame.lean) | 104 |
| Necessary and sufficient conditions on the two ends and the middle | [`StreamCut.frame`](../Panini/Whole/StreamCutFrame.lean) | 104 |
| How the spelling guard can mistake two clauses for one | [`StreamCut.append`](../Panini/Whole/StreamCutFrame.lean) | 104 |
| The interval between two different valid cuts can be read on its own | [`StreamCut.middle`](../Panini/Whole/StreamCutMiddle.lean) | 104 |
| Every ordered subset of permitted cuts gives a legal division | [`StreamCut.complete`](../Panini/Whole/StreamCutCount.lean) | 104 |
| The exact number of divisions without listing them | [`StreamCut.exact_count`](../Panini/Whole/StreamCutCount.lean) | 104 |
| How dictionary restrictions prevent accidental mergers | [`StreamCut.atomic`](../Panini/Whole/StreamCutMerge.lean) | 104 |
| Every indivisible reading must take every possible cut | [`StreamCut.finest`](../Panini/Whole/StreamCutFinest.lean) | 104 |
| The only possible dictionary division under a lexical restriction | [`StreamCut.unique`](../Panini/Whole/StreamCutBook.lean) | 104 |
| Bases shorter than twenty characters force the division | [`StreamCut.lengths`](../Panini/Whole/StreamCutBook.lean) | 104 |
| A long vowel exclusion that works without a length bound | [`StreamCut.alphabet`](../Panini/Whole/StreamCutBook.lean) | 104 |
| A two-entry dictionary at the threshold that loses uniqueness | [`StreamCut.limit`](../Panini/Whole/StreamCutBook.lean) | 104 |
| Bearer change and the nine present cells for color | [`AgentWish.sound_complete`](../Panini/Whole/AgentWish.lean) | 15 |
| Internal objects and the shape of the denominative | [`MouthVerb.sound_complete`](../Panini/Whole/MouthVerb.lean) | 18 |
| Incidental objects and identity of the bearer | [`ChangeVerb.words_iff`](../Panini/Whole/ChangeVerb.lean) | 24 |
| Retaining or losing āya with a feminine action suffix | [`YakVerb.sound_complete`](../Panini/Whole/YakVerb.lean) | 25 |
| Weight after insertion and a blocked perfect | [`PerfectAm.output_iff`](../Panini/Whole/PerfectAm.lean) | 26 |
| Prefixed and bare śliṣ in the active aorist | [`WitnessKsa.run_iff`](../Panini/Whole/WitnessKsa.lean) | 14 |
| Desire and repetition in the middle aorist of kam | [`WitnessCan.output_iff`](../Panini/Whole/WitnessCan.lean) | 33 |
| Five root endings and a past event | [`WitnessAn.output_iff`](../Panini/Whole/WitnessAn.lean) | 24 |
| Two choices for the object-like agent | [`ActObject.complete`](../Panini/Whole/ActObject.lean) | 21 |
| Implicit cause and passive in the plural present | [`BanTheme.words_iff`](../Panini/Whole/BanTheme.lean) | 24 |
| One or two objects and a restriction on yam or gam | [`LipYat.complete`](../Panini/Whole/LipYat.lean) | 12 |
| Timing distinguishes upasaryā from upasāryā | [`KillingYat.complete`](../Panini/Whole/KillingYat.lean) | 11 |
| Choosing the form of transitive mṛj | [`CleanYa.complete`](../Panini/Whole/CleanYa.lean) | 13 |
| Competing prefixes in a Vedic taking construction | [`RiverYa.complete`](../Panini/Whole/RiverYa.lean) | 51 |
| Brick and object evidence for unprefixed ciñ | [`AltarYa.complete`](../Panini/Whole/AltarYa.lean) | 35 |
| Descriptive and naming uses of vijighra | [`GivingStem.sound_complete`](../Panini/Whole/GivingStem.lean) | 17 |
| Two occupational stems through a further feminine choice | [`SingerStem.sound_complete`](../Panini/Whole/SingerStem.lean) | 19 |
| An internal ending disappears before the change of ā | [`StandingKrt.sound_complete`](../Panini/Whole/StandingKrt.lean) | 47 |
| An object or anterior ādāya before ṭa | [`AlmsKrt.sound_complete`](../Panini/Whole/AlmsKrt.lean) | 27 |
| The type of bearer in lifting with hṛ | [`FruitKrt.sound_complete`](../Panini/Whole/FruitKrt.lean) | 16 |
| A live theme prevents the wrong grade of tud | [`BankKrt.sound_complete`](../Panini/Whole/BankKrt.lean) | 19 |
| The case of vāc in two readings of yam | [`SilentKrt.sound_complete`](../Panini/Whole/SilentKrt.lean) | 20 |
| How an erased cvi can change an instrument form | [`ChangeKrt.sound_complete`](../Panini/Whole/ChangeKrt.lean) | 14 |
| Milk and wish through kap and ṭāp | [`FoodKrt.words_iff`](../Panini/Whole/FoodKrt.lean) | 13 |
| The sound of an animal and pitch of the resulting comparison | [`OpinionKrt.sound_complete`](../Panini/Whole/OpinionKrt.lean) | 5 |
| The hand line and the locative of patighnī | [`OmenKrt.sound_complete`](../Panini/Whole/OmenKrt.lean) | 33 |
| Censure and a protected vowel in three object constructions | [`CensureKrt.sound_complete`](../Panini/Whole/CensureKrt.lean) | 25 |
| The effect of inserted t in the instrumental of rājakṛtvan | [`RoyalPast.sound_complete`](../Panini/Whole/RoyalPast.lean) | 26 |
| A Vedic participle and its governed object | [`PerfectPast.sound_complete`](../Panini/Whole/PerfectPast.lean) | 33 |
| Recollection and alternatives for a shared past event | [`RecalledPast.surface_iff`](../Panini/Whole/RecalledPast.lean) | 26 |
| Nanu or separate particles before a first-person report | [`EarlierParticle.surface_iff`](../Panini/Whole/EarlierParticle.lean) | 17 |
| Praise, case and word contact for arh | [`PraiseKrt.sound_complete`](../Panini/Whole/PraiseKrt.lean) | 22 |
| Feminine agents with a preceding word | [`WantKrt.sound_complete`](../Panini/Whole/WantKrt.lean) | 30 |
| Presence of pra and the feminine form of ju | [`FeelingKrt.sound_complete`](../Panini/Whole/FeelingKrt.lean) | 20 |
| Velar and palatal endings in svapnaj and tṛṣṇaj | [`SleepKrt.sound_complete`](../Panini/Whole/SleepKrt.lean) | 8 |
| Agent or means at a word boundary for pavitra | [`SacredKrt.sound_complete`](../Panini/Whole/SacredKrt.lean) | 37 |
| Exact division counts for arbitrary dictionaries | [`StreamCut.counted`](../Panini/Whole/StreamCutTable.lean) | 104 |
| Retrieving any allowed division by its position | [`StreamCut.reachable`](../Panini/Whole/StreamCutIndex.lean) | 104 |
| When the table agrees with the unique reader | [`StreamCut.clean`](../Panini/Whole/StreamCutIndex.lean) | 104 |
| Unique division when the lengths of object bases differ by at most eighteen | [`StreamCut.forced`](../Panini/Whole/StreamCutWidth.lean) | 104 |
| Two divisions at a length difference of nineteen | [`StreamCut.band_limit`](../Panini/Whole/StreamCutWidth.lean) | 104 |
| Recovering every division for one fixed object even when the base conceals joins | [`StreamCut.singleton`](../Panini/Whole/StreamCutWidth.lean) | 104 |
| A noun in a triple determines how to split the continuous spelling | [`Tied.align`](../Panini/Whole/TiedRoot.lean) | 104 |
| Joint explanations from two different forward grammars | [`Tied.exact`](../Panini/Whole/TiedRead.lean) | 106 |
| All explanations for one noun position share the breaks | [`Tied.determined`](../Panini/Whole/TiedRead.lean) | 106 |
| Counting explanations without listing histories | [`Tied.counted`](../Panini/Whole/TiedCount.lean) | 36 |
| Inconsistent observations need at most three triples to witness the contradiction | [`Tied.refute`](../Panini/Whole/TiedCount.lean) | 106 |
| Allowing either noun to occur in the other text | [`Tied.found`](../Panini/Whole/TiedChoices.lean) | 106 |
| Counting both positions of the shared noun | [`Tied.total_eq`](../Panini/Whole/TiedChoices.lean) | 36 |
| At most two candidate divisions suffice across both positions | [`Tied.covers`](../Panini/Whole/TiedChoices.lean) | 106 |
| When both positions must agree on the breaks | [`Tied.narrow`](../Panini/Whole/TiedChoices.lean) | 106 |
| Surviving endings and length in five feminine kinship words | [`LengthCase.sound_complete`](../Panini/Whole/LengthCase.lean) | 15 |
| One earlier action through optional insertion and nasal contact | [`VerbalLength.words_iff`](../Panini/Whole/VerbalLength.lean) | 15 |
| The relation of an instrument or support to the stem of rañj | [`ColourNasal.sound_complete`](../Panini/Whole/ColourNasal.lean) | 16 |
| Timing of replacement in śādhi and jahi | [`TeacherNasal.sound_complete`](../Panini/Whole/TeacherNasal.lean) | 18 |
| Personal or impersonal readings in the present of jan | [`StretchNasal.sound_complete`](../Panini/Whole/StretchNasal.lean) | 23 |
| An indexed cause and two Vedic agent forms | [`KinNasal.derive_iff`](../Panini/Whole/KinNasal.lean) | 19 |
| Causative evidence distinguishing dāpya and deya | [`CausativeY.sound_complete`](../Panini/Whole/CausativeY.lean) | 12 |
| An unfulfilled wish and the endings of five roots | [`GhuElide.sound_complete`](../Panini/Whole/GhuElide.lean) | 27 |
| Two treatments of s in benedictive endings | [`GhuElide.agreement`](../Panini/Whole/GhuElide.lean) | 1 |
| Prefix and agent identity in the dual before a glide | [`ExpandY.sound_complete`](../Panini/Whole/ExpandY.lean) | 16 |
| A rain compound restores a prohibited glide | [`RainGlide.sound_complete`](../Panini/Whole/RainGlide.lean) | 13 |
| Mental state and instrument in the causative of duṣ | [`CauseLoss.sound_complete`](../Panini/Whole/CauseLoss.lean) | 23 |
| Object gender and the stem change in dviṣantapa | [`CoverLoss.sound_complete`](../Panini/Whole/CoverLoss.lean) | 33 |
| Directives and the choices of hāk in two numbers | [`LeaveStem.sound_complete`](../Panini/Whole/LeaveStem.lean) | 45 |
| Second singular perfects with competing contractions | [`PerfectLoss.output_iff`](../Panini/Whole/PerfectLoss.lean) | 25 |
| The foot of a possessive compound in five case and number slots | [`VasuLoss.complete`](../Panini/Whole/VasuLoss.lean) | 12 |
| Directional stems and the three dative endings | [`SelfLoss.complete`](../Panini/Whole/SelfLoss.lean) | 26 |
| A day alone or as the second member of a numerical compound | [`DayLoss.complete`](../Panini/Whole/DayLoss.lean) | 27 |
| Degree and the treatment of the adjective base | [`MostLoss.words_iff`](../Panini/Whole/MostLoss.lean) | 10 |
| Genitive relation and the interpretation of brahman | [`BrahmaLoss.complete`](../Panini/Whole/BrahmaLoss.lean) | 15 |
| A name and an action from svan or dhvan | [`NameAugment.sound_complete`](../Panini/Whole/NameAugment.lean) | 35 |
| The readings of an act of honour with apa | [`HonourAugment.sound_complete`](../Panini/Whole/HonourAugment.lean) | 32 |
| Vowel length in the middle aorist of vṛṅ and smṛ | [`LongAugment.output_iff`](../Panini/Whole/LongAugment.lean) | 20 |
| Greed and the prior action of lubh | [`SplitAugment.sound_complete`](../Panini/Whole/SplitAugment.lean) | 14 |
| Two future stems with competing insertion rules | [`VedicAugment.sound_complete`](../Panini/Whole/VedicAugment.lean) | 24 |
| Endings of rud in two tenses | [`RudAugment.sound_complete`](../Panini/Whole/RudAugment.lean) | 23 |
| Masculine and neuter singulars of adas | [`FarPronoun.complete`](../Panini/Whole/FarPronoun.lean) | 37 |
| Causative insertions after a changed root | [`BornGrade.sound_complete`](../Panini/Whole/BornGrade.lean) | 12 |
| Four feminine stems and size-based ka | [`EarlyAp.complete`](../Panini/Whole/EarlyAp.lean) | 40 |
| The same reduplicated base from ji and jyā | [`PalatalGrade.sound_complete`](../Panini/Whole/PalatalGrade.lean) | 25 |
| A preverb and the instrumental singular | [`RitualGrade.complete`](../Panini/Whole/RitualGrade.lean) | 33 |
| Feminine ordinals in a dative construction | [`CallGrade.sound_complete`](../Panini/Whole/CallGrade.lean) | 21 |
| A compound with śvan under two secondary readings | [`DogGrade.complete`](../Panini/Whole/DogGrade.lean) | 42 |
| Years until an event or the duration of work | [`YearGrade.sound_complete`](../Panini/Whole/YearGrade.lean) | 23 |
| Competing sites of strengthening in negative compounds | [`HalfGrade.sound_complete`](../Panini/Whole/HalfGrade.lean) | 21 |
| Present singular and plural of mīñ after pra | [`ClassGrade.sound_complete`](../Panini/Whole/ClassGrade.lean) | 26 |
| The effect of a linked sma on the finite stem | [`AwakeGrade.surface_iff`](../Panini/Whole/AwakeGrade.lean) | 30 |
| Whether a vowel is still available for strengthening after loss | [`CausativeY.priority`](../Panini/Whole/CausativeY.lean) | 10 |
| An outer suffix reverses the earlier vowel change | [`CoverLoss.shortening`](../Panini/Whole/CoverLoss.lean) | 6 |
| All and only the cuts matching every change on a single span | [`Snapshot.exact`](../Panini/Whole/SnapshotView.lean) | 3 |
| When a physical history can be read at one cut | [`Snapshot.possible`](../Panini/Whole/SnapshotView.lean) | 3 |
| Two edits that refute the single-cut reading | [`Snapshot.reject`](../Panini/Whole/SnapshotOrder.lean) | 3 |
| A sufficient condition in textual order without visibility exceptions | [`Snapshot.ordered`](../Panini/Whole/SnapshotOrder.lean) | 3 |
| Three observers of one onset after ud | [`Snapshot.three`](../Panini/Whole/SnapshotContact.lean) | 4 |
| Recovering all outputs after optional consonant loss from different historical views | [`Snapshot.replay`](../Panini/Whole/SnapshotContact.lean) | 6 |
| The limit of a single cut for the named ru exceptions | [`Snapshot.obstruction`](../Panini/Whole/SnapshotRu.lean) | 3 |
| A licensed u replacement and an incompatible observation | [`Snapshot.event`](../Panini/Whole/SnapshotRu.lean) | 8 |
| The instrumental of an abundance adjective with Vedic anaṅ | [`EndNames.complete`](../Panini/Whole/EndNames.lean) | 20 |
| Swallowing with ni in two constructions | [`EndKrp.sound_complete`](../Panini/Whole/EndKrp.lean) | 22 |
| A shared intention and the consonants of naddhum | [`EndNah.sound_complete`](../Panini/Whole/EndNah.lean) | 11 |
| Competing changes in past participles before pause | [`EndCluster.sound_complete`](../Panini/Whole/EndCluster.lean) | 14 |
| The different clusters of śuṣ and tuṣ through inflection | [`EndDry.sound_complete`](../Panini/Whole/EndDry.lean) | 12 |
| Known or found in the past participle of vid | [`EndKnown.sound_complete`](../Panini/Whole/EndKnown.lean) | 26 |
| A Vedic form in an invocation and before a dental | [`EndInvocation.sound_complete`](../Panini/Whole/EndInvocation.lean) | 22 |
| The understood addressee and the past of cakās | [`EndPerson.sound_complete`](../Panini/Whole/EndPerson.lean) | 24 |
| Relative pitch and length in a Vedic question | [`EndQuestion.sound_complete`](../Panini/Whole/EndQuestion.lean) | 6 |
| Distributive and independent repetitions of kim | [`SibilantTwin.sound_complete`](../Panini/Whole/SibilantTwin.lean) | 20 |
| Six before the next word in two sound environments | [`SibilantStop.sound_complete`](../Panini/Whole/SibilantStop.lean) | 20 |
| Counted repetition before a verb or inside a compound | [`SibilantTime.sound_complete`](../Panini/Whole/SibilantTime.lean) | 16 |
| Retained case endings before pṛṣṭha | [`SibilantPlace.sound_complete`](../Panini/Whole/SibilantPlace.lean) | 12 |
| Two causative desideratives through a second sibilant | [`SibilantDesire.sound_complete`](../Panini/Whole/SibilantDesire.lean) | 29 |
| Water as location or participant in a clause with syand | [`SibilantMotion.sound_complete`](../Panini/Whole/SibilantMotion.lean) | 30 |
| An expression of fear inside or outside a compound | [`SibilantSense.sound_complete`](../Panini/Whole/SibilantSense.lean) | 31 |
| Retained locatives and the sibilant in two names | [`SibilantName.sound_complete`](../Panini/Whole/SibilantName.lean) | 25 |
| Gold, heating and repeated action with nis | [`SibilantHeat.sound_complete`](../Panini/Whole/SibilantHeat.lean) | 16 |
| A regional name and the act of drinking milk | [`RetroCountry.sound_complete`](../Panini/Whole/RetroCountry.lean) | 36 |
| The effect of a preverb on two numbers in kvip | [`RetroAction.sound_complete`](../Panini/Whole/RetroAction.lean) | 15 |
| Adjacent l or h after a final consonant change | [`RetroContact.sound_complete`](../Panini/Whole/RetroContact.lean) | 14 |
| An additional Vedic option or another ground for the same spelling | [`SibilantVeto.sound_complete`](../Panini/Whole/SibilantVeto.lean) | 17 |
| Both selected signs start with y so neither permits the vowel-initial alternative | [`EndKrp.no_variation`](../Panini/Whole/EndKrp.lean) | 1 |
| When a Vedic exception gives an additional word | [`SibilantVeto.two_iff`](../Panini/Whole/SibilantVeto.lean) | 17 |
| How the role of water reaches the initial consonant | [`SibilantMotion.sharp_iff`](../Panini/Whole/SibilantMotion.lean) | 22 |
| Historical readings from local replacements checked at their actual offsets | [`Overlay.view_iff`](../Panini/Whole/OverlayHistory.lean) | 3 |
| Two events witness inconsistent visibility after validating the whole history | [`Overlay.clash`](../Panini/Whole/OverlayHistory.lean) | 3 |
| Three possible views of two nested changes with arbitrary surrounding sounds | [`Overlay.all_views`](../Panini/Whole/OverlayContact.lean) | 3 |
| Read and spell each accepted contact from the history of overlapping replacements | [`Overlay.replay`](../Panini/Whole/OverlayReplay.lean) | 17 |
| Characterizing the valid requests for the junction checker | [`Overlay.progress`](../Panini/Whole/OverlayReplay.lean) | 17 |
| The duration of a strengthened vowel before a place-name suffix | [`BasisGrade.sound_complete`](../Panini/Whole/BasisGrade.lean) | 12 |
| Articulation selects the nasal in the two outputs of vañc | [`BasisKin.sound_complete`](../Panini/Whole/BasisKin.lean) | 14 |
| Particle provenance before a Vedic vowel junction | [`BasisPause.sound_complete`](../Panini/Whole/BasisPause.lean) | 6 |
| The meaning of optionality in a pronoun exception | [`BasisChoice.complete`](../Panini/Whole/BasisChoice.lean) | 8 |
| Verifying sound positions in the formation of the third ordinal | [`BasisSam.sound_complete`](../Panini/Whole/BasisSam.lean) | 23 |
| Locating the nasal inside an unsplit root | [`BasisPlace.path_iff`](../Panini/Whole/BasisPlace.lean) | 19 |
| The short substitute in two direct neuter cases | [`BasisMatch.sound_complete`](../Panini/Whole/BasisMatch.lean) | 17 |
| The old form and the changed glide at a copying site | [`BasisCopy.sound_complete`](../Panini/Whole/BasisCopy.lean) | 8 |
| Locating the final window in an imitation of a sound | [`BasisEdge.sound_complete`](../Panini/Whole/BasisEdge.lean) | 7 |
| A deleted intensive suffix and the site of a later grade | [`BasisLoss.sound_complete`](../Panini/Whole/BasisLoss.lean) | 26 |
| An absent affix and a deleted affix in a copying construction | [`BasisAbsent.sound_complete`](../Panini/Whole/BasisAbsent.lean) | 19 |
| Which t is adjacent to d in a past formation with ktavatu | [`BasisWindow.sound_complete`](../Panini/Whole/BasisWindow.lean) | 13 |
| From selected case grounds to nominal histories with a known count | [`CellEvidence.recovered`](../Panini/Whole/CellEvidenceGate.lean) | 28 |
| Inferring case and number from a headword and its observed spelling | [`CellEvidence.exact`](../Panini/Whole/CellEvidenceRead.lean) | 28 |
| The four possible pairs of readings after applying the context | [`CellEvidence.four`](../Panini/Whole/CellEvidenceRead.lean) | 18 |
| Two surviving cells at most | [`CellEvidence.bound`](../Panini/Whole/CellEvidenceRead.lean) | 18 |
| The lexical exception to recovering the number uniquely | [`CellEvidence.number`](../Panini/Whole/CellEvidenceNumber.lean) | 28 |
| A distance reference narrows the readings of pathaḥ | [`CellEvidence.focused`](../Panini/Whole/CellEvidenceExamples.lean) | 18 |
| The two nouns of a causal apposition take matched cases | [`CellEvidence.matched`](../Panini/Whole/CellEvidenceExamples.lean) | 18 |
| How an earlier action and lyap govern the substitution in vijagdhya | [`AdChange.sound_complete`](../Panini/Whole/AdChange.lean) | 14 |
| From event evidence for ad to perfect or aorist in the third dual | [`AdPerfect.sound_complete`](../Panini/Whole/AdPerfect.lean) | 20 |
| Distinct losses of s in first-person wishes with han | [`HanWish.sound_complete`](../Panini/Whole/HanWish.lean) | 12 |
| What gets copied in a desiderative after root replacement and augmentation | [`MotionSan.sound_complete`](../Panini/Whole/MotionSan.lean) | 17 |
| Voice and copy length in the desiderative of adhi with iṅ | [`StudySan.sound_complete`](../Panini/Whole/StudySan.lean) | 21 |
| When auxiliary status protects as from replacement | [`BeingRoot.run_iff`](../Panini/Whole/BeingRoot.lean) | 14 |
| The two readings of ācakṣ in the middle perfect | [`TellRoot.sound_complete`](../Panini/Whole/TellRoot.lean) | 16 |
| From a role for aj to the nominative singular | [`AjRoot.sound_complete`](../Panini/Whole/AjRoot.lean) | 33 |
| Which affix proposals can win under some ordering | [`RegionOrder.possible`](../Panini/Whole/RegionOrder.lean) | 8 |
| Recovering the original territorial grammar under its preferred order | [`RegionOrder.reference`](../Panini/Whole/RegionOrder.lean) | 13 |
| Reordering keeps the same valid inputs | [`RegionOrder.same_domain`](../Panini/Whole/RegionOrder.lean) | 8 |
| When can the residual sequence distinguish different rankings | [`RegionOrder.stable_iff`](../Panini/Whole/RegionStable.lean) | 13 |
| Comparing eligible grants in pairs decides stability over all orderings | [`RegionOrder.constant_iff`](../Panini/Whole/RegionStable.lean) | 13 |
| Every ranking loses the suffix in a territorial plural of the counted head | [`RegionOrder.erased`](../Panini/Whole/RegionPlural.lean) | 13 |
| When a change of ranking is visible in nonfeminine territorial Kuru | [`RegionOrder.kuru_iff`](../Panini/Whole/RegionPlural.lean) | 13 |
| How the vowel and a linked genitive let rājan take cha | [`Rajan.start_iff`](../Panini/Whole/RajanGrant.lean) | 3 |
| The final k stops an earlier possible loss of a | [`Rajan.contrast`](../Panini/Whole/RajanLive.lean) | 5 |
| Deriving rājakīya from the edited base | [`Rajan.built`](../Panini/Whole/RajanLive.lean) | 6 |
| From the genitive source to agreement on the derived adjective | [`Rajan.sound_complete`](../Panini/Whole/RajanWord.lean) | 11 |
| Which requests reach a fully inflected form | [`Rajan.total`](../Panini/Whole/RajanWord.lean) | 11 |
| A newly low tone in the Subrahmaṇya formula | [`AccentQuantity.new_low`](../Panini/Whole/AccentQuantity.lean) | 8 |
| Agreement along every modifier path after a lexical designation | [`SchoolPlace.agreement`](../Panini/Whole/SchoolPlace.lean) | 27 |
| Independent repetition histories agree with both fixed prescriptions | [`IdiomCopy.certified`](../Panini/Whole/IdiomCopy.lean) | 14 |
| Why the narrower particle rule blocks the dental alternative | [`LengthJoin.dental_blocked`](../Panini/Whole/LengthJoin.lean) | 2 |
| From mixed sound and marker positions to the literal classes | [`Recital.exact`](../Panini/Whole/Recital.lean) | 1 |
| Joint treatment of vocalic ṛ and ḷ changes none of the 41 answers | [`Recital.invariant`](../Panini/Whole/RecitalFamily.lean) | 2 |
| Equivalent lookup on normalized sound representatives | [`Recital.windows_iff`](../Panini/Whole/RecitalBudget.lean) | 2 |
| The lower bound with joint treatment | [`Recital.lower`](../Panini/Whole/RecitalBudget.lean) | 2 |
| The 42 sound positions and 14 markers attain the new bound | [`Recital.optimum`](../Panini/Whole/RecitalShort.lean) | 2 |
| Where family expansion cannot preserve a literal lookup | [`Recital.boundary`](../Panini/Whole/RecitalBoundary.lean) | 2 |
| Answers from the compressed table at an actual substitution site | [`TimedIk.lookup`](../Panini/Whole/TimedIkPlace.lean) | 1 |
| Articulatory place chooses the nearest yaṇ alternative | [`TimedIk.closest`](../Panini/Whole/TimedIkPlace.lean) | 2 |
| A unique place winner for every ik representative | [`TimedIk.winner`](../Panini/Whole/TimedIkPlace.lean) | 2 |
| Timing a proposed edit within the inherited section | [`TimedIk.contact_iff`](../Panini/Whole/TimedIkContact.lean) | 2 |
| Independent agreement with the glide correspondence | [`TimedIk.slide_iff`](../Panini/Whole/TimedIkLaws.lean) | 2 |
| Identifying the later contraction from the two vowel families | [`TimedIk.stretch_iff`](../Panini/Whole/TimedIkLaws.lean) | 1 |
| Exact surviving step after a timed glide or contraction | [`TimedIk.sound_complete`](../Panini/Whole/TimedIkChoice.lean) | 5 |
| Every eligible timed junction has a continuation | [`TimedIk.total`](../Panini/Whole/TimedIkChoice.lean) | 3 |
| Only one surviving pair of rule and output at this junction | [`TimedIk.unique`](../Panini/Whole/TimedIkChoice.lean) | 5 |
| Normalizing the vowel keeps all chosen class tests invariant | [`TimedIk.as_class`](../Panini/Whole/TimedIkCompare.lean) | 1 |
| When forgetting the original liquid changes the emitted phones | [`TimedIk.failure`](../Panini/Whole/TimedIkCompare.lean) | 3 |
| Recovering any of the seven source phones using two timing probes | [`TimedIk.two_tests`](../Panini/Whole/TimedIkCompare.lean) | 3 |
| Why one timing probe cannot recover every source phone | [`TimedIk.one_test`](../Panini/Whole/TimedIkCompare.lean) | 3 |
| Recovering a displaced glide along with the actual output | [`TimedIk.replay_iff`](../Panini/Whole/TimedIkReplay.lean) | 8 |
| A single pronounced replacement at two constituent edges | [`TimedIk.shared_iff`](../Panini/Whole/TimedIkSides.lean) | 10 |
| Every legal history at an adjacent vowel site has a canonical replay | [`IkChain.offer_iff`](../Panini/Whole/IkChainSites.lean) | 8 |
| Generating every possible next junction with both contexts | [`IkChain.step_iff`](../Panini/Whole/IkChainOrder.lean) | 8 |
| Loss of exactly one vowel at each edit | [`IkChain.decrease`](../Panini/Whole/IkChainOrder.lean) | 3 |
| Termination of vowel rewriting under arbitrary schedules | [`IkChain.termination`](../Panini/Whole/IkChainOrder.lean) | 3 |
| Enumerating precisely the finished histories on arbitrary finite phone sequences | [`IkChain.sound_complete`](../Panini/Whole/IkChainSearch.lean) | 8 |
| Existence of a finished history from every input | [`IkChain.progress`](../Panini/Whole/IkChainSearch.lean) | 8 |
| A length equation for all finished histories | [`IkChain.accounting`](../Panini/Whole/IkChainSearch.lean) | 3 |
| Two different final outputs on three vowels | [`IkChain.different`](../Panini/Whole/IkChainExamples.lean) | 8 |
| No other output or derivation length on the three-vowel test | [`IkChain.exhaustive`](../Panini/Whole/IkChainExamples.lean) | 8 |
| Each history appears once even when pronunciations coincide | [`IkChain.no_duplicates`](../Panini/Whole/IkChainDistinct.lean) | 8 |
| A factorial bound for the number of histories | [`IkChain.upper`](../Panini/Whole/IkChainCount.lean) | 8 |
| Arbitrary strings of short and long i attain the bound | [`IkChain.maximal`](../Panini/Whole/IkChainCount.lean) | 8 |
| All contraction schedules on two or more i vowels end in one long ī | [`IkChain.common_end`](../Panini/Whole/IkChainCount.lean) | 8 |
| Checking one full history against the legal steps and stopping condition | [`IkChain.check_iff`](../Panini/Whole/IkChainReplay.lean) | 8 |
| Single-history validation agrees with exhaustive search | [`IkChain.check_search`](../Panini/Whole/IkChainReplay.lean) | 8 |
| Designation from the nine individual readings on one analyzed word | [`WordContact.clause_iff`](../Panini/Whole/WordContact.lean) | 9 |
| Optional decisions and the fallback if no rule applies | [`WordContact.outcome_iff`](../Panini/Whole/WordContact.lean) | 9 |
| Vedic āṅ distinguished from a single long vowel | [`WordContact.special_iff`](../Panini/Whole/WordContact.lean) | 1 |
| Protected finals at the source index of the conditioning vowel | [`WordContact.marked_kept`](../Panini/Whole/WordContact.lean) | 10 |
| An open junction yields the timed proposal or an explicit handoff | [`WordContact.regular_iff`](../Panini/Whole/WordContact.lean) | 8 |
| Resolution of designation and replacement before vowel competition | [`WordContact.step_iff`](../Panini/Whole/WordContact.lean) | 19 |
| All boundary decisions on analyzed words | [`WordContact.sound_complete`](../Panini/Whole/WordContact.lean) | 19 |
| Exact conditions requiring a different rule family | [`WordContact.pending_iff`](../Panini/Whole/WordContact.lean) | 19 |
| Every ik ending receives a concrete action | [`WordContact.no_pending_ik`](../Panini/Whole/WordContact.lean) | 19 |
| Realized words with both surrounding sequences | [`WordContact.surfaces_iff`](../Panini/Whole/WordContact.lean) | 19 |
| Every entitled decision on ik has a surface form | [`WordContact.realized_ik`](../Panini/Whole/WordContact.lean) | 19 |
| One or three results on the seven ik endings | [`WordContact.ik_count`](../Panini/Whole/WordContact.lean) | 19 |
| The three spellings are distinct | [`WordContact.distinct_ik`](../Panini/Whole/WordContact.lean) | 19 |
| General designation outcomes on an analyzed particle or singular address | [`ContinueO.shapes`](../Panini/Whole/ContinueO.lean) | 2 |
| Exact protected and pending alternatives from the common boundary procedure | [`ContinueO.actions`](../Panini/Whole/ContinueO.lean) | 4 |
| Handoff to the o rule family yields a complete surface | [`ContinueO.complete_branch`](../Panini/Whole/ContinueO.lean) | 5 |
| Soundness and completeness of both branches after handoff | [`ContinueO.checked`](../Panini/Whole/ContinueO.lean) | 9 |
| Agreement between the combined and specialized two-word procedures | [`ContinueO.agreement`](../Panini/Whole/ContinueO.lean) | 11 |
| Existence of an output exactly on the admitted inputs | [`ContinueO.productive`](../Panini/Whole/ContinueO.lean) | 9 |
| Exactly when two different spellings remain after the pending action | [`ContinueO.distinguish`](../Panini/Whole/ContinueO.lean) | 11 |
| Agreement on families for the designation and the vowel choice | [`ShortGrant.agrees`](../Panini/Whole/ShortGrant.lean) | 1 |
| Comparing two optional shortening grounds at the actual source position | [`ShortGrant.grants_iff`](../Panini/Whole/ShortGrant.lean) | 4 |
| A genuine ordinary alternative precedes optional shortening | [`ShortGrant.enabled`](../Panini/Whole/ShortGrant.lean) | 19 |
| Which shortening reasons survive prior protection | [`ShortGrant.reasons_iff`](../Panini/Whole/ShortGrant.lean) | 21 |
| When at least one shortening rule applies | [`ShortGrant.nonempty_iff`](../Panini/Whole/ShortGrant.lean) | 21 |
| Every predicted junction including the shortened alternatives | [`ShortGrant.surfaces_exact`](../Panini/Whole/ShortGrant.lean) | 21 |
| No duplicate answers after competing and overlapping grants | [`ShortGrant.answers_unique`](../Panini/Whole/ShortGrant.lean) | 19 |
| No contraction or glide spells the shortened hiatus | [`ShortGrant.never_edit`](../Panini/Whole/ShortGrant.lean) | 3 |
| When the ordinary route can duplicate a protected reading | [`ShortGrant.overlap`](../Panini/Whole/ShortGrant.lean) | 19 |
| Exact conditions for a shortening grant to add no spelling | [`ShortGrant.collision`](../Panini/Whole/ShortGrant.lean) | 21 |
| Exact membership of the distinct spellings after optional shortening | [`ShortGrant.all_answers`](../Panini/Whole/ShortGrantCount.lean) | 21 |
| Number of answers for any ordinary ik ending | [`ShortGrant.count`](../Panini/Whole/ShortGrantCount.lean) | 21 |
| Exact characterization of the two-spelling inputs | [`ShortGrant.two`](../Panini/Whole/ShortGrantCount.lean) | 21 |
| Exact characterization of the three-spelling inputs | [`ShortGrant.three`](../Panini/Whole/ShortGrantCount.lean) | 21 |
| The nominal replacement recovers precisely the licensed final member | [`DivEdge.correct`](../Panini/Whole/DivEdge.lean) | 1 |
| An exposed internal site for the glide after replacing v by u | [`DivEdge.enabled`](../Panini/Whole/DivEdge.lean) | 9 |
| Agreement after deriving the next boundary from the actual internal edit | [`DivEdge.result`](../Panini/Whole/DivEdge.lean) | 9 |
| Reject an incorrect final member or category before the boundary | [`DivEdge.reject`](../Panini/Whole/DivEdge.lean) | 1 |
| Complete derivations from nominal div through optional hiatus | [`DivEdge.sound_complete`](../Panini/Whole/DivEdge.lean) | 22 |
| At most two choices after the actual nominal substitution | [`DivEdge.size`](../Panini/Whole/DivEdge.lean) | 22 |
| Which div contacts have two outputs | [`DivEdge.alternatives`](../Panini/Whole/DivEdge.lean) | 22 |
| No duplicates after div | [`DivEdge.distinct`](../Panini/Whole/DivEdge.lean) | 20 |
| Existence of a completed junction exactly on the intended inputs | [`DivEdge.productive`](../Panini/Whole/DivEdge.lean) | 22 |
| Exact attachment point after aṭ or reduplication | [`SutContact.position_iff`](../Panini/Whole/SutContact.lean) | 2 |
| Six independent lexical and semantic rules | [`SutContact.local_iff`](../Panini/Whole/SutContact.lean) | 6 |
| Agreement of placement and meaning on a proposed insertion | [`SutContact.accept_iff`](../Panini/Whole/SutContact.lean) | 8 |
| All possible reasons for one insertion | [`SutContact.causes_iff`](../Panini/Whole/SutContact.lean) | 8 |
| Generating every licensed position and spelling with all reasons | [`SutContact.sound_complete`](../Panini/Whole/SutContact.lean) | 8 |
| The output and insertion site agree across different reasons | [`SutContact.single_insertion`](../Panini/Whole/SutContact.lean) | 8 |
| At most three distinct authorizing rules | [`SutContact.bound`](../Panini/Whole/SutContact.lean) | 8 |
| Intervening units require the right history even if the sounds agree | [`SutContact.rejects_opaque`](../Panini/Whole/SutContact.lean) | 8 |
| Agreement with the actor and purpose condition in the verse derivation | [`SutContact.scratch_iff`](../Panini/Whole/SutContact.lean) | 2 |
| From an ava derivative to exactly the licensed case forms | [`FordWord.sound_complete`](../Panini/Whole/FordWord.lean) | 7 |
| When the non-name reading adds a word after inflection | [`FordWord.difference`](../Panini/Whole/FordWord.lean) | 7 |
| Every positive count at a river crossing and the two ablative singular outcomes | [`FordWord.persists`](../Panini/Whole/FordWord.lean) | 7 |
| Resolve the early ghañ grants against ac and ap, preserve the changed ci host and carry reciprocal and pervasion histories to their same-meaning suffixes. | [`EventGrants.sound_complete`](../Panini/Whole/EventGrants.lean) | 34 |
| Resolve a whole preverb span before competing nominal grants, retaining optional suffixes and feeding lexical ap to glaha | [`EventChoice.sound_complete`](../Panini/Whole/EventChoice.lean) | 49 |
| Project the optional and competing compound accent proposals through every vowel, enforcing the name restriction and the dependent svarita veto. | [`FinalToneChoice.complete`](../Panini/Whole/FinalToneChoice.lean) | 23 |
| Enumerate the special agent grants, their surviving suffixes, primary designations and śap opportunities | [`AgentGrant.run_iff`](../Panini/Whole/AgentGrant.lean) | 25 |
| Derive independent śatṛ and qualified marked alternatives from one event, resolving both yuc prohibitions and the competing adornment proposal. | [`CustomaryAgent.run_iff`](../Panini/Whole/CustomaryAgent.lean) | 26 |
| Select all special nominal grants with lexical ghu, parse their markers and derive the two routes to initial gh in han | [`RelationGrants.run_iff`](../Panini/Whole/RelationGrants.lean) | 27 |
| Enumerate licensed upapada formations with their edited hosts, ordinary verbal classes and suffix residues after it and vi loss | [`AgentTail.sound_complete`](../Panini/Whole/AgentTail.lean) | 20 |
| Recover all grants for an ordered analysis after testing lexical closure, cumulative labels and the possible vocative domain of the free branch | [`CompoundEntry.licenses_iff`](../Panini/Whole/CompoundEntry.lean) | 22 |
| Characterize the entire cumulative label set of a collective dvigu with both member restrictions in force | [`CompoundEntry.counted_iff`](../Panini/Whole/CompoundEntry.lean) | 4 |
| Resolve lexical and numeral accent alternatives from nominal designations and recover the unique independent seat after dependent svarita. | [`BaseToneSelection.run_iff`](../Panini/Whole/BaseToneSelection.lean) | 24 |
| Resolve the analyzed compound against its ordinary accent and license an oblique ending peak only from the surviving acute monosyllabic head | [`MiddleToneChoice.run_iff`](../Panini/Whole/MiddleToneChoice.lean) | 24 |
| Enumerate the marked habitual formations with their member changes, surviving suffixes and marker-conditioned accent contours | [`DispositionName.sound_complete`](../Panini/Whole/DispositionName.lean) | 16 |
| Filter the verbal slot, resolve two conflicts, then recover each suffix body and both designations from the winning marked chain | [`GerundiveBranch.derive_iff`](../Panini/Whole/GerundiveBranch.lean) | 27 |
| Search both orders, preserve separation and distinguish ordinary head agreement from collective dvigu gender and loss | [`CaseHead.exact_run`](../Panini/Whole/CaseHead.lean) | 32 |
| Derive all primary contours of analysed binary and coordinate compounds including the optional returns to final high. | [`FirstToneChoice.exact_run`](../Panini/Whole/FirstToneChoice.lean) | 24 |
| After erasing traces two distinct contours occur exactly for a marked optional dvigu or a guild with a distinct initial pitch. | [`FirstToneChoice.two_contours_iff`](../Panini/Whole/FirstToneChoice.lean) | 24 |
| Compute special feminine suffix alternatives through protection, dialogue, imprecation, marker classification and glide replacement | [`RelationSuffix.feminine_forms`](../Panini/Whole/RelationSuffix.lean) | 14 |
| Recover the required compound instruction or the free lyuṭ proposal and distinguish the masculine net name after marker deletion | [`RelationSuffix.nominal_forms`](../Panini/Whole/RelationSuffix.lean) | 6 |
| Resolve direct and paired ease or difficulty and recover the winning khal or expanded yuc analysis | [`RelationSuffix.manner_forms`](../Panini/Whole/RelationSuffix.lean) | 7 |
| Recover ānāya exactly from the net use of ā and nī through ghañ, final vṛddhi and ec expansion | [`RelationSuffix.net_name`](../Panini/Whole/RelationSuffix.lean) | 5 |
| Only a surviving ordinary lṛṭ can supply the pada-specific future participle beside the licensed finite alternatives. | [`Prospective.forecast_iff`](../Panini/Whole/Prospective.lean) | 7 |
| Speed can reopen the future participle on a later day, while voiced hope suppresses it along with both transfers. | [`Prospective.expect_iff`](../Panini/Whole/Prospective.lean) | 7 |
| Resolve the incorporated agent against the free agent, retaining same-host action nominals and the independent future report. | [`Prospective.complements_iff`](../Panini/Whole/Prospective.lean) | 6 |
| Derive future interpretation of a present or Vedic past modifier only at a distinct, directly linked forecast head. | [`Prospective.readings_iff`](../Panini/Whole/Prospective.lean) | 8 |
| Censure supplies no liṅ ground. A blocked past retains liṅ with wonder and loses it with assurance. | [`Prospective.afterFailure_iff`](../Panini/Whole/Prospective.lean) | 6 |
| Restrict optional leṭ to an actual liṅ prescription on the right occurrence and suppress the ordinary branch for the two obligatory readings. | [`Prospective.extend_iff`](../Panini/Whole/Prospective.lean) | 2 |
| Fitness and obligation restore earlier kṛtyas for the actor. Only the fitness prescription supplies the ground for Vedic leṭ. | [`Prospective.qualifications_iff`](../Panini/Whole/Prospective.lean) | 5 |
| Recover the copy count, agreement and required companion from an iterative or coordinated loṭ choice, including ordinary coordinated passage. | [`Prospective.orders_iff`](../Panini/Whole/Prospective.lean) | 4 |
| Determine all surviving late compound accent sites including the short-final kap veto, then realize a single high vowel on the original tier. | [`LateAccentVeto.complete`](../Panini/Whole/LateAccentVeto.lean) | 21 |
| Resolve member, lexical, recitation and quantity restrictions together and recover the exact gender and neuter ending action on each survivor | [`CollectiveNumber.endings_iff`](../Panini/Whole/CollectiveNumber.lean) | 24 |
| Count whole dvigu occurrences and carry every gender and special loss choice to the original and edited ending | [`CollectiveNumber.collect_iff`](../Panini/Whole/CollectiveNumber.lean) | 7 |
| Resolve the scope and exceptions to head gender before shortening the last vowel, retaining consonants and ordinary gender alternatives | [`CollectiveNumber.stems_iff`](../Panini/Whole/CollectiveNumber.lean) | 11 |
| Select linked constructions, resolve replacements and recover exactly the marked endings, effective classes and first stem insertions. | [`IntentionMood.sound_complete`](../Panini/Whole/IntentionMood.lean) | 30 |
| Select the finite ending by date, actor and linked result, resolving middle obligations, active overrides and the upa-ram and dyutādi options. | [`ParticipantVoice.sound_complete`](../Panini/Whole/ParticipantVoice.lean) | 38 |
| Select agentive tiṅ from the preverb chain and event arguments with scoped kram and vad options and an overriding active kṛñ | [`VerbVoiceSelection.simple_iff`](../Panini/Whole/VerbVoiceSelection.lean) | 44 |
| Select a causal finite cell from the prior objects and actor, promotion, causer benefit and the scoped lexical veto | [`VerbVoiceSelection.causative_iff`](../Panini/Whole/VerbVoiceSelection.lean) | 19 |
| Resolve special kṛt grants and object restrictions, preserving prescribed changes through marker deletion, nasal replacement and singleton v loss | [`IterativeKrt.run_iff`](../Panini/Whole/IterativeKrt.lean) | 24 |
| Named loci and instruments from evidence or special prescriptions through inflection at pause | [`ToolNames.sound_complete`](../Panini/Whole/ToolNames.lean) | 13 |
| Recover the topic and the extra condition on lyuṭ from the surviving vessel routes at every positive count | [`ToolNames.vessel`](../Panini/Whole/ToolNames.lean) | 13 |
| Resolve local taddhita alternatives through cvi loss and distinguish internal from external sup deletion by the selected affix history | [`AdverbialChoice.outputs_iff`](../Panini/Whole/AdverbialChoice.lean) | 31 |
| Select nominal extensions from sense, purpose, degree, colour and reported speech, then expand the suffix and locate the first-vowel grade proposal. | [`PreverbReadings.run_iff`](../Panini/Whole/PreverbReadings.lean) | 25 |
| Generate the detached insertion and realized named stem with one shared output at the seer and mantra overlap. | [`NamedSut.sound_complete`](../Panini/Whole/NamedSut.lean) | 14 |
| Derive pāka and both karṣa histories and compute the final accent proposal on the resulting ghañ base. | [`NamedSut.event_iff`](../Panini/Whole/NamedSut.lean) | 6 |
| Resolve structural licenses, blocking by class and member, and the lexical and morphological orders of the surviving analyses | [`CompoundJoinOrder.orders_iff`](../Panini/Whole/CompoundJoinOrder.lean) | 20 |
| Derive the initial grade site and resolve lexical substitution, glide insertion and its semantic exceptions. | [`DerivedGrade.simple_iff`](../Panini/Whole/DerivedGrade.lean) | 9 |
| Resolve the ardha veto, independent and exclusive choices, and default placement across the licensed compound readings. | [`DerivedGrade.placements_iff`](../Panini/Whole/DerivedGrade.lean) | 14 |
| Derive exactly the graded member strings and both target flags after placement, vetoes and lexical changes. | [`DerivedGrade.complete`](../Panini/Whole/DerivedGrade.lean) | 23 |
| Derive the inner eya stem and recover exactly when the fresh grade leaves pra short across both rounds. | [`DerivedGrade.successive_iff`](../Panini/Whole/DerivedGrade.lean) | 7 |
| Resolve denominative, intensive and optional extension histories before testing the perfect and imperative ām constructions | [`ExtendedBase.derive_iff`](../Panini/Whole/ExtendedBase.lean) | 21 |
| Resolve regular quantity, marked y, liquid grades and Vedic kyac exceptions on one stem. | [`EchoGrade.grades_iff`](../Panini/Whole/EchoGrade.lean) | 19 |
| Select the three aṅ edits from lexical identity and stem shape, then combine the exposed vowels. | [`EchoGrade.ang_iff`](../Panini/Whole/EchoGrade.lean) | 4 |
| Resolve dhā citations against hi, keep both Vedic hā readings and choose dt only with a qualifying preverb on ghu dā. | [`EchoGrade.dental_iff`](../Panini/Whole/EchoGrade.lean) | 7 |
| Recover ap and the whole bh-initial suffix from the voiced output and prove every such contact produces ad. | [`EchoGrade.water_contact`](../Panini/Whole/EchoGrade.lean) | 2 |
| Determine the last vowel cut, iṭ veto, preverb conditions and resulting internal nasal of a jhal-final root | [`AugmentPlaces.Roots.nasal_iff`](../Panini/Whole/AugmentPlaces.lean) | 10 |
| Recover finite agreement and surviving Vedic forms including the joined yajadhvainam | [`AugmentPlaces.Finite.address_iff`](../Panini/Whole/AugmentPlaces.lean) | 9 |
| Resolve compound and cited lyap then recover each surviving ktvā, yak and snātvī reading | [`AugmentPlaces.Gerunds.gerunds_iff`](../Panini/Whole/AugmentPlaces.lean) | 4 |
| Recover both metrical go endings and resolve asuk against the pronominal replacement of live jas | [`AugmentPlaces.Plural.plural_iff`](../Panini/Whole/AugmentPlaces.lean) | 6 |
| Resolve the suffix of signs, rulers, fame, loads and late time derivatives through loss, numeral retention and suffix-initial replacement. | [`TradeMeasure.sound_complete`](../Panini/Whole/TradeMeasure.lean) | 23 |
| Resolve prohibitions, lexical restorations and obligatory iṭ before lengthening the surviving augmented suffixes | [`ItArbitration.forms_iff`](../Panini/Whole/ItArbitration.lean) | 37 |
| Derive the niṣṭhā prohibition from variation in a single tumun context and exclude variation in length alone | [`ItArbitration.recorded_iff`](../Panini/Whole/ItArbitration.lean) | 37 |
| Keep both stipulated ṇi alternatives and displace the general hvṛ substitution for the quoted plural or Soma reading before ordinary suffix arbitration | [`ItArbitration.participles_iff`](../Panini/Whole/ItArbitration.lean) | 44 |
| Feed the surviving iṭ of active sic to the optional ṅit transfer and restrict the ūrṇu grade option to the untransferred branch | [`ItArbitration.Cover.offer_iff`](../Panini/Whole/ItArbitration.lean) | 39 |
| Compare direct perfect and kvasu iṭ decisions with fixed words and the Vedic accusative passage | [`ItArbitration.perfects_iff`](../Panini/Whole/ItArbitration.lean) | 5 |
| Derive joined spans after first-member substitutions, quantity changes and the optional day allomorph, testing the resulting vowel junction. | [`LeftContact.complete`](../Panini/Whole/LeftContact.lean) | 29 |
| Resolve the sah and vah o grade and the Vedic whole forms only after deleting the first internal ḍh. | [`LeftContact.reduced_iff`](../Panini/Whole/LeftContact.lean) | 4 |
| Track stem accents through weak and genitive endings or matup, jhal prohibitions, lexical cancellation and passage-specific retention. | [`LexicalPitchShift.run_iff`](../Panini/Whole/LexicalPitchShift.lean) | 16 |
| Resolve direct niṣṭhā alternatives, prohibitions and fixed lexical stems after recognition, with c to k before the suffix edit and dt to tt afterward | [`FinalChoice.sound_complete`](../Panini/Whole/FinalChoice.lean) | 23 |
| Feed the surviving affix onset through reduplicated dadh, five h treatments and the remaining dental or s junction | [`FinalChoice.Suffix.contact_iff`](../Panini/Whole/FinalChoice.lean) | 11 |
| Resolve the two naś or overlapping m grants, voice the resulting final where required and inspect the updated root span for length | [`FinalChoice.Edge.path_iff`](../Panini/Whole/FinalChoice.lean) | 8 |
| Recover the selected feminine derivation and its exposed body from lexical testimony, root markers and referent-linked illness observations | [`AttestedFeminine.forms_iff`](../Panini/Whole/AttestedFeminine.lean) | 6 |
| Determine exactly when a prior feminine output persists after either citation collection grows | [`AttestedFeminine.survives`](../Panini/Whole/AttestedFeminine.lean) | 6 |
| Recover the disease stem in ikā exactly when one normalized citation supports the name, role and illness of its head | [`AttestedFeminine.illness_stem`](../Panini/Whole/AttestedFeminine.lean) | 9 |
| Characterize bhidā and chidā against bhitti and chitti by the gloss and head relation of an actual dictionary citation | [`AttestedFeminine.dental_stems`](../Panini/Whole/AttestedFeminine.lean) | 9 |
| Derive denotation-sensitive choices for past jan compounds, pressing, sacrifice and aging alongside niṣṭhā. | [`VoiceTense.nominals_iff`](../Panini/Whole/VoiceTense.lean) | 11 |
| Recover the narrative source and paired base and ending through optional vid and brū replacement and the ordinary past fallback. | [`VoiceTense.tell_iff`](../Panini/Whole/VoiceTense.lean) | 10 |
| Select the iṭ-sensitive past participle or a separately licensed narrative tense for iṇ, negated aś and anu-vac. | [`VoiceTense.expressions_iff`](../Panini/Whole/VoiceTense.lean) | 7 |
| Derive the six speaker slots in loṭ and ordinary liṅ through body replacement, augmentation and marker assignment. | [`VoiceTense.utter_iff`](../Panini/Whole/VoiceTense.lean) | 11 |
| Compute lexical pitch, resolve gati and optional retention, and route compound placements to their inherited vowel positions. | [`CompoundTonePass.exact_run`](../Panini/Whole/CompoundTonePass.lean) | 21 |
| Resolve liquid reduction, perfect length and nuṭ, ślu and san changes and lexical caṅ precedence on the selected copy | [`DoubledBase.sound_complete`](../Panini/Whole/DoubledBase.lean) | 29 |
| Enumerate the k-marked nasal and liquid augment options and realize the copy under their length veto | [`DoubledBase.intensive_iff`](../Panini/Whole/DoubledBase.lean) | 6 |
| Resolve root vowel alternatives before san and feed actual copy loss to final s replacement while retaining the declined guṇa route | [`DoubledBase.desire_iff`](../Panini/Whole/DoubledBase.lean) | 35 |
| Vocalize dyut, svāpi and perfect vyath inside the actual earlier span before consonant loss | [`DoubledBase.glides_iff`](../Panini/Whole/DoubledBase.lean) | 11 |
| Derive the cited Vedic perfect from the actual copied su and the preserved second occurrence | [`DoubledBase.cited_iff`](../Panini/Whole/DoubledBase.lean) | 7 |
| Resolve cli in the original or transferred finite slot with optional withdrawals, local vetoes and attested ām pairs | [`PastStemChoice.aorist_iff`](../Panini/Whole/PastStemChoice.lean) | 25 |
| Compute the ordinary sign including yas alternatives, final v replacement and imperative śnā substitution before excluding every usual choice from Vedic exchange | [`PastStemChoice.Variation.readings_iff`](../Panini/Whole/PastStemChoice.lean) | 9 |
| Continue a no-sip leṭ reading to a class sign only with matching sārvadhātuka evidence on that same reading | [`PastStemChoice.LetStudy.results_iff`](../Panini/Whole/PastStemChoice.lean) | 10 |
| From matched bearer evidence select the special possessive stems, require kuk on its disease branch and derive their masculine nominatives at pause | [`PropertyHolder.run_iff`](../Panini/Whole/PropertyHolder.lean) | 16 |
| Compare the complete set of regular first-member choices with same-pair evidence and exclude each ordinary join from the received class | [`StemJoining.run_iff`](../Panini/Whole/StemJoining.lean) | 35 |
| Use the surviving vowel length of a compound member or an adjacent verse unit to decide whether tuk before ch may be omitted | [`StemJoining.contact_iff`](../Panini/Whole/StemJoining.lean) | 38 |
| Recover all present and retrospective uṇādi analyses after checking fixed stems and independent ordinary explanations for each residual name | [`ContextualGrants.run_iff`](../Panini/Whole/ContextualGrants.lean) | 9 |
| Retain the independently established derivation and identify exactly which gami-series words permit a new future suffix reading | [`ContextualGrants.future_iff`](../Panini/Whole/ContextualGrants.lean) | 10 |
| Recover both Vedic lexical sources and the regional and spatial ktvā alternatives with exactly their sup deletion effects. | [`BeforeAction.analysis_iff`](../Panini/Whole/BeforeAction.lean) | 9 |
| After regional deferral enforce same-agent priority and the yad veto, then recover both school readings of the linked imperfect. | [`BeforeAction.resume_iff`](../Panini/Whole/BeforeAction.lean) | 10 |
| Resolve one case ending against lexical exceptions and usage, then inspect the exposed vowel and the new stem penult | [`CompoundBoundaryCase.exact_run`](../Panini/Whole/CompoundBoundaryCase.lean) | 26 |
| Resolve the two grounds for retaining nañ, the placement of āduk and nuṭ, and the same outer stem length test | [`CompoundBoundaryCase.negative_iff`](../Panini/Whole/CompoundBoundaryCase.lean) | 4 |
| Separate initial loss from later prospective loss and retention of the young descendant suffix without erasing the inner formation | [`AlternatingHost.Family.youth_iff`](../Panini/Whole/AlternatingHost.lean) | 6 |
| A present gotra layer survives the gopavana exception or later vowel veto, otherwise a special residue takes precedence over plain deletion | [`AlternatingHost.Family.resolve_iff`](../Panini/Whole/AlternatingHost.lean) | 7 |
| Distinguish motion and study and immediate versus intervening suffixes before testing the origin and marker conditions for ṅit | [`AlternatingHost.Three.transfers`](../Panini/Whole/AlternatingHost.lean) | 8 |
| Recover which of cli or sic was lost, or whether sic survives, including the middle singular option and occupied-slot rejection | [`AlternatingHost.Aorist.histories`](../Panini/Whole/AlternatingHost.lean) | 4 |
| Classify the intended nonpersonal suffix and recover the precise ghañ and ap environments of the marked substitution for ad | [`AlternatingHost.Eating.noun_iff`](../Panini/Whole/AlternatingHost.lean) | 2 |
| Recover normalized Vedic ad, ghs or ghas and distinguish protection of the penultimate from ordinary substitution | [`AlternatingHost.Eating.readings_iff`](../Panini/Whole/AlternatingHost.lean) | 2 |
| Recover exactly the two śap reversals at a cited Vedic locus from the class defaults and the presence or absence of a copy | [`AlternatingHost.Theme.reversals`](../Panini/Whole/AlternatingHost.lean) | 4 |
| Check nominal and adverbial suffix identity and discourse before selecting low a or ena and the suffix accent instruction | [`AlternatingHost.Mention.instructions`](../Panini/Whole/AlternatingHost.lean) | 6 |
| Recover the successive long vowel, lowering and nasal steps or weak loss for three in-stems from case and number | [`PronounEnding.in_iff`](../Panini/Whole/PronounEnding.lean) | 6 |
| Invert non-neuter stem substitutions and recover precisely the case rows compatible with the cardinal and the discourse acts | [`PronounEnding.recover_iff`](../Panini/Whole/PronounEnding.lean) | 9 |
| Test the kroṣṭu transfer, its accent, the nuṭ exclusion and the subsequent masculine nominative edit | [`PronounEnding.jackal_iff`](../Panini/Whole/PronounEnding.lean) | 6 |
| Derive short-a obliques and āp duals with the original affix history through lengthening or vowel merger | [`PronounEnding.AFinal.derive_iff`](../Panini/Whole/PronounEnding.lean) | 11 |
| Distinguish original jas from current su and derive the three stem stages and joined Vedic panthās | [`PronounEnding.road_iff`](../Panini/Whole/PronounEnding.lean) | 8 |
| Resolve the ordinary or attested instrumental plural and distinguish joint ai from stem e before retained bhis | [`PronounEnding.Instrument.forms_iff`](../Panini/Whole/PronounEnding.lean) | 5 |
| Resolve ruṭ on a live at outcome by lexical class or Vedic evidence and reconstruct the entire pre-contraction word | [`PronounEnding.Vid.forms_iff`](../Panini/Whole/PronounEnding.lean) | 5 |
| Preserve finite and middle choices while opening optional vasu only after laṭ supplies śatṛ of vid in the knowledge sense | [`PronounEnding.Vid.choices_iff`](../Panini/Whole/PronounEnding.lean) | 5 |
| Select both active perfect ṇal cells and recover both speaker forms against obligatory lengthening for the third person | [`PronounEnding.PerfectA.outputs_eq`](../Panini/Whole/PronounEnding.lean) | 3 |
| Identify the ir intermediate and its lengthened outcome when ṝ is penultimate under a consonant | [`PronounEnding.LiquidSite.internal_iff`](../Panini/Whole/PronounEnding.lean) | 2 |
| Recover witnessed Vedic ur or suspension before short i and realize r on the suspended branch | [`PronounEnding.LiquidSite.beforeI_iff`](../Panini/Whole/PronounEnding.lean) | 2 |
| Select the glide or expansion at one analyzed boundary, including Vedic doublets and the verbal cluster veto | [`StemElisionChoice.glide_iff`](../Panini/Whole/StemElisionChoice.lean) | 6 |
| Generate the penultimate losses and replacements from visible affixes, including both branches after a successful mit shortening | [`StemElisionChoice.medial_iff`](../Panini/Whole/StemElisionChoice.lean) | 13 |
| Derive the two nasal endings from shortened hlād and exclude intervening material | [`StemElisionChoice.nasal_iff`](../Panini/Whole/StemElisionChoice.lean) | 2 |
| Choose all final vowel replacements after marker assignment, respecting lexical exceptions, hi and the y onset | [`StemElisionChoice.final_iff`](../Panini/Whole/StemElisionChoice.lean) | 8 |
| Recompute the final u site after the weak grade and retain the graded stem only outside the three loss onsets | [`StemElisionChoice.karoti_iff`](../Panini/Whole/StemElisionChoice.lean) | 4 |
| Compute bha from the marked suP and strong status before choosing vocalization, root loss or the instrumental mantra change | [`StemElisionChoice.oblique_iff`](../Panini/Whole/StemElisionChoice.lean) | 7 |
| Check the actual final an and retain it before aṇ precisely outside the ṣ, han and dhṛtarājan exception | [`StemElisionChoice.before_iff`](../Panini/Whole/StemElisionChoice.lean) | 3 |
| Compare emergence with possession, distinguish conventional names and lengthen only at a licensed valac junction | [`PossessionOrder.results_iff`](../Panini/Whole/PossessionOrder.lean) | 13 |
| Recover normalized quotations from a marked or elided affix after both lexical exceptions to the lesson option | [`PossessionOrder.Text.recover_iff`](../Panini/Whole/PossessionOrder.lean) | 4 |
| Recover common bearers of observed labels with the same event, reference day, directed relations and witness exclusion | [`PossessionOrder.People.identify_iff`](../Panini/Whole/PossessionOrder.lean) | 9 |
| Resolve the source cases of a proposed designation and retain the uncommitted name of a sense organ | [`PossessionOrder.Explanation.names_iff`](../Panini/Whole/PossessionOrder.lean) | 4 |
| Resolve the ordinary perfect veto against independent obligatory and optional grants with coupled copy loss. | [`FinalStemPass.perfect_iff`](../Panini/Whole/FinalStemPass.lean) | 7 |
| Carry case and number through the two su occurrences and the negative exception to the marked arvan result. | [`FinalStemPass.horse_iff`](../Panini/Whole/FinalStemPass.lean) | 2 |
| Compose affix y deletion and final vowel loss or grade on the same unedited boundary, resolving ḍha before ordinary guṇa. | [`FinalStemPass.junction_iff`](../Panini/Whole/FinalStemPass.lean) | 6 |
| Derive the augmented base including internal edits and recover all surviving stems with luk of inner cha. | [`FinalStemPass.luk_iff`](../Panini/Whole/FinalStemPass.lean) | 2 |
| Resolve whole ṭi loss against the three -in protections and the ukṣan exception to -an retention. | [`FinalStemPass.afterN_iff`](../Panini/Whole/FinalStemPass.lean) | 6 |
| Select the vowel-initial degree suffix and realize both Vedic stems of ṛju before it. | [`FinalStemPass.rju_iff`](../Panini/Whole/FinalStemPass.lean) | 6 |
| Recover all fixed formations from a stem with optional local accent evidence and optional inclusion of Vedic citations. | [`FinalStemPass.readBack_iff`](../Panini/Whole/FinalStemPass.lean) | 2 |
| Recover the exact right member at prefix, compound and derivative s boundaries and check the agreement of five fixed stems with contact assimilation | [`RetroflexDomain.run_iff`](../Panini/Whole/RetroflexDomain.lean) | 15 |
| Determine the s and dh of sīdhvam from the visible edge and the contact before any iṭ, including velars and interveners | [`RetroflexDomain.ending_iff`](../Panini/Whole/RetroflexDomain.lean) | 3 |
| Derive bahuvrīhi endings with the special sakthi option, obligatory feminine pāda result and the residual kap test on actual proposals. | [`CompoundTailsChoice.select_iff`](../Panini/Whole/CompoundTailsChoice.lean) | 17 |
| Derive the stipulated ac forms and distinguish short-a avyayībhāvas at the outer nominative ending. | [`CompoundTailsChoice.ac_iff`](../Panini/Whole/CompoundTailsChoice.lean) | 6 |
| Recover the witnessed dvidaṇḍi alternatives and prove outer nominative luk for every one, including bāhu. | [`CompoundTailsChoice.ic_iff`](../Panini/Whole/CompoundTailsChoice.lean) | 4 |
| Resolve exchange, lexical grants and agent benefit at the counted slot, then apply the marked liṭ tables and ordinary exceptions. | [`InheritedVoice.sound_complete`](../Panini/Whole/InheritedVoice.lean) | 25 |
| Recover the body, class and preliminary marker from the fixed forms, strengthened ṇyat and two agent grants | [`FixedKrtya.derive_iff`](../Panini/Whole/FixedKrtya.lean) | 12 |
| Derive the blessing, check one Vedic reading and replace the live agent marker by aṅ at the seven roots | [`FixedKrtya.ang_iff`](../Panini/Whole/FixedKrtya.lean) | 5 |
| Compare the live present marker with the blocked ciṇ of tap after object treatment transfers to the agent | [`FixedKrtya.treatment_iff`](../Panini/Whole/FixedKrtya.lean) | 7 |
| Invert every fixed Vedic stem through the four marked or unmarked sources of audible ya | [`FixedKrtya.vedic_iff`](../Panini/Whole/FixedKrtya.lean) | 6 |
| Recover precisely the whole dental and retroflex readings after lexical priority, root history and word boundaries | [`ClusterWindow.surface_iff`](../Panini/Whole/ClusterWindow.lean) | 24 |
| Recover the two simultaneous changes from the copy owner and a split of the actual root tail | [`ClusterWindow.joint_iff`](../Panini/Whole/ClusterWindow.lean) | 1 |
| Distinct referents decide the plural override and the resulting adas ending controls hiatus at the next word | [`ReplyContact.adas_contact_iff`](../Panini/Whole/ReplyContact.lean) | 4 |
| Match the speakers and identity of a greeting and retain both the pitch options and their different vowel contacts | [`ReplyContact.reply_contact_iff`](../Panini/Whole/ReplyContact.lean) | 2 |
| Recover the selected khañ base and completed stem from site history, distance, reduction, membership, steps or milk source | [`NominalCounts.forms_iff`](../Panini/Whole/NominalCounts.lean) | 9 |
| Select among root, ripening, fame and work and recover the exposed affix and surviving base | [`NominalCounts.boundaries_iff`](../Panini/Whole/NominalCounts.lean) | 6 |
| Distinguish the Vedic suffix alternatives, three stem augments and both shortened catur forms by their exact boundaries | [`NominalCounts.verify_iff`](../Panini/Whole/NominalCounts.lean) | 8 |
| Derive the vatup history and numeral designation before placing ithuk on the corresponding amount stem | [`NominalCounts.chain_iff`](../Panini/Whole/NominalCounts.lean) | 10 |
| Resolve numeral nām and strong accusatives before preserving the nigama option after ṣ | [`StemQuantity.nominal_iff`](../Panini/Whole/StemQuantity.lean) | 6 |
| Resolve tan optionality and specific fusion or deletion before general final substitution with the audible ending | [`StemQuantity.verbal_iff`](../Panini/Whole/StemQuantity.lean) | 4 |
| A licensed direct place name refutes the necessity of its proposed motivation exactly when no predicting usage fits the attestations | [`UsageEvidence.challenged_iff`](../Panini/Whole/UsageEvidence.lean) | 27 |
| Check actual evidence after both withdrawals while keeping unrelated grammatical requirements live | [`UsageEvidence.supported_iff`](../Panini/Whole/UsageEvidence.lean) | 2 |
| A maximal main-use pronoun keeps exactly the technical ending counted over the full joint reference | [`UsageEvidence.pronouns_iff`](../Panini/Whole/UsageEvidence.lean) | 3 |
| Enumerate kin options, feminine senior treatment and the herd exception with the whole group's technical ending | [`UsageEvidence.retain_iff`](../Panini/Whole/UsageEvidence.lean) | 7 |
| The short i exception preserves the actual pre-final span and preempts general feminine deletion under taddhita-luk | [`UsageEvidence.edited_iff`](../Panini/Whole/UsageEvidence.lean) | 2 |
| Resolve both optional k readings against the seṭ ktvā default and the compulsory pūṅ prohibition at one affix | [`UsageEvidence.statuses_iff`](../Panini/Whole/UsageEvidence.lean) | 4 |
| Check a full timed performance and resolve ritual or distant delivery before local post-svarita leveling and pre-peak lowering | [`DurationWindow.performance_iff`](../Panini/Whole/DurationWindow.lean) | 8 |
| Test a named vowel replacement against the measured duration and the timing of the complete performance at that focus | [`DurationWindow.retimed_iff`](../Panini/Whole/DurationWindow.lean) | 10 |
| Identify the exposed final vowel of a timed utterance after the loss of apṛkta nominative su | [`DurationWindow.atRest_iff`](../Panini/Whole/DurationWindow.lean) | 11 |
| Recover the entire precondition for a locally level feminine final after nominative loss at the actual rest | [`DurationWindow.final_level_iff`](../Panini/Whole/DurationWindow.lean) | 11 |
| Resolve lexical grounds of censure, former property or possession, praise and approximation with same-sense masculine replacement, inhibition and reassertion. | [`ComparedForms.describe_iff`](../Panini/Whole/ComparedForms.lean) | 9 |
| Distinguish action comparison from a genitive state or activity, retain the ordinary pair with lexical and structural grants, and derive the exposed suffix and bha status. | [`ComparedForms.results_iff`](../Panini/Whole/ComparedForms.lean) | 13 |
| Transfer actual time proposals through gift and obligation readings and distinguish exposed ika from the replacement for a momentary lifespan. | [`ComparedForms.timeForms_iff`](../Panini/Whole/ComparedForms.lean) | 10 |
| Realize both surviving astāti bases, separate asi, keep both sources of eka deletion and establish exactly which nominal readings keep the following sup. | [`ComparedForms.conclude_iff`](../Panini/Whole/ComparedForms.lean) | 15 |
| Check the implicit grade against the actual revised root and all surviving marker assignments. | [`RetentionWindow.grade_iff`](../Panini/Whole/RetentionWindow.lean) | 20 |
| Recover exactly the stems of gam and yam before sic, distinguishing optional kit from actual final nasal loss. | [`RetentionWindow.stems_iff`](../Panini/Whole/RetentionWindow.lean) | 4 |
| Recover the possible head numbers from a technical suP and observed agreement, including the mandatory stellar dual. | [`RetentionWindow.readings_iff`](../Panini/Whole/RetentionWindow.lean) | 9 |
| Distinguish vocative ru from all contact sources and realize exactly the obligatory and optional nasal treatments plus licensed retention | [`SibilantDomain.sound_complete`](../Panini/Whole/SibilantDomain.lean) | 12 |
| Determine which side owns s and realize the following t or th from the available dental and retroflex readings | [`SibilantDomain.windows_iff`](../Panini/Whole/SibilantDomain.lean) | 10 |
| From a visible final phone resolve the Vedic visarga option against the obligatory kṛ and ablative pari cases | [`SibilantDomain.recite_iff`](../Panini/Whole/SibilantDomain.lean) | 4 |
| Compare ritual and discourse proposals and recover exactly which readings permit a split or glide at the word edge. | [`WordEdgeOrder.complete`](../Panini/Whole/WordEdgeOrder.lean) | 16 |
| Select sic or caṅ and test svapādi and agentive yak, then resolve the resulting accents with or without a licensed preceding ṇamul action. | [`VerbalPitchShift.run_iff`](../Panini/Whole/VerbalPitchShift.lean) | 57 |
| Resolve fixed noun formation, gerund and worship vetoes, optional n and regular or lexical loss at the same cut | [`StemShift.penultimate_iff`](../Panini/Whole/StemShift.lean) | 10 |
| Resolve competing final nasal deletion, retention and ā replacement while preserving all san plus ktic outputs | [`StemShift.nasal_iff`](../Panini/Whole/StemShift.lean) | 7 |
| Intersect the inherited ārdhadhātuka requirement with suffix designation and the marker veto on rearranging bhrasj | [`StemShift.roast_iff`](../Panini/Whole/StemShift.lean) | 3 |
| Resolve whole ya versus final a loss, retaining both ky outcomes and excluding a mere substring from whole deletion | [`StemShift.ya_iff`](../Panini/Whole/StemShift.lean) | 3 |
| Resolve ay against ṇi deletion with the opposite iṭ condition on niṣṭhā | [`StemShift.ni_iff`](../Panini/Whole/StemShift.lean) | 3 |
| The lyap veto removes ghvādi ī while meṅ restores short i as an alternative to ā | [`StemShift.long_iff`](../Panini/Whole/StemShift.lean) | 3 |
| Resolve aṭ, āṭ, prohibitive māṅ and both evidence-dependent Vedic exceptions with exact accent locations | [`StemShift.past_iff`](../Panini/Whole/StemShift.lean) | 5 |
| Hide the change of ire from ā deletion but retain the cited ending in the completed perfect boundary | [`StemShift.perfect_iff`](../Panini/Whole/StemShift.lean) | 3 |
| Compute the two sides of the boundary after yuṭ and yaṇ and rule out simultaneous insertion and glide substitution | [`StemShift.yut_iff`](../Panini/Whole/StemShift.lean) | 3 |
| Infer exactly which iṭ length can follow each treatment of grah before the four formatives | [`StemShift.grah_iff`](../Panini/Whole/StemShift.lean) | 3 |
| Decide between iy or uv on the copy and contraction of the exposed homogeneous pair | [`StemShift.copy_iff`](../Panini/Whole/StemShift.lean) | 2 |
| Resolve the lexical iṇ override and accusative strī options against ordinary iy and uv | [`StemShift.outside_iff`](../Panini/Whole/StemShift.lean) | 4 |
| Carry both strī branches through ordinary am coalescence to the two complete endings | [`StemShift.woman_am_iff`](../Panini/Whole/StemShift.lean) | 5 |
| Keep the short a of jan and vadh where required, then replace the final of han on the actual surviving stem. | [`GradeBoundaries.root_iff`](../Panini/Whole/GradeBoundaries.lean) | 3 |
| Only an unaugmented lī has the final vowel needed for vṛddhi, while lā keeps the puk alternative. | [`GradeBoundaries.melt_iff`](../Panini/Whole/GradeBoundaries.lean) | 3 |
| Preserve an ak-loss or marked penult, with both retention and shortening for the seven listed roots. | [`GradeBoundaries.ordinary_iff`](../Panini/Whole/GradeBoundaries.lean) | 3 |
| Retain the independently selected ir, ar or ār only outside the Vedic restriction on short ṛ. | [`GradeBoundaries.liquid_iff`](../Panini/Whole/GradeBoundaries.lean) | 2 |
| Select yuk or puk before the caṅ operations on drinking pā, sthā and ghrā, keeping the paired change of pā atomic. | [`GradeBoundaries.specialCan_iff`](../Panini/Whole/GradeBoundaries.lean) | 6 |
| Derive digye from protective deṅ, suppression of copying and the eś ending of the middle perfect. | [`GradeBoundaries.digye_iff`](../Panini/Whole/GradeBoundaries.lean) | 4 |
| Compute the e or o expansion before jas and preserve the Vedic branch with a simple glide. | [`GradeBoundaries.plural_iff`](../Panini/Whole/GradeBoundaries.lean) | 3 |
| Distinguish lexical ā from āp under the kap prohibition and the optional return of shortening. | [`GradeBoundaries.beforeKa_iff`](../Panini/Whole/GradeBoundaries.lean) | 3 |
| Preserve a at the āp contact by the pronoun identity even after a nominative dental has become s. | [`GradeBoundaries.preK_iff`](../Panini/Whole/GradeBoundaries.lean) | 3 |
| Compute nominative singular idam with or without akac, distinguishing neuter luk from the two genders that retain m under live su. | [`GradeBoundaries.idam_iff`](../Panini/Whole/GradeBoundaries.lean) | 4 |
| Compute the actual augmented ending before deciding between internal insertion, au, guṇa and retention. | [`GradeBoundaries.Live.complete`](../Panini/Whole/GradeBoundaries.lean) | 10 |
| Characterize every distinct pronunciation through dental contact, optional copying, visible cluster loss and the final vowel operations. | [`FinalWindow.surfaces_iff`](../Panini/Whole/FinalWindow.lean) | 20 |
| Resolve the Vedic list against ordinary kta from a ktvā comparison, tṛc quantity and marker-free śap-tip | [`RestrictedIt.forms_iff`](../Panini/Whole/RestrictedIt.lean) | 38 |
| Characterize the sole new śap-tip form obtainable from an additional matching Vedic record | [`RestrictedIt.new_report_iff`](../Panini/Whole/RestrictedIt.lean) | 38 |
| Reconstruct the Vedic varūtrī illustration independently from the resolved agent stem, ṅīp and the joined vowel contact | [`RestrictedIt.illustrate_iff`](../Panini/Whole/RestrictedIt.lean) | 40 |
| Extent selects the two particle derivatives and determines their spellings before bh. | [`ParticleTime.particles_iff`](../Panini/Whole/ParticleTime.lean) | 26 |
| All fourteen calendar words before bh with the locative, period and stem restrictions. | [`ParticleTime.calendar_iff`](../Panini/Whole/ParticleTime.lean) | 26 |
| The two incoming tasi sources, surviving phrase and vibhakti status of the effective affix. | [`ParticleTime.incoming_iff`](../Panini/Whole/ParticleTime.lean) | 4 |
| Only an actual fifth-case tasi grant can yield ato via replacement on etad before bh. | [`ParticleTime.etadFromTasi_iff`](../Panini/Whole/ParticleTime.lean) | 30 |
| Derive both eligible bhavat constructions from the case, the pronoun and the register-specific normalized evidence. | [`ParticleTime.phrases_iff`](../Panini/Whole/ParticleTime.lean) | 32 |
| Resolve fixed stems, lexical and modal vetoes and prior substitution before realizing final c and j | [`RootGradeOrder.Final.stems_iff`](../Panini/Whole/RootGradeOrder.lean) | 14 |
| License the copy vowel and the second onset separately from one history, preserving optional ci | [`RootGradeOrder.Repeated.words_iff`](../Panini/Whole/RootGradeOrder.lean) | 6 |
| Reduce the original copy and recover only the supported Vedic ślu spellings at this locus | [`RootGradeOrder.Verse.spellings_iff`](../Panini/Whole/RootGradeOrder.lean) | 2 |
| Compute ksa, ks or zero from the cli analysis, pada and effective onset | [`RootGradeOrder.Aorist.residue_iff`](../Panini/Whole/RootGradeOrder.lean) | 3 |
| Distinguish optional loss for ghu at leṭ, obligatory loss of o at śyan and unchanged stems | [`RootGradeOrder.Losses.options_iff`](../Panini/Whole/RootGradeOrder.lean) | 3 |
| Resolve class signs and their vowel effects, with the śyan and śap alternatives and the yak contrast | [`RootGradeOrder.Signs.run_iff`](../Panini/Whole/RootGradeOrder.lean) | 9 |
| Resolve the lyap bars, lexical ā and protected lengthened pari alternative | [`LexicalAlternants.gerunds_iff`](../Panini/Whole/LexicalAlternants.lean) | 8 |
| Derive the lyap domain of obligatory and optional prospective ā | [`LexicalAlternants.prospects_iff`](../Panini/Whole/LexicalAlternants.lean) | 3 |
| Recover both weaving histories and the two kit codas from the direct ending | [`LexicalAlternants.weave_iff`](../Panini/Whole/LexicalAlternants.lean) | 5 |
| Resolve the vyeñ perfect block on the root while the copy still vocalises | [`LexicalAlternants.cover_iff`](../Panini/Whole/LexicalAlternants.lean) | 4 |
| Distinguish optional internal and final ā by the following p augment | [`LexicalAlternants.grades_iff`](../Panini/Whole/LexicalAlternants.lean) | 5 |
| Track cited hveñ through initial ś, vocalisation and both Vedic continuations | [`LexicalAlternants.invocations_iff`](../Panini/Whole/LexicalAlternants.lean) | 2 |
| Separate mandatory and optional am and carry the inserted vowel through yaṇ | [`LexicalAlternants.augmented_iff`](../Panini/Whole/LexicalAlternants.lean) | 3 |
| Distinguish the Vedic lexical addition from substitutions of śiras and the hair option | [`LexicalAlternants.heads_iff`](../Panini/Whole/LexicalAlternants.lean) | 3 |
| Keep both weak stems and test ending accent on just the first six replacements | [`LexicalAlternants.weakAccents_iff`](../Panini/Whole/LexicalAlternants.lean) | 2 |
| Carry distributive, fine and gift options through vun replacement, bha and final pād shortening, preserving the phrase | [`MinorExtensions.allot_iff`](../Panini/Whole/MinorExtensions.lean) | 5 |
| Derive collective alternatives for keśa and aśva and borrow only matching affixes in plural abundance alongside mayaṭ and the phrase | [`MinorExtensions.extend_iff`](../Panini/Whole/MinorExtensions.lean) | 3 |
| Recover lexical and diminutive grants with their source, phrase option and accent on the surviving vowels after ṭh replacement | [`MinorExtensions.run_iff`](../Panini/Whole/MinorExtensions.lean) | 10 |
| Determine the root before copying, retain the joint śvi choices, construct the effective host and reduce its first occurrence. | [`CopyInstructions.derive_iff`](../Panini/Whole/CopyInstructions.lean) | 22 |
| Check Vedic length on the actual first occurrence after ordinary reduction and exclude already regular forms. | [`CopyInstructions.observed_iff`](../Panini/Whole/CopyInstructions.lean) | 13 |
| Carry the focused y replacement through absorption of ā and lengthening of the newly exposed i. | [`CopyInstructions.compounds_iff`](../Panini/Whole/CopyInstructions.lean) | 4 |
| Carry the past suffix choices to niṣṭhā changes, distinguish cooking roots and preserve overlapping śyai alternatives. | [`CopyInstructions.participles_iff`](../Panini/Whole/CopyInstructions.lean) | 9 |
| Carry particle ru through both articulations of y and suppress light retention at consonants. | [`SoundContactSites.calls_iff`](../Panini/Whole/SoundContactSites.lean) | 4 |
| Resolve the sam block and h alternatives against ordinary anusvāra without feeding late v back to final m. | [`SoundContactSites.nasal_iff`](../Panini/Whole/SoundContactSites.lean) | 5 |
| Resolve the suffix override and recover the licensed stop contacts from compound structure, syntactic arcs and Vedic case history. | [`SoundContactSites.special_iff`](../Panini/Whole/SoundContactSites.lean) | 7 |
| Infer the ch option from the actual new word-final stop supplied before ś. | [`SoundContactSites.expansion_iff`](../Panini/Whole/SoundContactSites.lean) | 2 |
| Carry the stanbh, svan and three-prefix prescriptions through the inherited operation and right-hand place change. | [`SoundContactSites.Right.verbal_iff`](../Panini/Whole/SoundContactSites.lean) | 6 |
| Realize the enumerated lexical pairs through the inherited ṣ and the adjacent retroflex contact. | [`SoundContactSites.Right.compounds_iff`](../Panini/Whole/SoundContactSites.lean) | 3 |
| Recover the governing class and resolve the san restriction and lexical sah grant against the general Vedic option. | [`SoundContactSites.Hymn.variants_iff`](../Panini/Whole/SoundContactSites.lean) | 4 |
| Derive the exposed final, resolve ordinary ru against the lexical and personal alternatives, and compute the joined or paused spelling. | [`BeforeContact.exact_run`](../Panini/Whole/BeforeContact.lean) | 29 |
| An output has two distinct underlying finals exactly for the Vedic double r prescription at pause. | [`BeforeContact.ambiguity_iff`](../Panini/Whole/BeforeContact.lean) | 29 |
| Resolve the sit exception and competing svādi, onset and possessive grants to determine whether t voices to d | [`DesignationOrder.dental_iff`](../Panini/Whole/DesignationOrder.lean) | 6 |
| Characterize ordinary and specially licensed Vedic stems including the mixed effects required by ṛkvat | [`DesignationOrder.reading_iff`](../Panini/Whole/DesignationOrder.lean) | 6 |
| Recover all conditions on a connected genitive, compound status and Vedic register from the patyā and patinā alternatives | [`DesignationOrder.instrumental_iff`](../Panini/Whole/DesignationOrder.lean) | 4 |
| Compute liquid grade and internal us against every competing ordinary output, retaining the right tail | [`JunctionScope.join_iff`](../Panini/Whole/JunctionScope.lean) | 6 |
| Separate independent and optional bars on the direct-case contraction and grade an a-vowel after release | [`JunctionScope.direct_iff`](../Panini/Whole/JunctionScope.lean) | 6 |
| Suppress ec expansion for e and o while retaining ai and au expansion and deriving the glide before the ending edit | [`JunctionScope.resolve_iff`](../Panini/Whole/JunctionScope.lean) | 5 |
| Compute demonstrative loss, Vedic retention and subsequent vowel junction across a complete pair of words | [`JunctionScope.readings_iff`](../Panini/Whole/JunctionScope.lean) | 6 |
| Derive ḍāc eligibility from the repeated phones and recover the surviving material of both copies | [`JunctionScope.hearing_iff`](../Panini/Whole/JunctionScope.lean) | 2 |
| Identify all words that distinguish two readings of the river rule in a pool of rival analyses. | [`NamePool.difference_iff`](../Panini/Whole/NamePool.lean) | 7 |
| Exact conditions on the analyses and count under which inflected words distinguish the river exception. | [`NamePool.observable`](../Panini/Whole/NamePool.lean) | 7 |
| Derive the possessive stems through matup, lexical priority, obligatory or optional v and Vedic nuṭ | [`PossessiveEdges.possess_iff`](../Panini/Whole/PossessiveEdges.lean) | 12 |
| Recover the ranked comparative or superlative after n-lopa and the Vedic onset conditioned by its history | [`PossessiveEdges.degree_words`](../Panini/Whole/PossessiveEdges.lean) | 6 |
| Check the governing preverb and recover the joined ay member including the two intervening sounds of prati | [`PossessiveEdges.ay_member`](../Panini/Whole/PossessiveEdges.lean) | 5 |
| Recover both variants of the pari compound and invert the immediate neighbor from the result of the contact | [`PossessiveEdges.pari_members`](../Panini/Whole/PossessiveEdges.lean) | 3 |
| Derive parigha and paligha from the instrument name and recover the root, governing prefix and sense | [`PossessiveEdges.bar_words`](../Panini/Whole/PossessiveEdges.lean) | 4 |
| Resolve both directional cases and marked substitution extent, transferring an edge operation only to a lone sound | [`PronounBoundary.check_iff`](../Panini/Whole/PronounBoundary.lean) | 6 |
| Place the yaṇ proposal on the adjacent left term with an explicit singleton history and untouched flanks | [`PronounBoundary.Glide.run_iff`](../Panini/Whole/PronounBoundary.lean) | 7 |
| Trace middle śānac through marker removal, adjacency and the initial ī replacement of sitting ās | [`PronounBoundary.Sitting.run_iff`](../Panini/Whole/PronounBoundary.lean) | 12 |
| Resolve the intervening sup and expose the single-referent pronoun edit before a suffix or a compound member | [`PronounBoundary.Visibility.front_iff`](../Panini/Whole/PronounBoundary.lean) | 3 |
| Enumerate the rai and jarā proposals only with a surviving ending, preserving optionality and shortened compound members | [`PronounBoundary.Visibility.names_iff`](../Panini/Whole/PronounBoundary.lean) | 4 |
| Form tāsi and determine the actual suffix that removes its s or turns it into h | [`RepeatedAffix.future_iff`](../Panini/Whole/RepeatedAffix.lean) | 7 |
| Preserve the identity of the s of as after the a loss induced by an apit sārvadhātuka | [`RepeatedAffix.being_eq`](../Panini/Whole/RepeatedAffix.lean) | 5 |
| Apply the dīdhīṅ and vevīṅ grade prohibition before testing surviving ī for loss | [`RepeatedAffix.longWord_iff`](../Panini/Whole/RepeatedAffix.lean) | 3 |
| Resolve overlapping short u grants on the root before lengthening at the unaltered liquid | [`RepeatedAffix.contactWord_iff`](../Panini/Whole/RepeatedAffix.lean) | 3 |
| Recover every licensed lexical entry and reduplication history of a Vedic citation under finite or nominal agreement | [`RepeatedAffix.Verse.recover_iff`](../Panini/Whole/RepeatedAffix.lean) | 6 |
| Resolve lexical, affix and preverb sources of retroflexion with shape, motion, repetition and source-specific prohibitions | [`SibilantExceptions.readings_iff`](../Panini/Whole/SibilantExceptions.lean) | 14 |
| Derive strong status and resolve the competing num licenses and reduplicated participial exceptions | [`StemNasalPosition.Strong.strong_iff`](../Panini/Whole/StemNasalPosition.lean) | 8 |
| Recover the accented lexical substitution or the treatment of an ordinary neuter at its actual case boundary | [`StemNasalPosition.Neuter.neuter_iff`](../Panini/Whole/StemNasalPosition.lean) | 5 |
| Identify both successive cuts and the surviving accent in anaḍuh before su | [`StemNasalPosition.Oxen.ox_iff`](../Panini/Whole/StemNasalPosition.lean) | 3 |
| Resolve earlier-action ktvā and the yad veto before distinguishing īnam and ī in four simple absolutives | [`StemNasalPosition.Earlier.alternatives_iff`](../Panini/Whole/StemNasalPosition.lean) | 4 |
| Recover witnessed short śi histories and prove the two paths to final ā or to āni and āṇi | [`VerseRetention.words_iff`](../Panini/Whole/VerseRetention.lean) | 6 |
| Invert the strings and insertion grounds after independent suṭ, resolving the two pari paths and the competition at final m of sam | [`SutAfter.run_iff`](../Panini/Whole/SutAfter.lean) | 15 |
| Continuous clauses retain the licensed onset readings at both joins across arbitrary action lists | [`TripContinuous.run_iff`](../Panini/Whole/TripContinuous.lean) | 130 |
| The direct continuous reader recovers the full trace exactly for every generated spelling | [`TripContinuous.reader`](../Panini/Whole/TripContinuous.lean) | 130 |
| Compute the exact range of episode counts from continuous text under a given register and school | [`TripContinuous.counts`](../Panini/Whole/TripContinuous.lean) | 130 |
| Recover the masculine names and net reading from one lexical analysis while retaining the water veto and the six excavation choices | [`ToolRivals.stems_iff`](../Panini/Whole/ToolRivals.lean) | 14 |
| Recover the naming analysis and agent assignment from the two nouns and their finite verb. | [`FordScene.sound_complete`](../Panini/Whole/FordScene.lean) | 50 |
| Distinguish the river reading in a whole clause even with a choice of which noun controls the finite verb. | [`FordScene.difference`](../Panini/Whole/FordScene.lean) | 50 |
| Read both contacts from citation strings and derive exactly the licensed continuous spellings | [`FordContact.join_iff`](../Panini/Whole/FordContact.lean) | 10 |
| Recover the subject and arbitrary short-a object base from every licensed reading before paśyati | [`FordContact.reader`](../Panini/Whole/FordContact.lean) | 10 |
| Derive a possessor, the object of seeing and the present finite verb from shared participant records. | [`FordSight.exact`](../Panini/Whole/FordSight.lean) | 65 |
| Recover a licensed derivation of the continuous clause from its possession evidence, object formation and two junctions. | [`FordJoined.exact`](../Panini/Whole/FordJoined.lean) | 75 |
| Identify every continuous spelling gained under the non-name river reading, allowing competing lexical analyses. | [`FordJoined.extra_iff`](../Panini/Whole/FordJoined.lean) | 75 |
| Adding the disputed reading to any finite pool of rivals contributes either six new connected spellings or none. | [`FordJoined.six_or_zero`](../Panini/Whole/FordJoined.lean) | 75 |
| Compute the 28 attainable stems across all analyses and verify a witness for each under both readings | [`FordCatalog.image_iff`](../Panini/Whole/FordCatalog.lean) | 15 |
| Recover exactly the connected readings licensed by a fixed hiatus and doubling policy | [`FordSchools.run_iff`](../Panini/Whole/FordSchools.lean) | 13 |
| Decide inclusion of two reading policies for every supported object and either initial treatment | [`FordSchools.inclusion`](../Panini/Whole/FordSchools.lean) | 13 |
| Single ty is shared while tty and shortened ti distinguish the linked policy settings for each nasal | [`FordSchools.linked_variants`](../Panini/Whole/FordSchools.lean) | 13 |
| One fixed lexical inventory reproduces any spoken observation admitted by either reading of the crossing rule. | [`FordLanguage.closure`](../Panini/Whole/FordLanguage.lean) | 78 |
| Exhaust all continuous strings over the allowed participants and analyses at one fixed reading policy. | [`FordLanguage.language_iff`](../Panini/Whole/FordLanguage.lean) | 78 |
| The singular seeing event reaches both local i and y spellings for the licensed place or time adverb after the subject and object junctions | [`FordAdverb.run_iff`](../Panini/Whole/FordAdverb.lean) | 121 |
| The fourth word preserves the disputed river reading exactly when an eligible event and locative leave avatāra unmasked | [`FordAdverb.visible_iff`](../Panini/Whole/FordAdverb.lean) | 121 |
| Recover the exact local readings and possible event orders for each surface of an eligible triple | [`FordSchedule.ordered`](../Panini/Whole/FordSchedule.lean) | 10 |
| Recover the object case, number and sup citation from completed nominal histories | [`FordPlural.citation_iff`](../Panini/Whole/FordPlural.lean) | 27 |
| Derive every licensed triple for a singular possessor and an arbitrary positive object count | [`FordPlural.exact`](../Panini/Whole/FordPlural.lean) | 65 |
| Derive the protected dual and the released feminine singular from ordinary matup through to the first join | [`FordProtection.run_iff`](../Panini/Whole/FordProtection.lean) | 47 |
| Discharge the unprotected ī assumption on every generated ford clause with the actual role and possessor history | [`FordProtection.clause_join`](../Panini/Whole/FordProtection.lean) | 66 |
| Recover the original front choices of every generated event and exclude protected hiatus from its actual subject | [`FordProtection.front_choices`](../Panini/Whole/FordProtection.lean) | 72 |
| Recover the shared possessive subject, every admissible bearer and all possible episode counts from two continuous sentences. | [`TripFord.complete`](../Panini/Whole/TripFord.lean) | 152 |
| Three annotated judgments separate all observable settings for the river rule and the two first-contact options. | [`FordTests.identifies`](../Panini/Whole/FordTests.lean) | 78 |
| No collection of positive or negative spelling judgments with free lexical explanations can separate the two naming readings. | [`FordTests.unannotated`](../Panini/Whole/FordTests.lean) | 78 |
| Recover the single diphthong of auṭ, excluding dual pragṛhya and expansion before p. | [`FordNumberEdge.dual_history`](../Panini/Whole/FordNumberEdge.lean) | 4 |
| Classify all three accusatives at pa with teacher-dependent doubling of plural n, retention of dual au and the singular nasal options. | [`FordNumberEdge.bySchool_iff`](../Panini/Whole/FordNumberEdge.lean) | 32 |
| License both contacts of a short-a-initial object in each number and recover the whole spelling | [`FordNumberJoin.run_iff`](../Panini/Whole/FordNumberJoin.lean) | 38 |
| Follow both contacts from rival names, case assignment and a positive object count to a continuous spelling. | [`FordCounted.exact`](../Panini/Whole/FordCounted.lean) | 100 |
| Compute when the naming dispute adds six, three or zero spellings across all object counts. | [`FordCounted.contrast`](../Panini/Whole/FordCounted.lean) | 100 |
| Classify a whole spelling with the two contact policies given in advance. | [`FordConsistent.combine_iff`](../Panini/Whole/FordConsistent.lean) | 38 |
| Isolate the sole conflict between the linked hiatus option and doubled plural n before paśyati. | [`FordConsistent.difference`](../Panini/Whole/FordConsistent.lean) | 10 |
| Removing the lone incompatible plural spelling gives precisely the union over fixed policies in every number. | [`FordConsistent.consistent_readings`](../Panini/Whole/FordConsistent.lean) | 38 |
| Check every step and the admission evidence for a complete singular history under a fixed recitation policy | [`FordExecution.derivation`](../Panini/Whole/FordExecution.lean) | 78 |
| Accept continuous evidence exactly when a licensed nominal analysis survives a fixed treatment of both junctions. | [`FordEvidence.check_iff`](../Panini/Whole/FordEvidence.lean) | 100 |
| Two passes over positive evidence recover at most two incompatible observations whenever no one linked policy works. | [`FordEvidence.counterexample`](../Panini/Whole/FordEvidence.lean) | 100 |
| Reconstruct a legal complete history from two consecutive blocks of vowel edits and a finality check. | [`IkPhases.sound`](../Panini/Whole/IkPhases.lean) | 8 |
| Interchange one glide and a following contraction at any pair of positions, including their one possible overlap | [`IkSwap.swap`](../Panini/Whole/IkSwap.lean) | 8 |
| Enumerate every partial or complete glide result once by choosing a subset of the original sites in left to right order | [`IkSlideScan.scan_iff`](../Panini/Whole/IkSlideScan.lean) | 8 |
| A scan of homogeneous blocks reaches exactly the endpoints of all contraction schedules, including partial ones. | [`IkMergeScan.scan_iff`](../Panini/Whole/IkMergeScan.lean) | 6 |
| The number of glide sites survives every sequence of homogeneous contractions including the liquid family | [`IkBudget.invariant`](../Panini/Whole/IkBudget.lean) | 6 |
| A contraction phase followed by a glide phase recovers all and only the outputs of arbitrary interleavings on every finite phone string. | [`IkOutputs.complete`](../Panini/Whole/IkOutputs.lean) | 8 |
| Characterize all finished histories of consecutive i i a blocks by independent ya and iya results | [`IkBlocks.histories`](../Panini/Whole/IkBlocks.lean) | 8 |
| Each i i a block doubles the number of distinct finished outputs with no added separator | [`IkBlocks.count`](../Panini/Whole/IkBlocks.lean) | 8 |
| Derive all seven ordinary joint spans from a or ā and thirteen following vowels, preserving the liquid in ar and al | [`PlainA.run_iff`](../Panini/Whole/PlainA.lean) | 3 |
| Checking arbitrary proposals without priority accepts precisely the generated substitution, including both phones at a liquid onset | [`PlainA.accept_iff`](../Panini/Whole/PlainA.lean) | 3 |
| At an unprotected word-final ec, retain the first vowel only for e and o before short a and expand all other contacts with quantity intact. | [`PlainEc.run_iff`](../Panini/Whole/PlainEc.lean) | 2 |
| At any exposed vowel the two shortening grants require a plain designation and exclude protected Vedic āṅ. | [`VowelShort.reasons_iff`](../Panini/Whole/VowelShort.lean) | 21 |
| Complete the ordinary contact for every vowel on both sides after designation and independent protection. | [`VowelEdge.exact`](../Panini/Whole/VowelEdge.lean) | 25 |
| Count distinct complete sequences at all thirteen finals, including both iti exceptions and the liquid contrast | [`VowelAlternatives.output_count`](../Panini/Whole/VowelAlternatives.lean) | 25 |
| Characterize all six possible spelling and history counts directly from the designation context and shortening grounds | [`VowelAlternatives.tally_iff`](../Panini/Whole/VowelAlternatives.lean) | 25 |
| Recognize the unique pronunciation with two explanations and distinguish its two sources | [`VowelAlternatives.twice_iff`](../Panini/Whole/VowelAlternatives.lean) | 25 |
| Check high-vowel dual histories through protected ī and ū or obligatory external expansion of unprotected au. | [`VowelDual.run_iff`](../Panini/Whole/VowelDual.lean) | 33 |
| Recover the inflected word and determine when the earlier case junction licenses the ordinary dual designation. | [`VowelDual.boundary`](../Panini/Whole/VowelDual.lean) | 35 |
| Classify joined short-a neuter words in e from every case and count at every vowel onset. | [`VowelDual.runE_iff`](../Panini/Whole/VowelDual.lean) | 30 |
| Recover all ordinary vowel pairs that license the given span through either a primary or an optional route. | [`VowelReader.inverse`](../Panini/Whole/VowelReader.lean) | 25 |
| Enumerate the legal complete histories of arbitrarily many overlapping ordinary vowel boundaries, including shortening and expansion. | [`VowelChain.exact`](../Panini/Whole/VowelChain.lean) | 25 |
| A terminating stack search recovers exactly the complete chain outputs without enumerating the orders of independent contractions | [`VowelOrders.language`](../Panini/Whole/VowelOrders.lean) | 25 |
| Classify ambiguity of the direct dual and locative singular before an arbitrary finite set of possible continuations. | [`VowelEvidence.overlap`](../Panini/Whole/VowelEvidence.lean) | 30 |
| Characterize when a variable following pronunciation can hide a dual ending after the entire right sequence is resolved. | [`VowelEvidence.ambiguous`](../Panini/Whole/VowelEvidence.lean) | 30 |
| Recover each edit of a complete schedule and prove the exact phone and vowel balances, consonant order and preservation of vowel-free blocks. | [`VowelSafety.finished`](../Panini/Whole/VowelSafety.lean) | 25 |
| Characterize attainment of the sharp history count by the existence of two distinct licensed spans at every reachable boundary. | [`VowelBound.maximal_iff`](../Panini/Whole/VowelBound.lean) | 25 |
| Classify all triples by the two sets of completed sound strings after choosing the left or right site first | [`VowelCollisions.classification`](../Panini/Whole/VowelCollisions.lean) | 25 |
| Derive the precise case and number of an agent, object or locus in final e and check the full joined phrase. | [`VowelCase.paths_iff`](../Panini/Whole/VowelCase.lean) | 37 |
| Check a proposed technical citation and its numbered case against the same nominal history that supplies the final e. | [`VowelCase.technical`](../Panini/Whole/VowelCase.lean) | 37 |
| Recover both the unknown body and count from any joined neuter e before a known continuation | [`VowelTail.read_iff`](../Panini/Whole/VowelTail.lean) | 30 |
| Read all eighteen third-person present citations back to lexical reading and grammatical number. | [`VowelVerb.spoken_iff`](../Panini/Whole/VowelVerb.lean) | 23 |
| Identify the three Sight events in all three number columns with a separate word at pause. | [`VowelVerb.run_iff`](../Panini/Whole/VowelVerb.lean) | 23 |
| Connected locative adverbs distinguish retained dual hiatus from singular pūrvarūpa after nominal e. | [`VowelAdverb.sound_complete`](../Panini/Whole/VowelAdverb.lean) | 57 |
| The output determines the entire connected adverb analysis even across different nominal bodies and cases. | [`VowelAdverb.unique_request`](../Panini/Whole/VowelAdverb.lean) | 57 |
| Recognize a whole event view from one noun contact and a separate paused verb. | [`VowelClause.forward`](../Panini/Whole/VowelClause.lean) | 55 |
| Give an actual realizing scene for every reading of the two observed pieces and recover every possible scene up to its audible fields. | [`VowelClause.inverse`](../Panini/Whole/VowelClause.lean) | 55 |
| Two distinct compatible scene readings exist exactly when both the joined noun and the finite verb are dual. | [`VowelClause.ambiguity`](../Panini/Whole/VowelClause.lean) | 55 |
| Verify a shared event through the selected adverb, case, agreement and joined noun. | [`VowelScene.run_iff`](../Panini/Whole/VowelScene.lean) | 81 |
| Recover all phrase readings without a supplied adverb, stem dictionary, noun boundary or verb analysis. | [`VowelScene.inverse`](../Panini/Whole/VowelScene.lean) | 81 |
| Without any supplied adverb request, a second scene can change only the role, and requires two duals. | [`VowelScene.unique`](../Panini/Whole/VowelScene.lean) | 81 |
| A known vowel continuation determines the count and unsegmented IAST body of every licensed neuter e reading | [`VowelWritten.read_iff`](../Panini/Whole/VowelWritten.lean) | 30 |
| Recover the full preceding text and final event and number from any concatenation with a generated present. | [`VerbTail.run_iff`](../Panini/Whole/VerbTail.lean) | 23 |
| Replace the actual final s of an unsegmented dual through ru and check exact recovery of the preceding text. | [`VerbTail.dual_at_pause`](../Panini/Whole/VerbTail.lean) | 2 |
| Decide exact scene compatibility at every word and phone division of a printed clause. | [`VowelPrint.inverse`](../Panini/Whole/VowelPrint.lean) | 81 |
| A change of scene with the same printed text preserves both numbers, action, adverb and stem spelling. | [`VowelPrint.shared`](../Panini/Whole/VowelPrint.lean) | 81 |
| Enumerate all realizable readings of a string without a supplied word break, phone segmentation, stem dictionary or event. | [`VowelReadings.exact`](../Panini/Whole/VowelReadings.lean) | 81 |
| Each ambiguous digraph doubles the readings of a licensed clause. Two duals supply one additional independent factor of two. | [`VowelReadings.multiplicity`](../Panini/Whole/VowelReadings.lean) | 81 |
| Derive the base, internal spelling of the tail and dual status from any masculine or neuter short-a request. | [`DeclBefore.run_iff`](../Panini/Whole/DeclBefore.lean) | 3 |
| Match every pre-pause tail with its counted cell, a full same-word source path and the final n prohibition. | [`DeclBefore.licensed`](../Panini/Whole/DeclBefore.lean) | 5 |
| Derive all five s endings before atra and adhunā with the two possible spellings after long ā | [`DeclSibilant.exact`](../Panini/Whole/DeclSibilant.lean) | 47 |
| Distinguish nominal m from a root-final m which feeds nasal insertion after a short vowel. | [`DeclStops.fromM_a`](../Panini/Whole/DeclStops.lean) | 3 |
| Before atra or adhunā keep inflectional m and long-vowel ān unchanged and require ād for āt, with no pause alternative. | [`DeclStops.exact`](../Panini/Whole/DeclStops.lean) | 6 |
| The nine written suffixes preserve the exact order of ordinary, protected and optional hiatus outcomes before atra or adhunā. | [`DeclVowel.exact`](../Panini/Whole/DeclVowel.lean) | 21 |
| Restoring any stem body gives exactly the spellings licensed at the full word boundary, with or without locative force. | [`DeclVowel.table_iff`](../Panini/Whole/DeclVowel.lean) | 25 |
| Replay the nasal decision, number tag and the licensed contact on the same pre-pause tail. | [`DeclContact.history`](../Panini/Whole/DeclContact.lean) | 80 |
| Derive the complete list of joined forms in each of 42 cells, under a supported adverb reading. | [`DeclContact.outputs`](../Panini/Whole/DeclContact.lean) | 78 |
| Characterize all joined spellings, including rejection of malformed stems, impossible counts and unsupported adverb requests. | [`DeclContact.exact`](../Panini/Whole/DeclContact.lean) | 80 |
| Any checked case plan can feed either adverb at every positive count without losing admitted cells. | [`DeclContact.derive_iff`](../Panini/Whole/DeclContact.lean) | 80 |
| Recover the complete set of short-a readings of an arbitrary joined spelling in both genders. | [`DeclReading.inverse`](../Panini/Whole/DeclReading.lean) | 80 |
| Two readings with any output in common agree on the complete ordered list of options in the short-a adverb experiment. | [`DeclReading.indistinguishable`](../Panini/Whole/DeclReading.lean) | 80 |
| Characterize indistinguishable readings even if both stems, numbers, genders and adverb requests are unknown. | [`DeclReading.criterion`](../Panini/Whole/DeclReading.lean) | 80 |
| Recover an entire joined paradigm by restricting the corresponding analysis at pause to one number. | [`DeclReading.fixed`](../Panini/Whole/DeclReading.lean) | 80 |
| Recover exactly the cells generated at some population from a fixed short-a headword, gender, case ground and adverb | [`DeclEvidence.exact`](../Panini/Whole/DeclEvidence.lean) | 98 |
| A generated form has one reading except in two dual pairs whose spelling and licensing grounds are characterized exactly | [`DeclEvidence.size_of_output`](../Panini/Whole/DeclEvidence.lean) | 100 |
| A coherent actor and focus select one of six rows at every positive count before the licensed adverb. | [`DeclParty.run_iff`](../Panini/Whole/DeclParty.lean) | 87 |
| Check an unsegmented noun and adverb against the focused role and count of the same event. | [`DeclParty.read_iff`](../Panini/Whole/DeclParty.lean) | 87 |
| Recover stem, case, gender, nominal and verbal numbers, adverb and verb without supplied word cuts or headwords. | [`DeclClause.inverse`](../Panini/Whole/DeclClause.lean) | 105 |
| Characterize every alternative scene after a single successful reading. | [`DeclClause.alternatives`](../Panini/Whole/DeclClause.lean) | 105 |
| A dual or plural finite word forces a unique stem spelling and grammatical number even when the noun and adverb are unsegmented. | [`DeclClause.nonsingular`](../Panini/Whole/DeclClause.lean) | 105 |
| For either plural in ebhyo a longer nominative competes exactly when the verb is singular. | [`DeclClause.singular`](../Panini/Whole/DeclClause.lean) | 105 |
| Determine all attainable counts of semantically licensed analyses for each transitive event and verbal number at a present time. | [`DeclSpectrum.possible_spectrum`](../Panini/Whole/DeclSpectrum.lean) | 105 |
| Restrict short-a clause generation to neuter dual direct cases and singular locative with a supplied phone analysis | [`DeclRefine.possible_iff`](../Panini/Whole/DeclRefine.lean) | 106 |
| Exact image of neuter e derivations among full short-a readings including the anusvāra exclusion | [`DeclRefine.generated`](../Panini/Whole/DeclRefine.lean) | 106 |
| Resolve nominal m, n and t before short a with any remaining phones, preserving the rest of the following word. | [`DeclOpenStops.exact`](../Panini/Whole/DeclOpenStops.lean) | 6 |
| Resolve five nominal s endings before any short-a onset, retaining the complete remainder and both ā spellings. | [`DeclOpenS.exact`](../Panini/Whole/DeclOpenS.lean) | 23 |
| Every ordinary short-a continuation preserves the suffix table and its ordered alternatives through the whole following tail. | [`DeclOpenVowel.exact`](../Panini/Whole/DeclOpenVowel.lean) | 47 |
| Restore any stem and check each open continuation against a history of the full vowel contact. | [`DeclOpenVowel.sound_complete`](../Panini/Whole/DeclOpenVowel.lean) | 25 |
| Resolve every nominal ending before a short a with arbitrary remaining phones. | [`DeclOpen.contacts`](../Panini/Whole/DeclOpen.lean) | 76 |
| For every stem and argument the whole material after the initial a survives every contact choice. | [`DeclOpen.exact`](../Panini/Whole/DeclOpen.lean) | 88 |
| A right-to-left pass emits all and only the licensed products of contacts for an arbitrary finite argument list. | [`DeclLine.exact`](../Panini/Whole/DeclLine.lean) | 88 |
| Recover the finite word and all admitted contacts in a clause with an arbitrary positive number of mentions. | [`DeclLine.complete`](../Panini/Whole/DeclLine.lean) | 107 |
| Recover all eligible counted roles and nominal bodies for one cut independently of the following encodable material. | [`DeclChunk.continuation`](../Panini/Whole/DeclChunk.lean) | 88 |
| Preserve exactly the licensed clauses in which repeated participant identities keep the same cardinality across mentions. | [`DeclIdentity.complete`](../Panini/Whole/DeclIdentity.lean) | 107 |
| Classify every role reversal for two fixed short-a nouns in a single continuous clause, including all optional pronunciations. | [`DeclPair.criterion`](../Panini/Whole/DeclPair.lean) | 107 |
| Compare the earlier ambiguity test at pause with the entire unsegmented clause containing the adverb. | [`DeclPair.preserves`](../Panini/Whole/DeclPair.lean) | 109 |
| Count distinct written products for a fixed argument list without generating contact alternatives | [`DeclProduct.join_size`](../Panini/Whole/DeclProduct.lean) | 88 |
| Count distinct clauses for a fixed frame and fixed mentions including adverb and finite verb checks | [`DeclProduct.run_size`](../Panini/Whole/DeclProduct.lean) | 107 |
| Any locally coherent interpretation has the same clause spellings as its globally consistent representative. | [`DeclRepresent.clause`](../Panini/Whole/DeclRepresent.lean) | 107 |
| Read unmarked boundaries and an unknown number of mentions with one consistent event and no stem dictionary. | [`DeclInverse.inverse`](../Panini/Whole/DeclInverse.lean) | 107 |
| Every locally generated spelling has a reading whose participant identities can be assigned consistently. | [`DeclInverse.restore`](../Panini/Whole/DeclInverse.lean) | 107 |
| Retrieve any reading by its index without generating the preceding alternatives and check it against the full event. | [`DeclFast.gets`](../Panini/Whole/DeclFast.lean) | 107 |
| No printed nominal region of length n plus two supports more than twice three to the n distinct realizable readings. | [`DeclBound.ceiling`](../Panini/Whole/DeclBound.lean) | 107 |
| For each length, predicate, cue and agreement construct a complete list of actual readings attaining the universal ceiling. | [`DeclBound.attained`](../Panini/Whole/DeclBound.lean) | 107 |
| Characterize all unspaced inputs admitting the maximum number of distinct readings with consistent participant assignments. | [`DeclExtremal.classify`](../Panini/Whole/DeclExtremal.lean) | 107 |
| Every order that visits each nominal junction once yields all and only the licensed joined texts. | [`DeclAgenda.exact`](../Panini/Whole/DeclAgenda.lean) | 88 |
| Indexed selection recovers every realizable clause reading accepted by a finite machine on the nominal tags. | [`DeclQuery.gets`](../Panini/Whole/DeclQuery.lean) | 107 |
| Specialize an unspaced reading to every compatible assignment of participants and recover all conditions for its replay. | [`DeclReplay.replay`](../Panini/Whole/DeclReplay.lean) | 107 |
| Decide whether one returned reading matches a concrete assignment and genuinely replays the observation. | [`DeclReplay.check_iff`](../Panini/Whole/DeclReplay.lean) | 107 |
| Recover a two-party interpretation from the general chart with no supplied word boundaries. | [`DeclReplay.pair`](../Panini/Whole/DeclReplay.lean) | 107 |
| Licit noun entries, roles, shared identities and agreement give exactly the produced clauses for any permutation of the contacts. | [`DeclProgram.complete`](../Panini/Whole/DeclProgram.lean) | 107 |
| Each retrieved reading has a vocabulary-supported event giving the same text in every full contact order, and every such reading is retrieved. | [`DeclProgram.inverse`](../Panini/Whole/DeclProgram.lean) | 107 |
| A concrete interpretation of a licensed line checks at precisely one address in the constrained reader. | [`DeclProgram.position`](../Panini/Whole/DeclProgram.lean) | 107 |
| Classify all remaining masculine roles at a fixed ending under verbal agreement and contact with the rest of the utterance. | [`DeclRoles.continuation`](../Panini/Whole/DeclRoles.lean) | 88 |
| Recover all noun spans under the derived vocabulary from the clause that every nominal visitation order can generate. | [`DeclSpans.cuts`](../Panini/Whole/DeclSpans.lean) | 107 |
| In the instrument and locus vocabulary the joined spelling determines the ordered headwords and every grammatical number under either lexical policy. | [`DeclRecover.determine`](../Panini/Whole/DeclRecover.lean) | 121 |
| Within the 28 headwords, asking for exactly one agent and one object eliminates all readings or keeps half or all of them. | [`DeclGrid.reduction`](../Panini/Whole/DeclGrid.lean) | 121 |
| A supplied river analysis changes the readings of a complete utterance exactly when no supplied name masks it and a realizable event using the crossing noun has lexical evidence for every mention | [`DeclSupply.observable`](../Panini/Whole/DeclSupply.lean) | 121 |
| Adding one synthetic masculine entry permits two distinct headword sequences with different object numbers in the same spelling under every full schedule. | [`DeclLimit.collision`](../Panini/Whole/DeclLimit.lean) | 107 |
| Recover a journey, a sighting and a further joined clause whose first mention names the same patient. | [`DeclFollow.exact`](../Panini/Whole/DeclFollow.lean) | 219 |
| Derive the active agent and alternative object, instrument and support proposals from one unlabelled event. | [`DeclGround.exact`](../Panini/Whole/DeclGround.lean) | 5 |
| With no positive goals and no principal bearer, support requires the effect of a chief reference goal on an actual participant. | [`DeclGround.incidental_support`](../Panini/Whole/DeclGround.lean) | 5 |
| From an ordered list of unlabelled referents, derive all permitted roles and names, check their cases, and realize the clause in the supplied order. | [`DeclIntent.complete`](../Panini/Whole/DeclIntent.lean) | 112 |
| Without supplied grammatical roles, indexed recognition of the unspaced clause returns exactly the fully realized participant assignments under any valid schedule. | [`DeclIntent.bidirectional`](../Panini/Whole/DeclIntent.lean) | 112 |
| Find every controller and arbitrary finite sequence of participant mentions compatible with a text, without assuming their number or order. | [`DeclRosterExact.exact`](../Panini/Whole/DeclRosterExact.lean) | 112 |
| A complete controller and assignment occurs at a single address precisely when every full schedule can generate the text with those referents. | [`DeclRosterExact.generate`](../Panini/Whole/DeclRosterExact.lean) | 112 |
| With disjoint names and the core plan, a recovered tag sequence uniquely determines the actor and the entire route. | [`DeclRefer.injective`](../Panini/Whole/DeclRefer.lean) | 5 |
| For disjoint names in the 28-entry vocabulary and one overt agent and object there are at most two full participant assignments. | [`DeclTwo.ceiling`](../Panini/Whole/DeclTwo.lean) | 20 |
| The singular spelling fixes both roles while every pair of referents from the two name groups yields a licensed event analysis. | [`DeclShared.valid`](../Panini/Whole/DeclShared.lean) | 112 |
| Shared names multiply the exact number of referential readings of one fixed singular clause under the core role plan. | [`DeclShared.count`](../Panini/Whole/DeclShared.lean) | 5 |
| Compare every live role against all rivals with independent scope on one visible slot, including three-way competition. | [`DeclPriority.resolve_iff`](../Panini/Whole/DeclPriority.lean) | 2 |
| The five tests on the shared event give exactly the unranked role grants, distinguishing desired from incidental objects | [`DeclProfile.proposed`](../Panini/Whole/DeclProfile.lean) | 5 |
| At every attainable set of competing proposals, the selected designation can be read back from the generated unspaced clause. | [`DeclProbe.spoken`](../Panini/Whole/DeclProbe.lean) | 59 |
| For fixed event evidence, reading after single-name resolution finds precisely the assignments that win all their role comparisons and derive the surface text. | [`DeclResolve.exact`](../Panini/Whole/DeclResolve.lean) | 114 |
| Resolving roles before lexical expansion produces exactly the ranked reader's analyses on every valid schedule. | [`DeclPrune.generate`](../Panini/Whole/DeclPrune.lean) | 114 |
| With the catalog priority, allowing only winning objects to mediate location gives the same indexed analyses even for cyclic event graphs. | [`DeclFeedback.exact`](../Panini/Whole/DeclFeedback.lean) | 114 |
| Two complete passes in arbitrary orders settle the event roles for every reading of the clause under the catalog priority. | [`DeclSettle.exact`](../Panini/Whole/DeclSettle.lean) | 114 |
| Every complete sequence of effective role changes from blank labels gives precisely the readings of the indexed text parser. | [`DeclChanges.exact`](../Panini/Whole/DeclChanges.lean) | 114 |
| The sighting's patient must keep its actual identity in a third event whose roles settle under every maximal update sequence and whose text replays under every contact schedule. | [`DeclStory.exact`](../Panini/Whole/DeclStory.lean) | 226 |
| Read the three texts without specifying the traveler, episode count, final controller or mention sequence, retaining exactly the histories with linked identities. | [`DeclStory.recover`](../Panini/Whole/DeclStory.lean) | 226 |
| Infer the sighting's patient jointly with the traveler, episode count and third-clause analysis without assuming any of those choices. | [`DeclInfer.exact`](../Panini/Whole/DeclInfer.lean) | 226 |
| Selecting a linked report by position without forming all traveler and patient pairs finds every valid three-clause history. | [`DeclFactor.exact`](../Panini/Whole/DeclFactor.lean) | 226 |
| A compatible history determines one index and episode interval from the recovered patient, traveler and complete third-clause analysis. | [`DeclUnique.exact`](../Panini/Whole/DeclUnique.lean) | 226 |
| When a name and grammatical number specify one referent, the traveler and last controller identify a unique three-clause report across episode counts. | [`DeclReferents.index`](../Panini/Whole/DeclReferents.lean) | 226 |
| With exactly two overt direct participants and names distinguished by number, the earlier traveler alone determines the complete report. | [`DeclAnchored.index`](../Panini/Whole/DeclAnchored.lean) | 226 |
| If headword and number specify one referent, a traveler has at most two three-clause reports even with additional instruments and locations. | [`DeclLastActor.core`](../Panini/Whole/DeclLastActor.lean) | 226 |
| If the extended reading admits any three-clause report, one such report decides whether the strict reading keeps all reports in order or rejects every one. | [`DeclRiver.observed`](../Panini/Whole/DeclRiver.lean) | 226 |
| Independently varying the river reading in the sighting and the final clause returns precisely the reports derivable under both chosen policies. | [`DeclRiverScope.exact`](../Panini/Whole/DeclRiverScope.lean) | 226 |
| Any finite continuation of the three observations preserves the actual object and headword at each link, with complete role and spelling replay in every line. | [`DeclChain.exact`](../Panini/Whole/DeclChain.lean) | 226 |
| Selecting a path by index in a suffix table reaches every compatible finite continuation of the journey and sighting, without expanding the set of full histories. | [`DeclChainIndex.exact`](../Panini/Whole/DeclChainIndex.lean) | 226 |
| One indexed report determines whether the strict river reading eliminates every report across an arbitrary finite sequence of linked clauses. | [`DeclChainRiver.observed`](../Panini/Whole/DeclChainRiver.lean) | 226 |
| No fixed initial window of linked clauses predicts elimination by the strict river policy, even with the total length and number of broad reports. | [`DeclDelay.no_window`](../Panini/Whole/DeclDelay.lean) | 226 |
| For any ranking of the four grants, keep exactly those unranked readings whose overt roles admit one common simultaneous assignment, including the unmentioned participants. | [`DeclJoint.exact`](../Panini/Whole/DeclJoint.lean) | 112 |
| Solving the simultaneous object and location equations and retaining one common solution for all mentions returns the catalog reader in its original order. | [`DeclJoint.catalog_eq`](../Panini/Whole/DeclJoint.lean) | 7 |
| Recover linked histories of any finite length under a shared ranking, with one simultaneous solution for every event after the sighting, including hidden participants and cyclic support. | [`DeclJointPath.exact`](../Panini/Whole/DeclJointPath.lean) | 224 |
| Five acceptance bits suffice to choose a priority representative whose indexed reports are sound and complete for every linked history of the original order. | [`DeclJointOrders.transfer`](../Panini/Whole/DeclJointOrders.lean) | 224 |
| Two lexical switches and one priority order independently control a sighting and arbitrary linked events. The index recovers precisely the histories satisfying those choices. | [`DeclIntervention.exact`](../Panini/Whole/DeclIntervention.lean) | 224 |
| A single strict acceptance at any priority makes an entire linked text independent of both lexical switches at every priority. | [`DeclScopeChoice.independent`](../Panini/Whole/DeclScopeChoice.lean) | 135 |
| Every fixed list that identifies the joint priority and scope behavior from acceptance of linked texts contains at least seven questions. | [`DeclFixedTests.lower`](../Panini/Whole/DeclFixedTests.lean) | 135 |
| The priority and scope representative decoded from at most six adaptive acceptance answers recovers all and only the original linked histories, including episode counts. | [`DeclInterview.transfer`](../Panini/Whole/DeclInterview.lean) | 224 |
| On acyclic support graphs, every ranking and every sufficiently long sequence of complete passes yields exactly the text reader's simultaneous assignments for all overt mentions. | [`DeclRevisit.exact`](../Panini/Whole/DeclRevisit.lean) | 112 |
| For any ranking on an acyclic support graph, every terminal assignment from arbitrary effective changes agrees with the simultaneous text reader. | [`DeclFiniteChanges.exact`](../Panini/Whole/DeclFiniteChanges.lean) | 112 |
| On acyclic inputs, an order and lexical policy inferred from at most six answers recover precisely the linked histories that agree after every terminal sequence of effective role changes. | [`DeclStablePath.exact`](../Panini/Whole/DeclStablePath.lean) | 224 |
| With location priority, an acyclic line of arbitrary length can still change after any prescribed number of complete passes. | [`DeclWave.unbounded`](../Panini/Whole/DeclWave.lean) | 5 |
| Computing a role once per visit preserves the sharp reverse-pass bound on every nonempty line of controlled participants. | [`DeclSaved.sharp`](../Panini/Whole/DeclSaved.lean) | 5 |
| The finite verb's pitch is derived for the actual controller, case-marked preceding mentions, adverb and present form recovered from the unspaced text. | [`DeclPitch.exact`](../Panini/Whole/DeclPitch.lean) | 154 |
| The finite accent index addresses precisely the allowed retention and lowering histories for every aligned sequence of decoded clauses. | [`DeclPitchTrack.exact`](../Panini/Whole/DeclPitchTrack.lean) | 154 |
| An inferred priority and scope recover precisely the linked grammatical histories and their permitted finite-verb accent histories, with actor identities taken from each event. | [`DeclPitchReport.exact`](../Panini/Whole/DeclPitchReport.lean) | 266 |
| When the support dependencies are acyclic the same pitch index is sound and complete for the readings surviving all terminal role schedules in the connected derivation. | [`DeclPitchReport.stable`](../Panini/Whole/DeclPitchReport.lean) | 266 |
| In catalog order one index checks a journey and sighting, linked event interpretations, all schedules of contacts and the finite accents that the recovered actors permit. | [`DeclPitchReport.standard`](../Panini/Whole/DeclPitchReport.lean) | 268 |
| An observed finite pitch contour filters the catalog histories of each linked event before composition, keeping each reading exactly when there is a compatible accent derivation. | [`DeclHeard.exact`](../Panini/Whole/DeclHeard.lean) | 268 |
| With an unknown comparison actor, the reader uses each adjacent pair to interpret the heard finite-verb tones and retains exactly the compatible linked reports. | [`DeclAdjacent.exact`](../Panini/Whole/DeclAdjacent.lean) | 268 |
| Seven fixed binary questions remain necessary even when each answer may be any property of the entire set of grammatical reports for one linked input. | [`DeclReportTests.lower`](../Panini/Whole/DeclReportTests.lean) | 135 |
| The interview minimizing total cost across the 96 settings predicts every binary property of a future set of linked readings. | [`DeclUniform.predicts`](../Panini/Whole/DeclUniform.lean) | 29 |

## What the numbers mean

A path can run through a definition, a type or a proof term. The search stops at the first closed `RuleExact` theorem on each branch. It skips the certificate index, local coverage and inventory modules. Importing a theorem or mentioning a sūtra in a comment supplies no edge.

There are two reasons to avoid a completion percentage. A shared lemma may handle branches unused in a particular example. Also, a derivation can compute with a rule's procedure without citing its local theorem. For instance the general person proof checks both series, even when a specific example calls for only one. The rows overlap.

The audit checks that named support survives a rebuild. Expert review of the interpretations, a common input domain and the remaining interactions still require separate work.
