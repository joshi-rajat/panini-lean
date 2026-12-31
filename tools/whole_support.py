"""Find which individual RuleExact proofs support selected derivation theorems."""

from collections import deque
import csv
from pathlib import Path

from certification import check_export, require

# Minimum expected proof dependencies. Use the declaration, never an import
# or a comment, as the start of each walk.
ROOTS = (
    ("Evidence.validates", "Direct replay of short-a histories",
     "1.4.2 1.4.21 1.4.22 4.1.2 7.1.9 7.3.102 7.3.103 8.2.39 8.2.66 8.3.15 8.4.56"),
    ("Nouns.replay_iff", "Replay with case selection across both stem families",
     "1.4.103 1.4.104 8.2.1 8.2.2 8.2.3 8.2.7 8.2.8"),
    ("Unknown.all_analyses", "Inverse with unknown stem and supplied context",
     "1.4.21 1.4.22 4.1.2"),
    ("An.different", "Visibility after loss of n", "8.2.1 8.2.2 8.2.3 8.2.7 8.2.8"),
    ("Arguments.ordinary_word", "Ordinary arguments and prior expression",
     "2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 2.3.46"),
    ("Objects.complete", "Exceptions and optional case for objects",
     "2.3.2 2.3.3 2.3.12 2.3.14"),
    ("Alternatives.separation_count", "Alternatives in separation", "2.3.32"),
    ("Agreement.pair_iff", "Ordinary and teasing pairs of marked endings",
     "1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.106 1.4.107 1.4.108 3.4.78"),
    ("Origin.certified", "From the lexical entry for bhū to a finished path",
     "1.3.1 1.4.108 3.1.68 3.4.78 3.4.113"),
    ("Lexical.replay_iff", "Histories recovered from the observed spelling",
     "1.4.103 1.4.104 8.2.7 8.2.39"),
    ("Extent.recover", "Distinguishing covered extent from attainment",
     "2.3.5 2.3.6"),
    ("Means.reading", "Property versus substance in a means expression",
     "2.3.18 2.3.33"),
    ("Participants.generated", "Event data, source and recipient",
     "1.4.29 1.4.30 1.4.31 1.4.32 1.4.33 1.4.34 1.4.35 1.4.36 1.4.39 1.4.40 1.4.41 2.3.1 2.3.13 2.3.28"),
    ("Promotion.anger_target", "Prior expression after anger changes role",
     "1.4.37 1.4.38 2.3.1 2.3.2"),
    ("Promotion.place", "Promoted location in posture and dwelling",
     "1.4.45 1.4.46 1.4.48 2.3.2 2.3.36"),
    ("Entering.forms", "Entry with a registered location", "1.4.45 1.4.47 2.3.36"),
    ("ObjectsFromEvents.complete", "From ranked goals and effects to object cases",
     "1.4.49 1.4.50 1.4.51 2.3.2 2.3.3 2.3.12 2.3.14"),
    ("Hire.hidden_iff", "Alternative roles in a fixed-term exchange",
     "1.4.42 1.4.44 2.3.13 2.3.18"),
    ("Causee.distinguish", "Agent and object in the causative",
     "1.4.52 1.4.53 1.4.54 2.3.2 2.3.18"),
    ("Source.form", "Five source readings under the dependency heading",
     "1.4.23 1.4.24 1.4.25 1.4.26 1.4.27 1.4.28 2.3.1 2.3.28"),
    ("Separation.aligned", "Relative motion and the source endpoint",
     "1.4.23 1.4.24 2.3.28"),
    ("Joint.no_intersection", "Two case projections from a simultaneous designation",
     "1.4.42 1.4.43 2.3.2 2.3.18"),
    ("Instigation.outputs", "Both members of a causative event",
     "1.4.23 1.4.52 1.4.53 1.4.54 1.4.55 2.3.1 2.3.2 2.3.18 2.3.46"),
    ("Frame.certified", "Two nouns and a verb in a joined clause",
     "1.4.21 1.4.22 1.4.108 2.3.1 2.3.2 2.3.18 3.4.78 4.1.2"),
    ("Cooking.certified", "From instigation and benefit to a joined causative",
     "1.3.74 1.3.77 1.4.23 1.4.54 1.4.55 1.4.108 2.3.1 2.3.2 2.3.18 2.3.46 "
     "3.1.26 3.1.32 3.4.78 3.4.79 4.1.2 6.1.78 6.1.87 6.1.114 "
     "7.1.3 7.2.116 7.3.84 8.2.66 8.3.17 8.3.22"),
    ("Cooking.shared", "When two causative events can give the same sentence",
     "1.3.74 1.3.77 1.4.54 1.4.55 2.3.1 3.1.26 3.1.32"),
    ("Dependent.form", "Genitive competition, vetoes and restorations",
     "2.3.1 2.3.2 2.3.18 2.3.65 2.3.66 2.3.67 2.3.68 2.3.69 2.3.70 2.3.71"),
    ("Participle.stay_iff", "When the finite alternative survives",
     "3.2.124 3.2.125 3.2.126"),
    ("Participle.certified", "The origin of sat and the case of its object",
     "2.3.2 2.3.65 2.3.69 3.2.124 3.2.125 3.2.126 3.2.127 3.2.131 4.1.2"),
    ("Participle.every_count", "Replay an object analysis at every compatible count",
     "1.4.103 1.4.104 2.3.69 3.2.127 3.2.131"),
    ("Dependent.attainable", "Exactly when two live dependents can both take genitive",
     "2.3.65 2.3.66 2.3.67 2.3.68 2.3.69 2.3.70 2.3.71"),
    ("Meal.certified", "Past ingestion event, two genitives and the inflected place head",
     "1.1.26 1.2.46 1.4.23 1.4.45 1.4.49 1.4.54 2.3.66 2.3.68 2.3.69 "
     "3.1.93 3.2.102 3.4.76 4.1.2 6.1.88 8.2.30 8.2.36 8.2.66 8.3.15 8.3.23 8.4.55 8.4.59"),
    ("Meal.shared", "Three recoverable numbers in the joined place phrase",
     "1.4.45 1.4.49 1.4.54 2.3.68 3.2.102 3.4.76"),
    ("Phrases.complete", "From an unlabelled joined expression to a compatible replay",
     "1.3.74 1.4.45 1.4.55 2.3.68 3.1.26 3.2.102 3.4.76 4.1.2 8.2.30"),
    ("Phrases.inventory_iff", "All noun schedules for the three phrase families",
     "1.3.74 1.4.45 1.4.55 2.3.68 3.1.26 3.2.102 3.4.76 4.1.2 8.2.30"),
    ("GenitiveJoin.plans_iff", "Genitive compound permissions, bans and restorations",
     "2.2.8 2.2.9 2.2.10 2.2.11 2.2.12 2.2.13 2.2.14 2.2.15 2.2.16 2.2.17"),
    ("GovernedJoin.coarguments", "Compounds after competition under a shared governor",
     "2.2.8 2.2.12 2.2.13 2.2.14 2.3.1 2.3.65 2.3.66 2.3.67 2.3.68"),
    ("Meal.read_structure", "Both structural decisions for a joined place spelling",
     "2.2.8 2.2.13 2.3.68 3.2.102 3.4.76 4.1.2 8.2.30"),
    ("Participle.structure_iff", "A recovered participial object remains separate",
     "2.2.8 2.2.11 2.3.69 3.2.127 3.2.131"),
    ("Aka.compound_iff", "Agent expression, lexical restoration and special use of aka",
     "2.2.8 2.2.9 2.2.14 2.2.16 2.2.17 2.3.1 2.3.65 2.3.66 2.3.70"),
    ("Residual.routes_iff", "Residual genitive under a specified governor",
     "2.2.8 2.3.50"),
    ("Internal.modes", "Member order, stem status, gender and internal endings",
     "1.2.43 1.2.46 2.2.30 2.3.46 2.4.26 2.4.71 6.3.1 6.3.21 6.3.22 6.3.23 6.3.24"),
    ("Pairs.certified", "Separate words and genitive compounds before p",
     "1.2.43 1.2.46 1.4.21 1.4.22 2.2.8 2.2.9 2.2.16 2.2.17 2.2.30 2.3.46 "
     "2.3.50 2.3.65 2.3.70 2.4.26 2.4.71 4.1.2 6.3.21 6.3.22 8.2.66 8.3.15 "
     "8.3.23 8.3.37 8.4.59"),
    ("Joined.complete", "Recover compatible histories in the combined reader",
     "1.2.43 1.3.74 2.2.30 2.3.50 2.3.68 2.4.71 3.4.76 4.1.2 6.3.22"),
    ("Nested.eligible_iff", "Meaning, scope and case for a genitive node",
     "1.2.46 2.1.1 2.1.3 2.1.4 2.1.11 2.1.22 2.2.8 2.2.11 2.3.46 2.3.50"),
    ("Nested.exact_outputs", "All segmentations and bracketings of a nominal sequence",
     "1.2.46 2.1.1 2.1.4 2.2.8 2.3.50"),
    ("Nested.ambiguity_bound", "Bounding compound ambiguity by whole readings",
     "2.1.1 2.1.4 2.2.8 2.3.50"),
    ("Nested.agrees", "Reconstruction from meanings versus complete search",
     "1.2.46 2.1.1 2.1.3 2.1.4 2.1.11 2.1.22 2.2.8 2.3.46 2.3.50"),
    ("CompoundText.build_iff", "Ordering and deleting internal endings at arbitrary depth",
     "1.2.43 1.2.46 2.1.1 2.1.3 2.1.4 2.1.11 2.1.22 2.2.8 2.2.30 2.3.46 2.3.50 2.4.26 2.4.71 6.3.1 6.3.21 6.3.22 6.3.23 6.3.24"),
    ("CompoundText.checks", "Checking a grouping, case assignment and inflection together",
     "1.2.43 1.2.46 2.1.1 2.1.3 2.1.4 2.1.11 2.1.22 2.2.8 2.2.30 2.3.46 2.3.50 2.4.26 2.4.71 6.3.1 6.3.21 6.3.22 6.3.23 6.3.24 1.4.21 1.4.22 2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 4.1.2 8.2.39 8.2.66 8.3.15 8.4.56"),
    ("CompoundText.exact_ambiguity", "Recovering every licensed grouping with the same final history",
     "2.1.1 2.2.8 2.3.50 2.4.71"),
    ("CompoundText.multiply", "Counting inflected paths in terms of bracketings and pause alternatives",
     "2.2.8 2.3.28 2.4.71 4.1.2 8.2.66 8.3.15"),
    ("CompoundText.parse_generate", "Recovering lexical boundaries, grouping, case and number from a word",
     "2.1.1 2.2.8 2.3.28 2.3.50 2.4.71 4.1.2"),
    ("CompoundText.parse_check", "Witnessing each unsegmented reading by a replayable inflection",
     "1.2.43 1.2.46 2.1.1 2.1.3 2.1.4 2.1.11 2.1.22 2.2.8 2.2.30 2.3.46 2.3.50 2.4.26 2.4.71 6.3.1 6.3.21 6.3.22 6.3.23 6.3.24 1.4.21 1.4.22 2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 4.1.2 8.2.39 8.2.66 8.3.15 8.4.56"),
    ("CompoundText.how_many", "Counting precisely the hidden number choices for each reading",
     "2.1.1 2.2.8 2.3.50"),
    ("Stake.surface", "Transactional div with the preverb option and register override",
     "2.3.58 2.3.59 2.3.60 4.1.2"),
    ("Stake.cross", "Exactly when different object cases can share a final spelling",
     "2.3.58 2.3.59 2.3.60"),
    ("Stake.complete", "Three word tests decide correctness of four priorities",
     "2.3.2 2.3.58 2.3.59 2.3.60 4.1.2"),
    ("Stake.insufficient", "No two verbal frames determine agreement for all inputs",
     "2.3.2 2.3.58 2.3.59 2.3.60"),
    ("Stake.safe", "All priority scores that exclude extra spellings",
     "2.3.2 2.3.58 2.3.59 2.3.60"),
    ("Stake.covers", "All priority scores that preserve every expected spelling",
     "2.3.2 2.3.58 2.3.59 2.3.60"),
    ("Citation.checks", "Replaying a role and transmitted reading through noun inflection",
     "2.3.1 2.3.13 2.3.18 2.3.62 2.3.63 4.1.2 8.2.66 8.3.15"),
    ("Citation.readback", "Recovering a cited case slot and number without a raw count",
     "2.3.1 2.3.13 2.3.18 2.3.62 2.3.63"),
    ("Citation.gained", "Exactly when one more witness adds a spelling",
     "2.3.62 2.3.63"),
    ("Directive.marked", "Marked second singular imperative",
     "3.3.162 3.4.78 3.4.87 3.4.88 3.4.113 1.2.4"),
    ("Directive.exposes", "When marking changes the imperative slot",
     "6.4.101 6.4.102 6.4.103 6.4.105 6.4.106"),
    ("Directive.spells_iff", "Three ordinary imperative forms and prefix contact",
     "3.3.162 3.4.78 3.4.87 6.1.87"),
    ("Oblation.isolated", "Oblation and default object in isolation",
     "1.4.23 1.4.49 1.4.54 2.3.2 2.3.61 3.3.162"),
    ("Oblation.roundtrip", "Recover the stem, object case, number and command",
     "1.1.11 1.4.23 1.4.49 1.4.54 2.3.2 2.3.61 3.3.162 3.4.87 6.1.77 6.1.87 6.1.101 6.1.125 6.1.127"),
    ("Oblation.evidence", "Check the imperative history and retain the other mood",
     "1.2.4 3.3.161 3.3.162 3.4.78 3.4.87 3.4.113 6.4.101 6.4.105"),
    ("Related.common", "When a role and its relation give the same word",
     "2.3.2 2.3.18 2.3.36 2.3.51 2.3.52 2.3.53 2.3.54 2.3.55 2.3.56 2.3.57 2.3.58 2.3.59 2.3.60 2.3.64"),
    ("Related.simultaneous", "Overlapping reasons for a specific genitive",
     "2.3.51 2.3.52 2.3.53 2.3.54 2.3.55 2.3.56 2.3.57 2.3.64"),
    ("Repetition.two", "When counting an action gives two possible affix edits",
     "5.4.17 5.4.18 5.4.19 5.4.20"),
    ("Repetition.agrees", "Pre-sandhi agreement on dvis, tris and pañcakṛtvas",
     "1.1.38 1.3.2 1.3.3 1.3.9 2.4.82 5.4.17 5.4.18"),
    ("Repetition.every_branch", "Every counted adverb can extend to a noun reading",
     "1.1.38 2.3.64 2.4.82 5.4.17 5.4.18 5.4.19 5.4.20"),
    ("Repetition.both_iff", "Exactly when the two time expressions coincide",
     "1.1.38 1.3.2 1.3.3 1.3.9 2.3.36 2.3.64 2.4.82 5.4.17 5.4.18"),
    ("Measure.achievement", "Recover attainment from extent inflection on interval evidence",
     "2.3.5 2.3.6"),
    ("Between.same_word", "Characterize when extent and interval readings share a spelling",
     "2.3.5 2.3.6 2.3.7"),
    ("Between.exact_cube", "Recover eight combinations at two independent causative events",
     "1.4.52 1.4.53 1.4.54 2.3.7"),
    ("Particles.base", "Check designation and case prediction for a dependent on the base side",
     "1.4.83 1.4.84 1.4.85 1.4.86 1.4.87 1.4.88 1.4.89 1.4.90 1.4.91 1.4.92 1.4.93 1.4.94 1.4.95 1.4.96 1.4.97 1.4.98 2.3.8 2.3.9 2.3.10 2.3.11"),
    ("Particles.detects", "Exactly when pooling possible particle dependencies loses a word",
     "1.4.83 2.3.8 2.3.9 2.3.10 2.3.11"),
    ("Stack.bijective", "Index each legal placement reading exactly once around a root",
     "1.4.58 1.4.59 1.4.60 1.4.80 1.4.81 1.4.82 1.4.83 1.4.98"),
    ("DivSpan.words", "Infer the preverbs of div before selecting the object form",
     "1.4.58 1.4.59 1.4.60 1.4.80 1.4.81 1.4.82 1.4.83 2.3.2 2.3.58 2.3.59 2.3.60"),
    ("DivSpan.two_fail", "Two positioned contexts cannot certify all four scores",
     "1.4.60 1.4.80 1.4.83 2.3.2 2.3.58 2.3.59 2.3.60"),
    ("Gati.enumerate_iff", "Solve ordinary spans with overlapping gati rules and recover all names",
     "1.4.56 1.4.57 1.4.58 1.4.59 1.4.60 1.4.61 1.4.62 1.4.63 1.4.64 1.4.65 1.4.66 1.4.67 1.4.68 1.4.69 1.4.70 1.4.71 1.4.72 1.4.73 1.4.74 1.4.75 1.4.76 1.4.77 1.4.78 1.4.79 1.4.80 1.4.81 1.4.82 1.4.83 1.4.84 1.4.85 1.4.86 1.4.87 1.4.88 1.4.89 1.4.90 1.4.91 1.4.92 1.4.93 1.4.94 1.4.95 1.4.96 1.4.97 1.4.98"),
    ("Gati.obstruction", "Find all structural reasons for rejecting an ordinary placement",
     "1.4.56 1.4.61 1.4.62 1.4.74 1.4.80 1.4.82"),
    ("Gati.vedic_iff", "Enumerate Vedic spans with the same lexical restrictions",
     "1.4.56 1.4.61 1.4.62 1.4.74 1.4.82"),
    ("Gati.Div.both_forms", "Separate a gati-only intervener from the prefix that licenses two cases",
     "1.4.56 1.4.57 1.4.58 1.4.59 1.4.60 1.4.61 1.4.62 1.4.63 1.4.64 1.4.65 1.4.66 1.4.67 1.4.68 1.4.69 1.4.70 1.4.71 1.4.72 1.4.73 1.4.74 1.4.75 1.4.76 1.4.77 1.4.78 1.4.79 1.4.80 1.4.81 1.4.82 1.4.83 1.4.84 1.4.85 1.4.86 1.4.87 1.4.88 1.4.89 1.4.90 1.4.91 1.4.92 1.4.93 1.4.94 1.4.95 1.4.96 1.4.97 1.4.98 2.3.2 2.3.58 2.3.59 2.3.60"),
    ("Address.inverse", "Recover all formal readings of a short-a address",
     "1.3.2 1.3.9 2.3.47 2.3.48 2.3.49 6.1.69"),
    ("Address.accent", "Initial high tone at all three numbers",
     "2.3.47 2.3.48 6.1.198"),
    ("Calls.certified", "From calling a referent to a word with sentence accent",
     "1.3.2 1.3.9 2.3.47 2.3.48 2.3.49 6.1.69 6.1.198 8.1.19 8.1.55 8.1.72 8.1.73 8.1.74"),
    ("Calls.bound", "Sharp limit on effective-context histories",
     "8.1.72 8.1.73 8.1.74"),
    ("Calls.quick_iff", "Every possible pitch from two tests of the left context",
     "6.1.198 8.1.19 8.1.55 8.1.72 8.1.73 8.1.74"),
    ("Calls.contrast", "When the visibility choice changes what is heard",
     "6.1.198 8.1.19 8.1.55 8.1.72 8.1.73 8.1.74"),
    ("Pluta.weights", "Derive weight from quantity and the actual right context",
     "1.2.27 1.4.10 1.4.11 1.4.12"),
    ("Pluta.certified", "Distant call from word formation to the choice of a carrier",
     "1.2.27 1.4.10 1.4.11 1.4.12 2.3.47 6.1.198 8.1.19 8.1.72 8.1.73 8.1.74 "
     "8.2.82 8.2.84 8.2.85 8.2.86"),
    ("Pluta.indistinguishable", "When protraction erases a difference of pitch",
     "1.4.10 1.4.11 1.4.12 8.1.19 8.2.82 8.2.84 8.2.85 8.2.86"),
    ("Pluta.timing", "Three morae without the split or its dependent glide",
     "1.2.27 1.4.10 1.4.11 1.4.12 8.2.82 8.2.84 8.2.85 8.2.86 8.2.106 8.2.107 8.2.108"),
    ("Headings.vocative", "Interpret overlapping headings for an address",
     "8.1.16 8.1.17 8.1.18 8.1.19"),
    ("Headings.finite", "Interpret overlapping headings for finite-word lowering",
     "8.1.16 8.1.17 8.1.18 8.1.28"),
    ("Headings.ordinary", "Left context before a nonvocative",
     "8.1.72 8.1.73 8.1.74"),
    ("Personal.certified", "Full personal pronouns with three independently replayed edits",
     "1.4.21 1.4.22 4.1.2 7.1.27 7.1.28 7.1.29 7.1.30 7.1.31 7.1.32 7.1.33 "
     "7.2.86 7.2.87 7.2.88 7.2.89 7.2.90 7.2.91 7.2.92 7.2.93 7.2.94 7.2.95 7.2.96 7.2.97 8.2.23"),
    ("Personal.contact", "All suffix pairs that conceal differing pronoun stems",
     "7.1.30 7.2.90 7.2.91 8.2.23"),
    ("Personal.sound", "All case ambiguities of independent full pronouns",
     "7.1.29 7.1.30 7.2.88 7.2.90 8.2.23"),
    ("Clitic.certified", "Whole personal pronoun, its pitch and the short substitute",
     "6.1.211 6.1.212 7.1.27 7.2.90 7.2.95 7.2.96 8.1.16 8.1.17 8.1.18 "
     "8.1.20 8.1.21 8.1.22 8.1.23 8.1.24 8.1.25 8.1.26 8.1.72 8.1.73 8.1.74"),
    ("Clitic.inventory", "All attainable pronoun spellings in any fixed context",
     "6.1.211 6.1.212 8.1.20 8.1.21 8.1.22 8.1.23 8.1.24 8.1.25 8.1.26"),
    ("Clitic.maximum", "At most three ordinary cells per spelling with context",
     "7.1.30 7.2.90 8.1.20 8.1.21 8.1.22 8.1.23 8.1.24 8.1.25 8.1.26"),
    ("Clitic.common_output", "Which object cases agree even in pitch",
     "2.3.2 2.3.12 2.3.14 7.2.90 8.1.20 8.1.21 8.1.22 8.1.23 8.1.24 8.1.25 8.1.26"),
    ("Clitic.same_language", "When all surface forms fail to distinguish different permissions",
     "2.3.2 2.3.12 2.3.14 7.2.90 8.1.20 8.1.21 8.1.22 8.1.23 8.1.24 8.1.25 8.1.26"),
    ("Tin.certified", "Finite accent after visibility and competing protections",
     "8.1.16 8.1.17 8.1.18 8.1.28 8.1.29 8.1.30 8.1.31 8.1.32 8.1.33 8.1.34 8.1.36 8.1.37 "
     "8.1.38 8.1.39 8.1.40 8.1.41 8.1.42 8.1.43 8.1.44 8.1.45 8.1.47 8.1.48 8.1.49 8.1.50 "
     "8.1.51 8.1.52 8.1.53 8.1.54 8.1.56 8.1.57 8.1.58 8.1.59 8.1.60 8.1.61 8.1.62 8.1.63 "
     "8.1.64 8.1.65 8.1.66 8.1.72 8.1.73 8.1.74"),
    ("Tin.distinguishes", "When a blanket veto changes the observable pitches",
     "8.1.30 8.1.36 8.1.37 8.1.38 8.1.52 8.1.53 8.1.54 8.1.56 8.1.57 8.1.66"),
    ("VerbalGroup.group", "Attached preverbs and the pitch of each group member",
     "1.4.56 1.4.58 1.4.59 1.4.60 8.1.28 8.1.36 8.1.56 8.1.66 8.1.68 8.1.69 8.1.70 8.1.71"),
    ("VerbalGroup.exactly_three", "When four accent histories give three different groups",
     "8.1.28 8.1.54 8.1.68 8.1.69 8.1.70 8.1.71"),
    ("VerbalGroup.audible_iff", "When competing readings survive the later group operations",
     "8.1.30 8.1.36 8.1.54 8.1.68 8.1.69 8.1.70 8.1.71"),
    ("VerbalGroup.Commands.alignment", "Agreement, prefix identities and tone counts in three commands",
     "1.4.56 1.4.59 3.3.162 3.4.78 3.4.87 6.1.87 8.1.28 8.1.68 8.1.69 8.1.70 8.1.71"),
    ("CausalHi.retrieve", "A unique lookup index for each correlated finite pitch pattern",
     "8.1.16 8.1.17 8.1.18 8.1.28 8.1.34 8.1.35 8.1.56 8.1.66 8.1.72 8.1.73 8.1.74"),
    ("CausalHi.gap_bound", "An upper gap once one member has a fixed contour",
     "8.1.28 8.1.35 8.1.56 8.1.66"),
    ("CausalHi.spectrum", "All possible counts from retuning one fully flexible series",
     "8.1.28 8.1.35 8.1.56 8.1.66"),
    ("Manye.exact", "Teasing and serious singular endings, junctions and accent",
     "1.4.105 1.4.106 1.4.107 3.4.78 3.4.79 3.4.80 6.1.97 8.1.28 8.1.46 8.1.51"),
    ("Manye.identical", "Ending-based participants can mask the special accent rule",
     "1.4.106 3.4.79 3.4.80 6.1.97 8.1.46 8.1.51"),
    ("Manye.separates", "Conditions distinguishing the special rule on discourse participants",
     "1.4.106 3.4.79 3.4.80 6.1.97 8.1.46 8.1.51"),
    ("Manye.reads", "Recover a joking or serious reading from two word forms",
     "1.4.106 3.4.79 3.4.80 6.1.97 8.1.46 8.1.51"),
    ("AfterVerb.outputs", "Pitch pairs for a finite group and its following noun",
     "1.4.59 8.1.27 8.1.28 8.1.57 8.1.68 8.1.69 8.1.70 8.1.71"),
    ("AfterVerb.recognition", "A shared contour pair under two analyses of criticism",
     "8.1.27 8.1.57 8.1.69"),
    ("AfterVerb.languages", "When the pitch sets match across two kinds of criticism",
     "8.1.27 8.1.57 8.1.69"),
    ("Samasanta.derivation", "From 26 compound endings through vetoes and stem change to pitch",
     "5.4.68 5.4.69 5.4.70 5.4.71 5.4.72 5.4.74 5.4.75 5.4.76 5.4.78 5.4.79 5.4.80 5.4.81 5.4.82 5.4.85 5.4.86 5.4.87 5.4.91 5.4.92 5.4.93 5.4.94 5.4.95 5.4.96 5.4.97 5.4.98 5.4.99 5.4.100 5.4.101 5.4.102 5.4.103 5.4.104 5.4.105 "
     "5.4.88 5.4.89 5.4.90 8.1.16 8.1.17 8.1.18 8.1.67"),
    ("Samasanta.distinction", "Exactly when source priority affects the compound",
     "5.4.69 5.4.70 5.4.71 5.4.72 5.4.74 5.4.82 5.4.91 5.4.103"),
    ("Samasanta.probe", "Two fixed rankings detect every change in the accented compound set",
     "5.4.68 5.4.71 5.4.72 5.4.88 5.4.89 5.4.90 5.4.103 8.1.67"),
    ("Samasanta.praise_effect", "Direct praise by su or ati gives a bare compound and low pitch",
     "5.4.69 5.4.91 8.1.67"),
    ("Echo.derivation", "Whole-form doubling of a vocative and both expressive length rules",
     "2.3.47 6.1.198 8.1.1 8.1.2 8.1.3 8.1.8 8.2.95 8.2.103"),
    ("Echo.cause", "Ordinary sentence accent cannot account for the second low copy",
     "8.1.3 8.1.19 8.1.72 8.1.73 8.1.74"),
    ("Echo.sentence", "Exactly when the pair follows the inherited sentence-final rule",
     "8.1.8 8.2.82 8.2.95 8.2.103"),
    ("Echo.duration", "At most one protraction of exactly three morae per repeated call",
     "1.2.27 8.1.8 8.2.95 8.2.103 8.2.106"),
    ("Echo.compare", "Overlap of length and pitch readings for differing attitudes",
     "8.1.1 8.1.2 8.1.3 8.1.8 8.2.95 8.2.103"),
    ("Echo.complete_reader", "Recover phone spelling, stem, number and attitude with one replay",
     "2.3.47 6.1.198 8.1.1 8.1.2 8.1.3 8.1.8 8.2.95 8.2.103"),
    ("Verse.scansion", "Check the realized metre from the actual internal repetition boundary",
     "6.1.84 6.1.85 6.1.86 6.1.87 8.1.1 8.1.2 8.1.3 8.1.6 8.2.39 8.3.23 8.4.58 8.4.59"),
    ("Verse.identical", "Count once to find every possible repetition site in order",
     "6.1.87 8.1.6 8.3.23"),
    ("Verse.finished", "No further metrical repetition from any resulting scan",
     "6.1.87 8.1.6"),
    ("Verse.disagreement", "When the two metrical readings differ about eligibility",
     "6.1.87 8.1.6"),
    ("Verse.ambiguity", "All pairs of distinct verse positions giving one spelling",
     "6.1.87 8.1.6 8.3.23"),
    ("Pari.derivation", "One dependency controls optional repetition and the actual inflected noun",
     "1.4.88 1.4.90 2.3.8 2.3.10 8.1.1 8.1.2 8.1.3 8.1.5"),
    ("Pari.complete", "Recover the original edge and noun history after erasing written boundaries",
     "1.4.88 1.4.90 2.3.8 2.3.10 4.1.2 8.1.5"),
    ("Pari.spurious", "Exactly which observations are added by independent recombination",
     "1.4.88 1.4.90 2.3.8 2.3.10 8.1.5"),
    ("Pari.exclusive", "The case and the particle count cannot both be ambiguous",
     "1.4.88 1.4.90 2.3.8 2.3.10 8.1.5"),
    ("Pari.one", "Sharp maximum of 24 analyses with a single free pari",
     "2.3.8 8.1.5"),
    ("Pari.two", "Sharp maximum of four analyses with repeated pari",
     "2.3.10 8.1.5"),
    ("Ru.total", "Competing ru observers classify the next edit on every ordinary onset and at pause",
     "6.1.113 6.1.114 8.2.1 8.2.66 8.3.15 8.3.17"),
    ("Ru.sound_complete", "Short as through glide treatments and seven grounds of preservation",
     "6.1.84 6.1.85 6.1.86 6.1.87 6.1.109 6.1.113 6.1.114 6.1.115 6.1.116 6.1.117 6.1.118 6.1.119 6.1.120 6.1.121 "
     "8.2.1 8.2.66 8.3.15 8.3.17 8.3.18 8.3.19 8.3.21 8.3.22"),
    ("Ru.necessary", "Exactly which observation sets identify every final-as policy behavior",
     "6.1.113 6.1.114 8.2.1 8.3.17 8.3.22"),
    ("Ru.collision", "Recover the unchanged body even with unknown visibility and priority",
     "6.1.109 6.1.113 6.1.114 8.3.17"),
    ("Ru.Noun.inverse", "Five ordinary noun candidates suffice before a known next word",
     "1.4.21 1.4.22 4.1.2 6.1.113 6.1.114 8.2.66"),
    ("Ru.Noun.histories", "Positive and contrasting role histories in a connected spelling",
     "2.3.1 2.3.46 4.1.2 6.1.113 8.2.66"),
    ("Near.adhas", "Pitch of the second adhas and preservation at the internal contact",
     "6.1.113 6.1.115 6.1.120 8.1.3 8.2.66"),
    ("Near.surface", "Glides or hiatus and two edits to repeated adhas before a soft onset",
     "6.1.77 6.1.113 6.1.114 6.1.127 8.1.7"),
    ("Near.productive", "Exactly when a proximity phrase with accusative dependent is productive",
     "1.4.21 1.4.22 4.1.2 5.3.27 5.3.31 5.3.39 5.3.40 8.1.1 8.1.2 8.1.3 8.1.7"),
    ("Near.inverse", "Identify the repeated adverb and recover the noun across both contacts",
     "4.1.2 6.1.77 6.1.113 6.1.114 8.1.7 8.2.66"),
    ("Near.distinguish", "Which licensed proximity readings with the same noun can share a spelling",
     "6.1.115 6.1.120 8.1.7"),
    ("VisargaStem.every", "All contextual readings of a short-a stem with lexical visarga or a listed alternating stem",
     "1.4.21 1.4.22 4.1.2"),
    ("VisargaStem.Proximity.inverse", "Complete proximity construction from supplied lexical visarga to all nominal readings",
     "4.1.2 5.3.27 5.3.31 6.1.77 6.1.113 6.1.114 8.1.3 8.1.7 8.2.66"),
    ("VisargaStem.follows", "Submitted paths with lexical visarga replay against a case test at any positive compatible count",
     "1.4.21 1.4.22 4.1.2"),
    ("VisargaStem.sharp", "Six replayable histories exactly at the supported dual in ābhyām in the wider reader",
     "1.4.21 1.4.22 4.1.2"),
    ("Vipsa.essential", "Exactly which observations are indispensable to distributive repetition",
     "8.1.1 8.1.2 8.1.3 8.1.4"),
    ("Vipsa.productive", "One singular realization repeated across a set of referents and joined to its predicate",
     "1.4.22 2.3.46 4.1.2 6.1.114 8.1.1 8.1.2 8.1.3 8.1.4 8.2.66"),
    ("Vipsa.whole", "One proposed cut for each pair of lengths recovers every realizable quality clause",
     "1.4.22 2.3.46 4.1.2 6.1.114 8.1.4 8.2.66"),
    ("Vipsa.tight", "Arbitrarily many distinct subject stems attain the bound from the joined length",
     "8.1.4"),
    ("Khar.maximal", "An admissible visarga treatment must outrank every applicable competitor",
     "8.3.34 8.3.35 8.3.36 8.3.37"),
    ("Khar.four", "Four contact types are necessary and sufficient to identify all ten sets of outputs",
     "8.3.34 8.3.35 8.3.36 8.3.37 8.4.40 8.4.41"),
    ("Khar.sharp", "The exact three-example minimum for positively identifiable visarga behaviors",
     "8.3.34 8.3.35 8.3.36 8.3.37 8.4.40 8.4.41"),
    ("Khar.Edge.classes", "Forty combined behaviors at final as with four ranked visarga treatments",
     "6.1.113 6.1.114 8.2.1 8.2.66 8.3.15 8.3.17 8.3.34 8.3.35 8.3.36 8.3.37 8.4.40 8.4.41"),
    ("Khar.Edge.six", "A minimal separating panel of six complete output lists across both stages",
     "8.2.66 8.3.34 8.3.35 8.3.36 8.3.37"),
    ("Khar.Edge.exact_count", "Exactly sixteen combined behaviors can be forced by positive observations",
     "8.2.66 8.3.34 8.3.35 8.3.36 8.3.37"),
    ("Eti.eligible", "The supplied adādi entry, live middle grounds, time and personal controller jointly select the active singular",
     "1.3.1 1.3.78 3.2.123"),
    ("Eti.grade", "Grade of iṇ after śap has disappeared and the marked tip remains available",
     "1.3.3 1.3.9 2.4.72 3.1.68 3.4.78 3.4.113 7.3.84"),
    ("Eti.unique", "All joint spans at short a and e for a governed motion root or an ordinary root",
     "6.1.89 6.1.94"),
    ("Eti.inverse", "Recover the preverb from a complete prefixed eti word and check the entire path",
     "1.3.3 1.3.9 1.4.59 1.4.60 1.4.80 2.4.72 3.1.68 3.4.78 3.4.113 6.1.89 6.1.94 7.3.84"),
    ("Approach.sameContact", "A following ending can change without changing the previous consonant-initial contact",
     "6.1.114 8.2.66 8.3.35 8.3.36 8.3.37 8.4.40 8.4.41"),
    ("Approach.audit", "The shared action reading, actual noun histories and common agreement yield exactly the four grammatical words",
     "1.3.78 2.3.1 2.3.2 2.3.46 3.4.69 6.1.89 6.1.94 8.1.1 8.1.2 8.1.3 8.1.4"),
    ("Approach.exact", "Distribute one action over the targets and join the full sentence with all three licensed contacts",
     "1.4.59 2.3.1 2.4.72 3.1.68 3.4.69 4.1.2 6.1.89 7.3.84 8.1.4 8.2.66 8.3.23 8.3.37 8.4.59"),
    ("Approach.count", "Distinct spellings of one action clause and exact conditions for eight",
     "1.3.78 2.3.1 6.1.89 8.1.4 8.2.66 8.3.37"),
    ("Line.all_orders", "Every order visiting the n sites once yields the entire same language at final as",
     "6.1.114 8.2.66 8.3.15 8.3.34 8.3.35 8.3.36 8.3.37 8.4.40 8.4.41"),
    ("Line.per_word", "Exact factorial multiplicity of each attainable unspaced spelling in arbitrary length runs",
     "6.1.114 8.2.66 8.3.37"),
    ("Line.line_counts", "The exact number of texts and complete histories from the list of initial onsets",
     "6.1.114 8.2.66 8.3.37"),
    ("Line.exact", "Check a schedule and text from proposed stems through case selection and all boundary moves",
     "2.3.46 4.1.2 6.1.114 8.2.66 8.3.37"),
    ("Line.arbitrary", "Direct access by output index and edit order without exhaustive derivation search",
     "6.1.114 8.2.66 8.3.37"),
    ("Line.invisible_run", "Arbitrarily many unchanged printed lines before the final change at pause",
     "8.2.66 8.3.34 8.3.36"),
    ("Nitya.exact", "Continuous primary actions with third singular endings, pitch and exterior degree",
     "1.1.22 1.1.38 1.3.1 1.3.2 1.3.3 1.3.5 1.3.8 1.3.9 1.3.72 1.3.77 1.3.78 1.4.18 1.4.101 1.4.102 3.1.68 3.2.123 3.4.78 3.4.79 3.4.113 5.3.56 5.3.57 5.3.58 5.4.11 6.1.77 6.1.78 6.4.148 8.1.1 8.1.2 8.1.3 8.1.4 8.1.28"),
    ("Nitya.compatible", "Exact range of episode counts for every compatible spelling and interval",
     "1.3.72 3.2.123 5.3.57 8.1.1 8.1.4"),
    ("Naya.exact", "Both endings of the second singular command of ṇīñ with four linked preverbs",
     "1.2.4 1.3.1 1.3.3 1.3.4 1.3.9 1.3.36 1.3.37 1.3.72 1.3.77 1.3.78 1.4.59 1.4.60 1.4.80 3.1.68 3.3.162 3.4.69 3.4.77 3.4.78 3.4.79 3.4.80 3.4.87 3.4.90 3.4.91 3.4.113 6.1.65 6.1.77 6.1.78 6.4.105 7.3.84 8.4.14 8.4.16"),
    ("Naya.reading", "All compatible rule answers behind a written command",
     "1.3.36 1.3.37 1.3.72 1.3.77 1.3.78 3.3.162 8.4.14"),
    ("Naya.optimal", "Necessity of three isolated evidence tests even with adaptive observation",
     "1.3.36 1.3.37 1.3.72 1.3.77 1.3.78 3.3.162"),
    ("Adhya.exact", "Distributive commands with degree and singular case inside both copies",
     "1.1.22 1.2.45 1.2.46 1.3.36 1.3.72 3.3.162 3.4.87 5.3.55 5.3.57 5.3.58 5.4.11 6.1.84 6.1.85 6.1.86 6.1.101 6.1.107 8.1.1 8.1.2 8.1.3 8.1.4 8.3.23 8.4.14 8.4.59"),
    ("Adhya.number", "Distinct alternatives from degree, voice and both nasal contacts",
     "5.3.57 6.1.107 8.1.4 8.3.23 8.4.59"),
    ("Adhya.language_iff", "All 72 joined texts, with an input witness for every spelling",
     "1.2.45 3.3.162 6.1.107 8.1.4 8.3.23"),
    ("Adhya.explains", "A short list of blocking targets for each impossible degree",
     "3.3.162 5.3.57 8.1.4"),
    ("Bhuj.exact", "Same-agent prior actions with recurrence, veto and all joined boundaries",
     "1.1.3 1.1.5 1.1.39 1.1.40 1.2.18 1.3.1 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.3.78 2.4.82 3.1.68 3.2.123 3.4.21 3.4.22 3.4.23 3.4.78 3.4.113 3.4.114 6.4.66 7.2.10 7.2.35 7.2.115 7.2.116 7.3.33 7.3.86 8.1.1 8.1.2 8.1.3 8.1.4 8.2.30 8.2.36 8.3.23 8.4.55 8.4.58 8.4.59"),
    ("Bhuj.number", "Distinct spellings as a power of five for fixed modifier chains",
     "3.2.123 3.4.21 3.4.22 3.4.23 8.1.4 8.4.59"),
    ("Bhuj.reader", "Recover the suffix and nasal choices directly from the joined string",
     "3.4.22 6.4.66 7.3.33 7.3.86 8.2.30 8.4.55 8.4.59"),
    ("Group.index_iff", "Recover every prior-action grouping at a unique rank from continuous text at the episode bound",
     "1.1.39 1.1.40 3.4.21 3.4.22 3.4.23 6.4.66 7.3.33 7.3.86 8.1.4 8.2.30 8.4.59"),
    ("Group.replays", "Construct a timed request for the selected grouping and verify its spelling",
     "1.3.78 3.2.123 3.4.21 3.4.23 7.2.10 8.1.4 8.4.55"),
    ("Loose.exact", "A finite inverse for joined prior-action phrases with unrestricted episode counts",
     "3.2.123 3.4.21 3.4.22 3.4.23 6.4.66 7.3.33 8.1.4 8.4.59"),
    ("Loose.fast_iff", "Every compatible count of earlier episodes from one string with no supplied roots or grouping",
     "1.1.39 1.1.40 3.4.22 7.2.10 8.1.4 8.2.30 8.4.55"),
    ("Loose.sound", "Build a concrete timed input with the requested episode count and replay it",
     "3.4.21 3.4.23 7.3.86 8.1.4 8.4.59"),
    ("FirstAction.exact", "Temporal or participant priority, two scopes of the closed-clause veto, and an explicit deferral outcome",
     "3.4.21 3.4.22 3.4.23 3.4.24 8.1.4 8.3.23 8.4.59"),
    ("FirstAction.difference", "Precisely which ṇamul proposals distinguish the two veto policies",
     "3.4.21 3.4.22 3.4.23 3.4.24"),
    ("BhujVoice.exact", "From the meaning of bhuj to the middle or active third singular and its spelling",
     "1.2.4 1.3.1 1.3.2 1.3.3 1.3.8 1.3.9 1.3.12 1.3.66 1.3.72 1.3.77 1.3.78 1.4.21 1.4.22 1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.107 1.4.108 3.1.78 3.2.123 3.4.78 3.4.79 3.4.113 6.4.111 7.3.86 8.2.30 8.2.36 8.3.24 8.4.55 8.4.58"),
    ("Bath.reader", "Recover the initial bathing action and every subsequent modifier from a joined expression",
     "1.1.3 1.1.5 1.1.39 1.1.40 1.2.18 1.3.1 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.3.78 1.4.21 1.4.22 1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.107 1.4.108 2.4.82 3.1.68 3.2.123 3.4.21 3.4.22 3.4.23 3.4.78 3.4.113 3.4.114 6.1.64 6.1.87 6.1.88 6.1.101 6.4.64 6.4.66 7.2.10 7.2.35 7.2.115 7.2.116 7.3.33 7.3.86 8.1.1 8.1.2 8.1.3 8.1.4 8.2.30 8.2.36 8.3.23 8.4.41 8.4.55 8.4.58 8.4.59"),
    ("Lyap.derives_iff", "Choose ktvā or lyap from the compound, register and root through the final word pair",
     "1.3.1 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.3.78 1.4.21 1.4.22 1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.107 1.4.108 3.1.68 3.2.123 3.4.21 3.4.23 3.4.78 3.4.113 3.4.114 6.1.71 6.3.73 6.3.74 7.1.37 7.1.38 7.2.11 7.2.35"),
    ("GerundStem.words_iff", "Resolve the stem before lyap and realize supported prefix contacts",
     "6.1.71 6.1.77 6.1.101 6.4.56 6.4.57 6.4.58 6.4.59"),
    ("FirstKrt.sound_complete", "Distinguish four contexts of kṛ and retain the permitted first members and suffixes",
     "1.4.49 1.4.54 3.4.21 3.4.25 3.4.26 3.4.27 3.4.28 6.3.67"),
    ("ObjectKrt.complete", "Derive object and measure compounds with a recorded suffix source",
     "1.1.39 1.1.40 2.2.20 2.4.82 3.1.32 3.4.29 3.4.30 3.4.31 3.4.32 3.4.33"),
    ("ObjectKrt.wet_grade", "Insert the augment, lose the glide and check grading in the wetting example",
     "6.1.66 7.3.36 7.3.86"),
    ("ObjectKrt.no_ni", "Check the onset and loss of causative i before ṇamul",
     "1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 3.4.114 6.4.51 7.2.35"),
    ("Samula.complete", "Match the verb to its accompanying occurrence and construct the object compound",
     "1.4.49 1.4.50 1.4.51 2.3.2 2.3.3 2.3.12 2.3.14 3.4.34 3.4.35 3.4.36 3.4.46"),
    ("ToolKrt.run_iff", "Rank instruments and recover the inflected or compounded members with their verb",
     "1.1.39 1.1.40 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.4.2 1.4.21 1.4.22 1.4.42 1.4.44 1.4.103 1.4.104 2.2.20 2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 2.3.46 2.4.82 3.4.37 3.4.38 3.4.39 3.4.40 3.4.114 4.1.2 7.1.9 7.3.102 7.3.103 8.2.1 8.2.2 8.2.3 8.2.7 8.2.8 8.2.39 8.2.66 8.3.15 8.4.56"),
    ("SameRoot.answers_iff", "Check five sources and the same-verb requirement before forming a compound",
     "1.1.39 2.2.20 3.4.41 3.4.42 3.4.43 3.4.44 3.4.45 3.4.46"),
    ("NearKrt.run_iff", "Resolve overlapping ṇamul grounds and possible compound structures",
     "1.1.39 1.1.40 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 2.2.21 2.2.22 2.4.82 3.1.92 3.4.47 3.4.48 3.4.49 3.4.50 3.4.51 3.4.114"),
    ("RushKrt.complete", "Derive cases, repetition and compound options from separation, haste or interval evidence",
     "1.1.39 1.1.40 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.4.23 1.4.24 1.4.25 1.4.26 1.4.27 1.4.28 1.4.49 2.2.21 2.2.22 2.3.1 2.3.2 2.3.5 2.3.6 2.3.13 2.3.18 2.3.28 2.3.36 2.3.46 2.4.82 3.4.52 3.4.53 3.4.54 3.4.55 3.4.56 3.4.57 3.4.58 3.4.114 8.1.4"),
    ("PairedKrt.run_iff", "Retain the source and marker history for each suffix and structure",
     "1.1.39 1.1.40 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 2.2.21 2.2.22 2.4.82 3.1.92 3.4.59 3.4.60 3.4.61 3.4.62 3.4.63 3.4.64 3.4.114"),
    ("CapacityTumun.words_iff", "Recover the one infinitive spelling from possibly overlapping grounds",
     "1.1.39 1.1.40 1.2.46 1.3.1 1.3.2 1.3.3 1.3.5 1.3.9 2.4.82 3.4.65 3.4.66 3.4.114 7.2.10 7.2.35 7.3.86 8.2.30 8.2.36 8.4.55"),
    ("KrtRole.words_iff", "Resolve the role expressed by the head before inflecting an argument",
     "1.4.21 1.4.22 2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 2.3.46 2.3.65 2.3.66 2.3.67 2.3.68 2.3.69 2.3.70 2.3.71 3.4.67 3.4.68 3.4.69 3.4.70 3.4.71 3.4.72 3.4.73 3.4.74 3.4.75 3.4.76 4.1.2 8.2.1 8.2.2 8.2.3 8.2.7 8.2.8 8.2.66 8.3.15"),
    ("KrtRole.double_words_iff", "Determine when both dependents can surface together as genitives",
     "1.4.21 1.4.22 2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 2.3.46 2.3.65 2.3.66 2.3.67 2.3.68 2.3.69 2.3.70 2.3.71 3.4.67 3.4.68 3.4.69 3.4.70 3.4.71 3.4.72 3.4.73 3.4.74 3.4.75 3.4.76 4.1.2 8.2.1 8.2.2 8.2.3 8.2.7 8.2.8 8.2.66 8.3.15"),
    ("EkaCopy.complete", "Apply copying, gender transfer and inflection to the selected singular forms",
     "2.4.71 4.1.2 6.1.68 6.3.34 8.1.1 8.1.2 8.1.3 8.1.4 8.1.9 8.1.10"),
    ("QualityCopy.sound_complete", "Compare two routes for repeated qualities with a licensed first member",
     "2.4.71 5.3.69 6.1.223 6.3.42 8.1.1 8.1.2 8.1.3 8.1.11 8.1.12 8.2.66 8.3.15"),
    ("EasyCopy.sound_complete", "Derive both instrumental forms with and without repetition",
     "1.4.21 1.4.22 4.1.2 6.1.223 7.1.12 8.1.1 8.1.2 8.1.3 8.1.11 8.1.13 8.2.66 8.3.15"),
    ("IdiomCopy.sound_complete", "Derive yathāyatham and dvandvam with neuter agreement",
     "1.2.47 1.4.21 1.4.22 4.1.2 8.1.1 8.1.2 8.1.3 8.1.11 8.2.66 8.3.15 8.3.23 8.4.58"),
    ("YadAccent.exact", "Derive accent from the same context that governs the prior actions",
     "1.1.3 1.1.5 1.1.39 1.1.40 1.2.18 1.3.1 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.3.78 1.4.21 1.4.22 1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.107 1.4.108 2.4.82 3.1.68 3.2.123 3.4.21 3.4.22 3.4.23 3.4.78 3.4.113 3.4.114 6.1.87 6.1.88 6.1.101 6.4.66 7.2.10 7.2.35 7.2.115 7.2.116 7.3.33 7.3.86 8.1.1 8.1.2 8.1.3 8.1.4 8.1.29 8.1.30 8.1.31 8.1.32 8.1.33 8.1.34 8.1.36 8.1.37 8.1.38 8.1.39 8.1.40 8.1.41 8.1.42 8.1.43 8.1.44 8.1.45 8.1.47 8.1.48 8.1.49 8.1.50 8.1.51 8.1.52 8.1.53 8.1.54 8.1.57 8.1.58 8.1.59 8.1.60 8.1.61 8.1.62 8.1.63 8.1.64 8.1.65 8.1.66 8.1.72 8.1.73 8.1.74 8.2.30 8.2.36 8.3.23 8.4.55 8.4.58 8.4.59"),
    ("YadAccent.bearer", "Identify the finite bearer and the number of accent positions on the joined string",
     "1.1.3 1.1.5 1.1.39 1.1.40 1.2.18 1.3.1 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.3.78 1.4.21 1.4.22 1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.107 1.4.108 2.4.82 3.1.4 3.1.68 3.2.123 3.4.78 3.4.113 3.4.114 6.1.87 6.1.88 6.1.101 6.4.66 7.2.10 7.2.35 7.2.115 7.2.116 7.3.33 7.3.86 8.1.29 8.1.30 8.1.31 8.1.32 8.1.33 8.1.34 8.1.36 8.1.37 8.1.38 8.1.39 8.1.40 8.1.41 8.1.42 8.1.43 8.1.44 8.1.45 8.1.47 8.1.48 8.1.49 8.1.50 8.1.51 8.1.52 8.1.53 8.1.54 8.1.57 8.1.58 8.1.59 8.1.60 8.1.61 8.1.62 8.1.63 8.1.64 8.1.65 8.1.66 8.1.72 8.1.73 8.1.74 8.2.30 8.2.36 8.3.23 8.4.55 8.4.58 8.4.59"),
    ("GatiLyap.exact_run", "Build the compound site from actual particle and verb occurrences",
     "1.1.37 1.4.56 1.4.57 1.4.58 1.4.59 1.4.60 1.4.61 1.4.62 1.4.63 1.4.64 1.4.65 1.4.66 1.4.67 1.4.68 1.4.69 1.4.70 1.4.71 1.4.72 1.4.73 1.4.74 1.4.75 1.4.76 1.4.77 1.4.78 1.4.79 1.4.83 1.4.84 1.4.85 1.4.86 1.4.87 1.4.88 1.4.89 1.4.90 1.4.91 1.4.92 1.4.93 1.4.94 1.4.95 1.4.96 1.4.97 1.4.98 2.2.18 3.4.21"),
    ("Prakrtya.exact", "Predict precisely which pra and kṛ sequences survive through vrajati",
     "1.1.37 1.3.1 1.3.2 1.3.3 1.3.7 1.3.8 1.3.9 1.3.78 1.4.21 1.4.22 1.4.56 1.4.57 1.4.58 1.4.59 1.4.60 1.4.61 1.4.62 1.4.63 1.4.64 1.4.65 1.4.66 1.4.67 1.4.68 1.4.69 1.4.70 1.4.71 1.4.72 1.4.73 1.4.74 1.4.75 1.4.76 1.4.77 1.4.78 1.4.79 1.4.83 1.4.84 1.4.85 1.4.86 1.4.87 1.4.88 1.4.89 1.4.90 1.4.91 1.4.92 1.4.93 1.4.94 1.4.95 1.4.96 1.4.97 1.4.98 1.4.99 1.4.100 1.4.101 1.4.102 1.4.104 1.4.105 1.4.107 1.4.108 2.2.18 3.1.68 3.2.123 3.4.21 3.4.23 3.4.78 3.4.113 3.4.114 6.1.71 6.3.73 6.3.74 7.1.37 7.1.38 7.2.11 7.2.35"),
    ("Striya.site_iff", "Check inherited nominal, feminine and principal conditions at any catalog location",
     "4.1.1 4.1.3 4.1.14"),
    ("Striya.exact", "Find the source of each initial feminine proposal and the correct underlying case slot",
     "4.1.1 4.1.2 4.1.3 4.1.4 4.1.5 4.1.6 4.1.14"),
    ("Striya.resolved", "Attach the case ending to each remaining body after a veto or a restoration",
     "4.1.1 4.1.2 4.1.3 4.1.5 4.1.7 4.1.8 4.1.9 4.1.10 4.1.11 4.1.12 4.1.13 4.1.14"),
    ("Striya.age", "Follow the final affix of the age and lineage alternatives into the case inventory",
     "1.2.46 1.3.6 1.3.9 4.1.1 4.1.2 4.1.3 4.1.4 4.1.14 4.1.15 4.1.16 4.1.17 4.1.18 4.1.19 4.1.20 4.1.41"),
    ("VanStem.results", "Settle competing ṅīp, replacement and suppression histories on a single stem",
     "4.1.5 4.1.7 4.1.8 4.1.9 4.1.10 4.1.11 4.1.12 4.1.13"),
    ("AgeStem.outcomes", "Recover all and only the audible affix chains for a given age or descent reading",
     "1.2.46 1.3.6 1.3.9 4.1.4 4.1.15 4.1.16 4.1.17 4.1.18 4.1.19 4.1.20 4.1.41"),
    ("AgeStem.school_split", "Characterize the disagreements between the two school readings",
     "1.2.46 1.3.6 1.3.9 4.1.4 4.1.15 4.1.16 4.1.17 4.1.18 4.1.19 4.1.20 4.1.41"),
    ("DviguStem.complete", "Choose a feminine form after compound analysis, suppression and weak stem changes",
     "2.4.17 4.1.4 4.1.13 4.1.15 4.1.21 4.1.22 4.1.23 4.1.24 4.1.25 4.1.26 4.1.27 4.1.28 4.1.29 4.1.30 5.1.28 5.2.37 5.2.38 6.4.134 6.4.143 6.4.148"),
    ("WifeStem.complete", "Connect a possession or wife reading to the licensed operation and resulting stem",
     "1.3.3 1.3.8 1.3.9 1.4.18 4.1.31 4.1.32 4.1.33 4.1.34 4.1.35 4.1.36 4.1.37 4.1.38 6.1.78 6.4.148"),
    ("ColorStem.complete", "Trace ordinary and Vedic colour expressions to their vowel junctions",
     "4.1.4 4.1.39 4.1.40 4.1.41 4.1.42 4.1.43 4.1.44 4.1.45 4.1.46 6.1.77 6.1.101 6.4.148"),
    ("ClassStem.complete", "Resolve the compound reading and realize the surviving feminine suffix",
     "1.3.3 1.3.7 1.3.8 1.3.9 1.4.18 3.1.3 3.1.4 4.1.4 4.1.50 4.1.51 4.1.52 4.1.53 4.1.54 4.1.55 4.1.56 4.1.57 4.1.58 4.1.59 4.1.60 6.1.101 6.4.148"),
    ("NamedStem.complete", "Resolve the competing named and ordinary feminine endings for selected patronymics",
     "1.4.18 4.1.65 4.1.74 4.1.76 4.1.78 4.1.79 4.1.80 4.1.81 6.1.101 6.4.148"),
    ("DefaultAn.derive_iff", "Choose the default or an exception and distinguish earlier loss from new loss",
     "2.1.52 4.1.82 4.1.83 4.1.84 4.1.85 4.1.86 4.1.87 4.1.88 4.1.89 4.1.90 4.1.91"),
    ("Descendant.transmitted_iff", "Identify exactly which gotra results can give both treatments in the next generation",
     "4.1.90 4.1.91 4.1.92 4.1.93 4.1.94 4.1.95 4.1.96 4.1.97 4.1.98 4.1.99 4.1.100 4.1.101 4.1.102 4.1.103 4.1.104"),
    ("FamilyWomen.complete", "Derive the licensed descendant stems and their recorded lineage histories",
     "4.1.15 4.1.18 4.1.41 4.1.73 4.1.95 4.1.104 4.1.105 4.1.106 4.1.107 4.1.108 4.1.109 4.1.110 4.1.111 4.1.112 4.1.113 4.1.114 4.1.116 4.1.117 4.1.118 4.1.119 4.1.120"),
    ("KinName.exact", "Derive a kinship term after displacement of the ordinary suffix",
     "4.1.92 4.1.132 4.1.133 4.1.134 4.1.143 4.1.144 4.1.145 6.1.165 6.1.185 6.1.197"),
    ("RegionClan.forms", "Derive the retained or elided constituents of the supported territorial names",
     "2.4.62 4.1.151 4.1.174 4.1.175 4.1.176 4.1.177 4.1.178"),
    ("DyeCalendar.complete", "Select and treat a suffix in the readings for colour and time",
     "4.1.83 4.2.1 4.2.2 4.2.3 4.2.4 4.2.5 4.2.6 4.2.7 4.2.8 4.2.9 4.2.10 4.2.11 4.2.12 4.2.13 4.2.14 4.2.15 4.2.16 4.2.17 4.2.18 4.2.19 4.2.20 4.2.21 4.2.22 4.2.23"),
    ("DeityGroup.effective", "Keep each winning proposal for a grounded deity or collective reading",
     "4.2.24 4.2.25 4.2.26 4.2.27 4.2.28 4.2.29 4.2.30 4.2.31 4.2.32 4.2.33 4.2.34 4.2.35 4.2.36 4.2.37 4.2.38 4.2.39 4.2.40 4.2.41 4.2.42 4.2.43 4.2.44 4.2.45 4.2.46 4.2.47 4.2.48 4.2.49 4.2.50 4.2.51 4.2.52 4.2.53 4.2.54"),
    ("SchoolStudy.effect_iff", "Classify derivative outcomes under the study and title readings",
     "4.2.59 4.2.60 4.2.61 4.2.62 4.2.63 4.2.64 4.2.65 4.2.66"),
    ("SchoolPlace.complete", "Resolve the inherited and regional alternatives for locality and school",
     "1.2.54 4.2.67 4.2.68 4.2.69 4.2.70 4.2.71 4.2.72 4.2.73 4.2.74 4.2.75 4.2.76 4.2.77 4.2.78 4.2.79 4.2.80 4.2.81 4.2.82 4.2.83 4.2.84 4.2.85 4.2.86 4.2.87 4.2.88 4.2.89 4.2.90 4.2.91"),
    ("PlaceNames.derive_iff", "Select regional suffixes from the lexical evidence for a place name",
     "1.1.73 1.1.75 4.1.83 4.2.111 4.2.112 4.2.113 4.2.114 4.2.116 4.2.117 4.2.118 4.2.119 4.2.120"),
    ("TimeRegion.complete", "Resolve pronoun and time treatments on a shared analysis",
     "4.3.1 4.3.2 4.3.3 4.3.11 4.3.12 4.3.13 4.3.14 4.3.15 4.3.16 4.3.17 4.3.18 4.3.19 4.3.20 4.3.21 4.3.22 4.3.23 4.3.24"),
    ("BirthPlace.complete", "Choose the eligible suffix, replacement or loss for a source or birth reading",
     "4.3.11 4.3.14 4.3.16 4.3.17 4.3.25 4.3.26 4.3.27 4.3.28 4.3.29 4.3.30 4.3.31 4.3.32 4.3.33 4.3.34 4.3.35 4.3.36 4.3.37 4.3.38 4.3.39 4.3.40 4.3.41 4.3.42 4.3.43 4.3.44 4.3.45 4.3.46 4.3.47 4.3.48 4.3.49 4.3.50 4.3.51 4.3.52"),
    ("Residence.complete", "Rank competing suffix sources for place of origin, residence or topic",
     "4.1.83 4.2.138 4.3.53 4.3.54 4.3.55 4.3.56 4.3.57 4.3.58 4.3.59 4.3.60 4.3.61 4.3.62 4.3.63 4.3.64 4.3.65 4.3.66 4.3.67 4.3.68 4.3.69 4.3.70 4.3.71 4.3.72 4.3.73 4.3.74 4.3.75 4.3.76 4.3.77 4.3.78 4.3.79 4.3.80 4.3.81 4.3.82 4.3.83 4.3.84 4.3.85 4.3.86 4.3.87 4.3.88"),
    ("TransferName.sound_complete", "Derive transferred and title readings through lineage and loss",
     "4.1.83 4.2.59 4.2.64 4.2.66 4.2.131 4.3.96 4.3.97 4.3.98 4.3.99 4.3.100 4.3.101 4.3.102 4.3.103 4.3.104 4.3.106 4.3.107 4.3.108 4.3.109 4.3.116"),
    ("Substances.complete", "Select the effective derivative or loss for a food plant",
     "1.2.51 4.3.134 4.3.135 4.3.136 4.3.137 4.3.139 4.3.140 4.3.163 4.3.164 4.3.165 4.3.166 4.3.167"),
    ("Substances.adjective", "Carry fruit agreement into a proposed modifier path",
     "1.2.51 1.2.52 4.3.134 4.3.135 4.3.136 4.3.137 4.3.139 4.3.140 4.3.163 4.3.164 4.3.165 4.3.166 4.3.167"),
    ("SpecialWork.complete", "Check a case expression and apply the work-related suffix or its deletion",
     "2.3.1 2.3.2 2.3.13 2.3.18 2.3.28 2.3.36 2.3.46 4.4.1 4.4.2 4.4.3 4.4.4 4.4.5 4.4.6 4.4.7 4.4.8 4.4.9 4.4.10 4.4.11 4.4.12 4.4.13 4.4.14 4.4.15 4.4.16 4.4.17 4.4.18 4.4.19 4.4.20 4.4.21 4.4.22 4.4.23 4.4.24 4.4.25 4.4.26 4.4.27 4.4.28 4.4.29 4.4.30 4.4.31 4.4.32 4.4.33 4.4.34 4.4.35 4.4.36 4.4.37 4.4.38 4.4.39 4.4.40 4.4.41"),
    ("DutyName.complete", "Realize the suffix of a supported occupation or habit",
     "4.1.82 4.4.1 4.4.42 4.4.43 4.4.44 4.4.45 4.4.46 4.4.47 4.4.48 4.4.49 4.4.50 4.4.51 4.4.52 4.4.53 4.4.54 4.4.55 4.4.56 4.4.57 4.4.58 4.4.59 4.4.60 4.4.61 4.4.62 4.4.63 4.4.64 4.4.65 4.4.66 4.4.67 4.4.68 4.4.69 4.4.70 4.4.71 4.4.72 4.4.73 4.4.74 6.4.172 7.3.50 7.3.51"),
    ("Worthy.complete", "Trace suitable and Vedic readings to their stem treatments",
     "4.4.98 4.4.99 4.4.100 4.4.101 4.4.102 4.4.103 4.4.104 4.4.105 4.4.106 4.4.107 4.4.108 4.4.109 4.4.110 4.4.111 4.4.112 6.3.87 6.3.88"),
    ("VedicName.complete", "Resolve the selected Vedic readings against ordinary alternatives and spell the stem",
     "4.4.128 4.4.129 4.4.130 4.4.137 4.4.138 4.4.139 4.4.140 5.2.94 5.4.21"),
)

SKIP = {"Panini.CertificateIndex", "Panini.LocalCoverage", "Panini.Inventory"}


def witnesses(start, owners, edges, exact):
    """BFS stops at a closed local theorem. Keep one shortest path per ref."""
    parent, found = {start: None}, {}
    todo = deque([start])
    while todo:
        node = todo.popleft()
        if node in exact:
            path = []
            tail = node
            while tail is not None:
                path.append(tail)
                tail = parent[tail]
            found[exact[node]] = path[::-1]
            continue
        if owners[node] in SKIP:
            continue
        for child in sorted(edges[node]):
            if child not in parent:
                parent[child] = node
                todo.append(child)
    return found


def audit(owners, edges, names, refs, exported, roots=ROOTS):
    exact = {}
    for (module, name), ref in exported.items():
        require(owners.get(name) == module and name in names.get(module, ()),
                f"Missing audited rule theorem {name}")
        require(name not in exact, f"Duplicate rule theorem {name}")
        exact[name] = ref
    require(set(exact.values()) == set(refs) and len(exact) == len(refs),
            "Require exactly one RuleExact theorem per catalog entry")
    results = {}
    for suffix, label, minimum in roots:
        start = "Panini.Whole." + suffix
        owner = owners.get(start)
        require(owner and owner.startswith("Panini.Whole.") and
                start in names.get(owner, ()), f"Missing derivation theorem {start}")
        require(start not in results, f"Repeated audit root {start}")
        paths = witnesses(start, owners, edges, exact)
        missing = set(minimum.split()) - paths.keys()
        require(not missing, f"{start} lost local proof support for {sorted(missing)}")
        results[start] = label, {r: paths[r] for r in refs if r in paths}
    return results


def chapter_counts(refs, reached):
    """Count a numbered entry once even when many roots reach it."""
    refs, reached = set(refs), set(reached)
    require(reached <= refs, "Unknown catalog reference in dependency paths")
    chapters = sorted({int(ref.split(".")[0]) for ref in refs})
    counts = []
    for chapter in chapters:
        chapter_refs = {ref for ref in refs if ref.startswith(f"{chapter}.")}
        counts.append((chapter, len(chapter_refs & reached), len(chapter_refs)))
    return counts


def milestones(total, reached):
    """Round a target number of distinct references up to a whole rule."""
    for percent in (10, 20, 30, 40, 50, 75, 100):
        target = (total * percent + 99) // 100
        yield percent, target, max(0, target - reached)


def write(owners, edges, names, refs, out, path=Path(".lake/exact.tsv")):
    results = audit(owners, edges, names, refs, check_export(path))
    reached = {r for _, paths in results.values() for r in paths}
    summary = (f"The {len(results)} selected theorems have paths to {len(reached)} distinct "
               f"local rule proofs among {len(refs):,} catalog entries.")
    print(summary)
    lines = [
        "# Which local proofs do these derivations use?", "", summary, "",
        "Each row starts at a theorem. The [path table](whole-support.csv) gives "
        "one shortest chain of Lean references from that theorem to each local "
        "certificate it reaches. The [derivation guide](../docs/whole-grammar.md) "
        "describes the inputs and the open problems.", "",
        "## Share of catalog entries reached by the selected theorems", "",
        "Count each sūtra number once, even if several results use it. "
        "These percentages track dependency paths. A whole-grammar theorem "
        "still needs a shared domain and proofs of all allowed interactions, "
        "including termination and rejection of invalid derivations.", "",
        "| Chapter | Reached | Catalog entries | Share | Still outside the paths |",
        "| ---: | ---: | ---: | ---: | ---: |",
    ]
    for chapter, used, total in chapter_counts(refs, reached):
        lines.append(f"| {chapter} | {used:,} | {total:,} | {used / total:.2%} | "
                     f"{total - used:,} |")
    count, total = len(reached), len(refs)
    lines.extend([
        f"| **All** | **{count:,}** | **{total:,}** | **{count / total:.2%}** | "
        f"**{total - count:,}** |", "",
        "### Milestones for dependency paths", "",
        "| Share | Distinct entries needed | Additional entries needed |",
        "| ---: | ---: | ---: |",
    ])
    for percent, target, missing in milestones(total, count):
        lines.append(f"| {percent}% | {target:,} | {missing:,} |")
    lines.extend(["", "## Selected theorems", "",
                  "| What was checked | Result | Local proofs reached |", "| --- | --- | ---: |"])
    with (out / "whole-support.csv").open("w", encoding="utf8", newline="") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(["theorem", "sutra", "certificate", "edges", "path"])
        for start, (label, paths) in results.items():
            link = "../" + owners[start].replace(".", "/") + ".lean"
            lines.append(f"| {label} | [`{start[len('Panini.Whole.'):]}`]({link}) | {len(paths)} |")
            for ref, chain in paths.items():
                writer.writerow([start, ref, chain[-1], len(chain) - 1, " → ".join(chain)])
    lines.extend([
        "", "## What the numbers mean", "",
        "A path can run through a definition, a type or a proof term. The search "
        "stops at the first closed `RuleExact` theorem on each branch. It skips "
        "the certificate index, local coverage and inventory modules. Importing "
        "a theorem or mentioning a sūtra in a comment supplies no edge.", "",
        "There are two reasons to avoid a completion percentage. A shared lemma "
        "may handle branches unused in a particular example. Also, a derivation "
        "can compute with a rule's procedure without citing its local theorem. "
        "For instance the general person proof checks both series, even when a "
        "specific example calls for only one. The rows overlap.", "",
        "The audit checks that named support survives a rebuild. Expert review "
        "of the interpretations, a common input domain and the remaining "
        "interactions still require separate work.", "",
    ])
    (out / "whole-support.md").write_text("\n".join(lines), encoding="utf8")
