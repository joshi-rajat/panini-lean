# Connecting the rules

## What changed on 28 December 2026

The [first pass](2026-12-28.md) gave each of 3,983 numbered sūtras at
least one restricted Lean result. The next question is what happens when
one rule supplies the input to another. Can we follow a word from a
grammatical choice to its pronunciation? Can we work backwards from that
pronunciation without losing an alternative?

The [chapter report](../reports/extensions.md) and its
[searchable table](../reports/extensions.csv) track the additional checks
in the new modules. The [full index](../reports/coverage.csv) includes
the earlier results. A count of references says nothing about the
percentage of the grammar solved. A definition, a rule with many
exceptions and a rule governing a long stretch of text can each have
one reference number.

## Try it

Run `./verify.sh` from the repository root with Lean 4.19.0 and Python 3.9
or above available. Then try the commands below. Use lower-case,
precomposed IAST for word input. Supply an eligible lexical stem.
The program does not check a dictionary or infer a noun's gender.

### A spelling with three readings

```sh
lake env lean --run tools/Words.lean analyze phale
lake env lean --run tools/Words.lean read phala neuter phale
```

The first command works backwards without a supplied stem. It searches
only ordinary neuter short-*a* nominatives and accusatives within a
conservative sound restriction. It finds two readings of *phale*.
The second knows the stem and looks in seven case rows.

| Case | Number | Example role |
|---|---|---|
| Nominative | Dual | Two fruits as the subject |
| Accusative | Dual | Two fruits as the direct object |
| Locative | Singular | In one fruit |

The extra reading matters. The original theorem about two fruits assumes
the word is the subject. It remains true within that assumption. For
independent tables see [the neuter paradigm](https://arshabodha.org/wp-content/uploads/abc/teachings/sanskrit/Declensions-1.pdf#page=2)
and [the short-a lesson](https://learnsanskrit.org/guide/nominals/a-stems/).

### A derivation and its alternatives

```sh
lake env lean --run tools/Words.lean derive phala gen 9
lake env lean --run tools/Words.lean paradigm rāma masc
lake env lean --run tools/Words.lean read rāma masc rāmād
lake env lean --run tools/Words.lean join vṛkṣas śete
```

The trace shows the genitive plural ending *ām*, its expansion to *nām*
and the lengthening that gives *phalānām*. The table accepts ordinary
masculine or neuter short-*a* stems and displays all seven rows in three
numbers. The vocative is outside this model. The ablative singular has
two pause spellings. The last command takes an underlying nominal *-as*
before external sound changes. A previously printed *-aḥ* is rejected.

[Two calculations](../Panini/Concordance.lean) agree for every count on
their shared neuter domain, including all alternatives and failed
requests. The explanation routine excludes possible retroflexion
triggers. The [wider paradigm](../Panini/Grammar/Paradigm.lean) tracks
where *ṇ* can replace *n*. Only the two direct plurals, instrumental
singular and genitive plural can show the difference on a raw neuter
prefix. [Nominal.lean](../Panini/Nominal.lean) checks the last line of
each explanation and the agreement between the table and the analyzer.

### From participants to a short sentence

```sh
lake env lean --run tools/Words.lean clause active 1 1
lake env lean --run tools/Words.lean clause passive 1 3
lake env lean --run tools/Words.lean parse-clause bālenaphalānipacyante
```

The two numbers count cooks and fruits in that order. We use a constructed
example with *bāla* (boy), *phala* (fruit) and *pac* (cook). A boy cooks
for someone else. In the active reading the verb agrees with the boys.
In the passive it agrees with the fruit. In the last example one boy is
cooking several fruits, expressed as “The fruits are cooked by the boy.”
For background see [Lowe, Molina-Muñoz and Ruppel on the Sanskrit passive](https://csli-publications.stanford.edu/LFG/LFG-2021/lfg2021-lmr.pdf#page=4).

[Clause.lean](../Panini/Clause.lean) connects the participant roles,
nominal endings, personal endings and boundary operations. It proves
that two voices and three number classes for each noun give 18 readings.
The permitted sound variants yield **40 distinct joined spellings**.
Each spelling recovers one of the 18 readings. The plural class cannot
distinguish three from nine. The frame fixes the three words, order,
present tense, third person, and a beneficiary distinct from the agent.
There is no claim of unambiguous Sanskrit parsing beyond that frame.

## Where to look in Lean

| Entry point | Question it answers |
|---|---|
| [Engine](../Panini/Integration/Engine.lean) and [Execution](../Panini/Integration/Execution.lean) | When does a ranked search finish, and does it enumerate the accepted histories? |
| [Words](../Panini/Words.lean) and [Record](../Panini/Record.lean) | Can the direct-case generator justify the result and cite rules in the catalog? |
| [Phonemes](../Panini/Grammar/Phonemes.lean) | Which sound sequences can be read from a spelling? Some IAST strings have several segmentations. |
| [Scheduler](../Panini/Grammar/Scheduler.lean) | Which proposed changes survive the supplied policy, including ties and options? |
| [CaseRealization](../Panini/Derivation/CaseRealization.lean) | How do semantic restrictions narrow a list of possible case readings? |
| [VerbalStem](../Panini/Derivation/VerbalStem.lean) | What follows when a root, sense, arguments and finite ending are supplied? |
| [Derivation imports](../Panini/Derivation.lean) | Which additional families can be studied together? |

## How to audit these results

The Lean kernel checks the statements. The audit rejects theorem
dependencies beyond the three standard foundational axioms and checks
that every project source module is imported. The
[connection report](../reports/connections.md) gives paths from each
annotated theorem into two earlier modules. An import alone cannot pass
this check. A dependency can be as small as a type, so read the statement
and assumptions before drawing a linguistic conclusion.

The console checks exercise correct and incorrect inputs, optional
spellings, and ambiguity. They also test a deliberately unused module
and a nonexistent theorem against the reporting code. The reports are
regenerated by `./verify.sh`. All the grammatical links still require
scholarly review, including the choice of reading, inherited conditions,
lexical lists, exceptions and interactions outside each stated domain.

## Whole-edition source chains

In the [recorded inheritance graph](../reports/inheritance.md), a rule
can use a word supplied by an earlier rule or fall within an earlier
heading. We follow only the source ordinals in the pinned edition. A
repeated pointer is one neighbor, and a self-attribution is kept in
the data but contributes no step.

[Lean proves](../Panini/Inheritance.lean) that the maximum number of
steps is 21 and that exactly 6.4.117, 6.4.118 and 7.3.115 attain it.
The graph describes where the editors point. Whether a given inherited
condition is grammatically active needs a separate argument. For an
example from review, the comment on Āpiśali in [B085](../Panini/Batch/B085.lean)
now distinguishes 4.2.112, the iñ provision, from 4.2.111, its source
for the gotra condition in this numbering.

## How much parallelism could a reading pass use?

Consider a hypothetical pass that takes one equal unit of time per row.
Every row must wait for every strictly earlier source it cites. Assume
the citations are the only ordering constraints and a slot handles one
row per round.

| Available slots | Minimum rounds under these assumptions |
|---:|---:|
| 12 | 332 |
| 188 | 22 |
| 200 | 22 |
| Any larger number | 22 |

With twelve slots, 331 rounds hold only 3,972 rows. The 21-step
inheritance chain requires at least 22 rounds for any capacity. For the
22-round target, at most 241 entries can use the first two rounds.
The remaining 3,742 need at least 188 slots over twenty rounds. The
[two explicit timetables](../reports/rounds.csv) attain both lower
bounds. The CSV uses one-based rounds and lane numbers.

[Capacity](../Panini/Capacity.lean) proves the lower bounds by
counting distinct positions. [RoundAudit](../Panini/RoundAudit.lean)
checks the positions of all entries, the uniqueness of each position,
and the order of every required source. [Rounds](../Panini/Rounds.lean)
combines these into exact results. The proof concerns a mathematical
reading model. It does not predict actual proof times, hardware limits
or the number of assistants available in a particular session.

## A source list for a worked example

```sh
lake env lean --run tools/Sources.lean 4.2.112
lake env lean --run tools/Sources.lean phala acc 3
```

The first command prints the source fields for one reference. The second
starts with the nine direct citations in the explanation of *phalāni*
as accusative plural. Including their recorded sources recursively gives
32 different references. [ReadingList.lean](../Panini/ReadingList.lean)
proves that the search returns the least set containing every citation
and closed under both source fields. It also checks that printing a
reference and mapping it back to an ordinal recovers the original entry.

## What the cross-module check established

At the 332-module checkpoint, 753 annotated theorems jointly referenced
all 200 numbered groups in 912 pairs of dependencies. This is a count of
paths between Lean declarations. It says that every numbered group is
used somewhere in the checked comparisons. It does not imply that every
declaration or rule in a group participates in a common grammar.

## Why twelve cuts require 49 sound positions

The [construction](../Panini/Tradeoff.lean) gives one end-to-end
example. Its target is a particular set of 41 sound classes under the
literal interval convention of 1.1.71. The starting and closing
positions in the competing layout may be assigned freely. Counting
repeated sounds makes the comparison meaningful.

1. Every one of the 42 different sounds must occur. A table of length
   48 has room for at most six extra occurrences. Each of four large
   groups therefore has a representative appearing just once.
2. Three intervals contain consecutive pairs of these representatives
   while excluding the others. [Orientation](../Panini/Orientation.lean)
   shows that only the traditional order of the four and its reverse
   are possible. Other sounds remain free.
3. Eleven particular classes need different closing positions because
   no one of them contains another. With only twelve cuts, at least
   two of three further incompatible classes have to share a cut with
   the eleven. In [the forward order](../Panini/Derivation/TwelveLayout.lean)
   the intervals force more repeat positions than the budget permits.
4. In [the reverse order](../Panini/Derivation/TwelveLower.lean) a
   separate counting argument forces at least 61 positions for sounds
   and cuts together. At most 12 of those can be cuts.

[The combined theorem](../Panini/TwelveMinimum.lean) matches both
lower-bound arguments to the existing 49-position witness. This is
an exact result for the stated model. We do not claim historical
priority for the result or generalize it to other sound inventories.

## Two checks on how substitutions work

The [replacement model](../Panini/Derivation/Replacement.lean) applies
1.1.49–55 to selected changes. It caught a discrepancy at 4.1.97.
The extra *a* at the end of the rule's notation helps pronunciation.
The intermediate base in our test is *sudhātak*. We corrected
[the earlier model](../Panini/Batch/B068.lean) and checked that both
implementations agree before appending the suffix. See the
[Bālamanoramā](https://jainqq.org/pagetext/Siddhanta_Kaumudi_Bal_Manorama/020746/698)
and the [Kāśikā](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.97.htm).

When a suffix disappears, remembering *how* it disappeared can still
matter. In [the transfer model](../Panini/Derivation/Transfer.lean)
two deletions can have the same visible effect and different consequences
for agreement. Its examples distinguish *luk* and *lup* without assuming
that a visible word alone determines the deleted suffix.

## Why eleven cuts require 58 sound positions

There are 42 distinct sounds. A list shorter than 58 therefore has
at most fifteen positions available for repetitions. The difficulty
is that the four single representatives used in the twelve-cut proof
might themselves disappear as more repetitions become available.

1. [The counting argument](../Panini/Exceptional.lean) handles that
   possibility. For example, repeating every voiceless stop would use
   all fifteen extra slots together with five forced repeats elsewhere.
   Then every vowel would occur only once, which forces *y*, *v* and
   *r* to occur at least three times each. That breaks the budget.
   A separate argument covers the nine sounds of *yaM*.
2. With all four representatives available, there are two possible
   orders. In the [forward order](../Panini/Derivation/TwelveLayout.lean)
   sharing endpoints is impossible at eleven cuts.
3. In the reverse order, the [interval argument](../Panini/Derivation/ThirdH.lean)
   forces three copies of *h* and repeats of *y*, *v*, *r* and *l*.
   The [other required copies](../Panini/Derivation/TwelveLower.lean)
   bring the minimum number of extra positions to sixteen.
4. The [58-position construction](../Panini/Tradeoff.lean) and the
   [universal lower bound](../Panini/ElevenMinimum.lean) agree.

## Choosing a layout

[The budget theorem](../Panini/Design.lean) gives an exact test for
whether a proposed pair of limits is feasible. Four sizes suffice to
answer every such question. The same file proves a rule for minimizing
cost when a sound position and a cut have different prices.

If one sound costs one unit, choose 14 cuts when a cut costs up to two
units, 13 up to four units, 12 up to nine units, and 11 above nine.
Adjacent plans tie at each boundary. The program chooses the shorter
sound list on ties. The theorem uses natural-number prices, so it also
covers rational rates after both prices are scaled to integers. There
is no assumption that this is how ancient grammarians valued a marker.

### Inspect the sounds and cuts

```sh
lake env lean --run tools/Layout.lean 11
lake env lean --run tools/Layout.lean price 1 5
```

The first command finds all 41 intervals in the 58-position layout.
The second prices a sound at one unit and a cut at five. It selects
49 sounds and 12 cuts at a total cost of 109 units. The [four tables](../reports/layouts.md)
give the positions for each class, counting from one and including
both ends. For instance, in the ordinary table *aL* can stop after the
first 42 sounds because the last *h* is already present in the set.
The search can find a different interval from the traditional citation.

[Lean proves](../Panini/Decode.lean) that this finite search succeeds
exactly for the classes a proposed layout represents. Removing any one
cut from one of these four layouts breaks at least one class. A separate
test re-reads the printed tables, slices each list at its displayed
positions and checks that all 164 intervals recover the intended sets.

## What does the t restrict?

The [Kāśikā on 1.1.1](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.1.htm)
discusses the role of *t* for the following *aiC* group. Its explanation of
[1.1.2](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.2.htm)
applies the restriction on both sides. We ask which length checks recover
the two definitions, using the duration restriction in
[1.1.70](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm).
The interpretation already fixes long *ā* in the first definition.

The [experiment](../Panini/GradeNames.lean) starts with the
[168-unit inventory](../Panini/Derivation/Homogeneity.lean). Each accepted
vowel has three pitch patterns and two choices for nasalization. The
table counts individual pronunciations. The middle rows are experiments
in which one restriction has been removed.

| Length check applied | Vṛddhi | Guṇa |
|---|---:|---:|
| Both sides | 18 | 18 |
| Following group only | 18 | 30 |
| First vowel only | 30 | 30 |
| Neither side | 30 | 42 |

For example, omitting the first test in the second definition lets in
long *ā* and protracted *a*. That adds twelve pronunciations. Omitting
the second test lets in protracted *e* and *o*. The Lean proof
`scope_iff` checks the identity of the accepted sounds in addition to
their number. It works with either treatment of the two vocalic liquids.

`trace_iff` takes a supplied vowel base and any finite list of high and
low samples spaced half a mātrā apart. It proves exactly which lists
pass the duration, pitch and grade tests. `exclusive` proves no input
receives both names. The contour convention is an explicit assumption.
The model groups protracted durations together, takes the division of
the Sanskrit wording into parts as given and does not analyze audio.

## Preserving the starting sounds

What happens if a reader has to be able to find a group from its
abbreviation alone? First require each group to begin at the first
occurrence of its traditional initial sound. [`Starts.fits_iff`](../Panini/Starts.lean)
leaves two minimal budgets. The traditional table has 43 sounds and
14 stops. With 13 stops we need at least 45 sounds. No number of
repetitions will bring the number of stops down to 12.

The proof isolates thirteen groups that cannot share a stop in pairs.
Two intervals ending together must contain one another. Even nested
groups cannot end together if they have the same initial sound and
different members. A third group sometimes rules out sharing too.
If it starts with the larger group and already includes the smaller
group's initial sound, any sound in the larger group but missing from
both others must occur too late to be skipped by the smaller group.

Next give each of the 13 traditional closing letters a single position.
The two traditional *aṆ* groups have different members. Keeping the
short one in place would displace all three other groups ending in Ṇ.
Moving it displaces at least one group from the destination letter.
For every alternative two-edit plan, `Starts.rigid` supplies a third
group in conflict. The only surviving plan moves the short *aṆ* to
*aV* and *chaV* to *chaY*. The assignment of letters is unique on this
inventory. The proof leaves the ordering of sounds open.

Run `lake env lean --run tools/Layout.lean names` for the
[correspondence table](../reports/abbreviations.md). The 45-position
construction repeats *k* and *p*, so the interval for *chaY* can end
at the same place as *khaY*. Lean checks each group as a set and
recovers each original entry from its new pair of letters. A separate
test recomputes every interval from the printed names and positions.

### Why the repeats are forced

[Forced.lean](../Panini/Forced.lean) gives two lists of twelve groups
that require different stops. The first list prevents *chaV* and *yaY*
from using any of its stops, so those two groups must share the
thirteenth. The second list forces *caR* and *yaR* to end together.
The latter stop must come later since *yaR* starts at the same *y*
as *yaY* but also includes *ś*.

Now *k* and *p* occur in *yaY* and are absent from *chaV*, so each
must occur before *ch*. Each also occurs in *caR*, which excludes *ch*
and ends later. Both must therefore occur again after *ch*. The
independent proof that *h* repeats accounts for the last extra sound.
With 45 positions there is room for exactly two copies of each of
these three sounds and one copy of each of the other 39.

### Which sequences can stay the same?

The letters in an abbreviation and the sounds it denotes are different
things. Changing *chaV* to *chaY* leaves its list unchanged. Keeping
the name *khaY* alters the list. It now ends in *t* instead of *p*.

| Requirement | Sharp result | Scope |
|---|---|---|
| Preserve every last sound | At least 14 stops | Starts may be freely reassigned |
| Preserve all 41 ordered lists | At least 43 positions and 14 stops | Both minima hold together |
| Minimize changed last sounds | Four must change | 13 stops and the traditional starting sounds |
| Minimize changed lists | Twelve must change | 45 positions, 13 stops and the traditional starting sounds |

For the first bound, take one abbreviation per traditional row. They
end in fourteen distinct sounds, so no two can use one stop. For the
third bound, [the common stop](../Panini/Forced.lean) of *chaV* and
all four groups ending in Y cannot follow *p* because *chaV* excludes
it. This determines which four final sounds must change.

For the last bound, the only *kh* must be followed by a *k* before the
first *ch*. Every interval containing both *kh* and *ch* must include
that early *k*. In the traditional lists *ch* precedes the first *k*.
Exactly [twelve groups](../reports/abbreviations.md#where-the-sequence-changes)
contain both *kh* and *ch*. In the construction, four rearrange their
members and eight acquire extra copies of *k* and *p*.

[`Recital.detects`](../Panini/Recital.lean) pairs the original sounds
with their position numbers using the equal-length assignment of
1.3.10. Substituting the compressed list changes the pairing or makes
its lengths disagree in all twelve cases. This is a test of an
order-sensitive use. It does not assume that every abbreviation in
Pāṇini is read this way.

## Which predictions survive a different sound table?

[Readback](../Panini/Readback.lean) connects the new tables to the
grammar. For example, take a rule that needs to know whether *bh*
belongs to *yaÑ*. The program searches the proposed list for an interval
representing *yaÑ*, then tests membership. The members might be ordered
differently and a sound might be repeated. Lean proves that the test
agrees with the original. The same argument preserves all the predictions
of the three-rule *mantra* fragment, even ties. It also preserves grade
tests and consonant cluster recognition.

This is a statement about membership. A calculation using adjacency,
order or repeated occurrences could change. The expansion theorem
continues to store the same 42 representatives. It allows a query by any
of the 46 phones in the shared alphabet by projecting it to its base.

## Nine ways for the three rules to behave

For our four original endings, one comparison orders the two stem
changes and the other compares suffix replacement to the stronger
stem change. Each can give a win, a loss or a tie. [The classification](../Panini/Forks.lean)
proves that all nine combinations occur and no others can be observed.
Four give one terminal reading on every input. Only one fits both
*mantra* targets. The numerical scores themselves are underdetermined.

[The general criterion](../Panini/Confluence.lean) uses a system in which
each step strictly decreases a natural-number rank. Suppose two rules
are available at one point. Is there at least one continuation from
each choice with the same final observation? Passing this test at every
such choice is equivalent to all complete derivations from a common
input agreeing. The observation can be a spelling or a full state.
The criterion does not establish a decreasing rank for the whole book.

[DesignationConflict](../Panini/Derivation/DesignationConflict.lean) adds
a different genitive plural test for *kroṣṭu*. It compares later-rule
order, target side, blocking and specificity on selected inputs. Two
policies still agree on every tested state and slot. The interpretation
of 1.4.2 across the grammar remains open.

## What can the verb tell us?

Try the [pac model](../Panini/Pac.lean) with the two commands below.
The first prints the whole table. The second works backwards.

```sh
lake env lean --run tools/Words.lean pac
lake env lean --run tools/Words.lean pac pacatām
```

The 60 inputs yield 78 derivations and 41 spellings at pause. This
count of spellings is unrelated to the 41 sound sets. *Pacatām* is
the one spelling in this table where the controller's number is
ambiguous. All four readings are third-person imperatives.

| Who benefits from the cooking? | Possible controller numbers |
|---|---|
| Another participant | Dual |
| The agent, by intention | Singular |
| The agent, with an explicit indication | Singular or dual |

With a short second *a*, *pacatam* instead gives second-person dual.
These results assume the root, participant roles and ordinary forms
admitted by the model. For passive inputs the patient is third person.
Other verbs, moods, unmodeled options, accent and connected speech may
introduce further readings.

## Repeating the reading and navigation checks

The [reader generator](../tools/explorer.py) pairs each audited reference
with its working-edition spelling and the source code of the linked
theorems. The [text table](../tools/sutras.tsv) consists of the reference
and the original Sanskrit field `s` of [the pinned edition](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
After verification, `python3 tools/explorer.py --source FILE` can recreate
the table from that revision. The script checks the source digest, text
digest and numbering. Matching an entry to a theorem remains an editorial
judgment. The Lean kernel checks the mathematical statement.

[The navigation report](../reports/navigation.md) explains the minimum
3,923-link index and the extra steps a shorter index can require. The
[certificate](../Panini/ReductionAudit.lean) checks the original and
retained link counts in blocks of at most 64 rows. An independent
[Python pass](../tools/reduction.py) recomputes every ancestor set,
every necessary link and a path to each original destination.

## When can the ending change?

[Peter Scharf's review](https://sanskritlibrary.org/pub/scharf-ReviewOfRajpopat-InPaniniWeTrust.pdf#page=3)
considers a potential problem in deriving *bhavanti*. [Rishi Rajpopat's
reply](https://list.indology.info/pipermail/indology/attachments/20230410/9738f590/attachment.pdf#page=1)
questions whether the proposed intermediate state is available. The grade
prohibition *kṅiti ca* is [1.1.5](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm)
in this numbering.

[Our experiment](../Panini/Bhavanti.lean) begins after inserting *śap*.
The visible *a* retains its marker information. When that *a* combines
with *anti* first, the model takes the resulting ending to control
grade. That decision matters because it blocks changing *bhū* to *bho*.

| Input and condition for expanding *jhi* | Prefer the change farther right | Prefer a narrower rule, then the later one |
|---|---|---|
| *bhū + a + jhi*, allow a span | *bhuvanti* | *bhavanti* |
| *bhū + a + jhi*, wait for a single base | *bhavanti* | *bhavanti* |
| *bhū + a + anti*, either condition | *bhuvanti* | *bhavanti* |

Narrowness here means strict inclusion of the sets of eligible states
in the ten-state graph. No rule has strictly narrower scope there, so
the rule numbers decide the second column of predictions. The experiment
uses its own two local policies and makes no claim to encode either
scholar's full account.

With a span permitted and all priorities tied, the six paths use the
following rules. Each row starts with *bhū + a + jhi*.

| First | Second | Third | Fourth | Result |
|---|---|---|---|---|
| 7.3.84 | 6.1.78 | 7.1.3 | 6.1.97 | *bhavanti* |
| 7.3.84 | 7.1.3 | 6.1.78 | 6.1.97 | *bhavanti* |
| 7.3.84 | 7.1.3 | 6.1.97 | 6.1.78 | *bhavanti* |
| 7.1.3 | 7.3.84 | 6.1.78 | 6.1.97 | *bhavanti* |
| 7.1.3 | 7.3.84 | 6.1.97 | 6.1.78 | *bhavanti* |
| 7.1.3 | 6.1.97 | 6.4.77 | — | *bhuvanti* |

Only the first path survives the single-base condition. Lean proves
that every move agrees with the underlying sound and suffix operations,
that every complete path ends at one of the two spellings and that
the last path is possible exactly when both of its first two rules
at least tie with 7.3.84 at their respective steps and a span suffices.
This allows arbitrary natural-number priorities that can change at each
stage. The counts are possibilities in the model, not frequencies in texts.

To print intermediate forms, run any of these commands.

```sh
lake env lean --run tools/Priority.lean
lake env lean --run tools/Priority.lean span ties jhi
lake env lean --run tools/Priority.lean fused right jhi
lake env lean --run tools/Priority.lean fused right anti
```

## What can three forms tell us?

The [comparison table](../reports/experiments.md) combines four choices.
They describe a small experiment, with no claim that a scholar endorses
any particular combination of them.

1. **Priority.** Prefer the operation farther right, or prefer a strict
   exception within the given sample and then use rule order.
2. **Base.** Allow *jhi* to change when more than one piece precedes it,
   or wait for the pieces to fuse.
3. **Feminine formation.** Form the feminine stem before attaching the
   case ending, between attachment and processing, or after both.
4. **Choice of suffix.** For the main verb *as*, choose the suffix before
   or after the replacement of *as* by *bhū*.

The study is motivated by the review and reply cited above. The
[three-order experiment](../Panini/Aja.lean) makes an extra distinction
between attaching *bhis* and processing it. Under the interpretation
requiring a feminine host at attachment, only the first order qualifies.
Yet both the first and middle orders give *ajābhiḥ*. No list of the twelve
local ending decisions distinguishes them. Processing the ending before
forming the feminine stem changes seven decisions, including *bhis* to
*ais* and the two direct duals. This compares those local decisions
only. The instrumental plural alone runs through to a final spelling.
See the commentary on [4.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm)
and [7.1.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.9.htm).

For the [third example](../Panini/Derivation/YatSelection.lean), use
the ordinary reading and begin with *as*. Choosing a suffix on the
original consonant-final root and keeping that decision would give
*bhāvya*. Choosing after the root has changed gives *bhavya*. For
necessity the model instead accepts *bhāvya* with either order.
The intended sense must be specified. Compare the discussion under
[2.4.35 in the Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/चतुर्थः_पादः).

### The five tests

[Lean proves](../Panini/Experiments.lean) that six of the 24 combinations
agree with *bhavanti*, *ajābhiḥ* and *bhavya* together. The following five
observations, taken together, distinguish every combination.

| Observation | What we learn in this experiment |
|---|---|
| Give the verb model the intermediate input *bhū + a + anti*. | Which priority policy it uses. |
| Inspect whether it ever expands *jhi* before the base fuses on the ordinary verb input. | Which base condition it uses. |
| Inspect the host when *bhis* attaches. | Whether the feminine stem was present then. |
| Read the instrumental plural at pause. | Whether *bhis* was processed before the feminine stem formed. |
| Read the ordinary derivative of *as*. | Whether the suffix was chosen before replacing the root. |

The proof also establishes minimality within the specified menu of
tests, including repeated tests and all the old *mantra* states. For
each of the five pieces of information, a pair of configurations agrees
on every available test that fails to measure it. Two of the observations
inspect the derivation itself, and one supplies a disputed intermediate
input. Knowing how to distinguish implementations does not decide
which assumptions the Sanskrit text licenses.

## Reading the printed text

The [reader](../reports/explorer.html) displays each line in Devanāgarī
and in Roman letters. In **Sounds and written signs**, each token has
its own space. A raised dot represents a space in the original.
A vertical bar preserves the boundary before a separately written vowel.

Try the following with the [transcription command](../tools/Nagari.lean).

```sh
lake env lean --run tools/Nagari.lean "ख" "क्ह" "उर्ऋत्" "उरृत्"
```

| Written form | Roman view | Tokens |
|---|---|---|
| ख | kha | kh a |
| क्ह | kha | k h a |
| उर्ऋत् | urṛt | u r &#124; ṛ t |
| उरृत् | urṛt | u r ṛ t |

[The spelling proof](../Panini/Nagari.lean) takes any list over the
project's 46 phones and nine extra signs. It writes a canonical spelling,
then recovers every original token. The first two lines illustrate why
the Roman view by itself cannot offer that guarantee. The spelling
machine tracks when a consonant carries an implicit short *a*. It checks
dependent vowel signs and virāma positions. It does not validate words.

[The second proof](../Panini/Script.lean) records explicit boundaries
after virāma before independent vowels. Two rows need this distinction,
2.1.43 and 7.4.7. The Kāśikā site gives *kṛtyairṛṇe* at
[2.1.42](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.42.htm)
and uses the contracted spelling of
[7.4.7](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.7.htm).
Every successful reading reconstructs the exact written input.
The verification script separately runs the reader on all 3,983 rows,
checks reconstruction and matches every row to the pinned Sanskrit text.
Only the token sequence with retained boundaries is used for reconstruction.

## Identifying repeated wording

[The dictionary](../Panini/TextData.lean) contains the 3,914 distinct
spellings in Unicode order. [The checker](../Panini/TextAudit.lean)
certifies that adjacent strings are strictly increasing, each label is
used and each row has a valid position in the index. The second sorting
key is the label of the text at the largest ordinal in the carried
material field, or a separate value for no such source. Every consecutive
pair of keys strictly increases. [The identification proof](../Panini/Identification.lean)
turns these local facts into results about arbitrary pairs of entries.

* The current text and that one source text identify the original
  reference. Neither spelling needs its own chapter number as input.
* If using a reusable tag instead of a source, eleven different tag
  values suffice. No smaller tag alphabet works because *bahulaṃ
  chandasi* occurs eleven times.

[Review the repeated texts](../reports/repeated.md). This result is tied
to the edition and exact spelling, including spacing. It does not infer
an omitted word or show that the nearest source suffices for interpreting
the rule. To regenerate the proposed dictionary after producing the
numerical source report, run `python3 tools/text_data.py`. The tests
compare the full generated file with the input to the Lean proof.
