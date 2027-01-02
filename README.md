# Pāṇini in Lean 4

[Read the three-page paper (PDF)](output/pdf/panini-lookup.pdf) · [Read online](docs/paper.md) · [Literature review and new results](docs/2026-12-31-novelty-review.md)

Pāṇini’s *Aṣṭādhyāyī* (“Eight Chapters”) describes how to build Sanskrit words
using short rules called *sūtras*. Some rules repeat word for word. If all
you have is the wording, can you tell which rule you are reading?

This repository pairs **each of the 3,983 numbered entries** in
[one edition](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt)
with a written interpretation, a program and a formal statement of what
the program should accept. Lean checks a proof that the program agrees
with that statement for every input in the model. The long-term goal is to
connect these local proofs into a verified grammar of all eight chapters.

[Find a proof](reports/README.md) · [Browse the readings](reports/certificates.csv) · [Check the results](#reproduce-the-results)

## Eleven rules with the same wording

**बहुलं छन्दसि** (*bahulaṃ chandasi*) appears [eleven times](reports/repeated.md).
At [7.3.97](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.97.htm)
the question is whether to insert a long *ī* before an ending. At
[7.4.78](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.78.htm)
it is whether to use a short *i* in the repeated part of a verb.
The [two Lean tests](Panini/Certified/VelarClass.lean) ask different
questions of the supplied Vedic evidence.

Give a lookup program one query per numbered entry and require a single
answer. Here is the best it can do with each kind of information.

| What the program sees | Correct at best | Misses |
|---|---:|---:|
| Exact Sanskrit wording | 3,914 | 69 |
| Wording plus chapter and quarter | 3,967 | 16 |
| Wording plus the nearest source of inherited words | 3,983 | 0 |
| Wording plus the immediately following text | 3,983 | 0 |

**Why 69 misses?** The edition has 3,914 distinct wordings. For each
wording, a program that always returns the same answer can get one
occurrence right. Returning the first match achieves that limit.
The [Lean proof](Panini/TextLookup.lean) also shows that the current
wording paired with the text of the latest earlier source listed by
the editors, or a marker for its absence, retrieves the same proof as
a lookup by number.

**How much does perfect identification tell us?** Even the following
text works. Shuffling the recorded source labels among the 116 entries
with repeated wording still gives perfect identification in **76.42%**
of assignments. A successful lookup alone therefore gives little
evidence that a source supplies the right grammatical condition.
The [control study](reports/context-controls.md) gives the exact counts
and separates the Python calculations from the Lean theorems.

## What has Lean verified?

The [index](reports/CertifiedIndex.lean) covers every valid number in
**32 sections across eight chapters**, once each. Each [local proof](Panini/RuleExact.lean)
checks that the program accepts every answer allowed by its specification
and rejects every other answer in its domain. Each also exhibits an
accepted and a rejected input.

For example, [1.1.7](Panini/Certified/Opening.lean) tests whether an
entire sequence forms a consonant cluster. *kr* passes, *k* is too short
and *kar* contains a vowel. The theorem covers arbitrary sequences.

The project used AI to write and review formalizations. A different AI
agent reviewed each reading. The [review record](docs/certification.md)
documents assumptions and [corrections](docs/2026-12-29-local-coverage.md).
Independent Sanskrit scholarship is needed to evaluate the interpretations.
Some rules assume an analyzed word or evidence from a particular passage.
**A proof of the full grammar remains open.** It requires showing how
the inputs arise, how competing rules interact, and which complete
derivations are possible.

### What the two counts measure

**All 3,983 entries have individual proofs.** Each also appears on a
[checked dependency path](reports/whole-support.csv) from at least one
of the selected results about interacting rules. The two counts now
agree. A proof used in ten results still counts once.

The paths start from many different
theorems, often with different inputs. A reference can come from a
branch that a particular example never takes. To see the difference,
compare the [combined and single-theorem counts](reports/whole-support.md)
or try the [river-crossing example](docs/connected-readings.md).
There is no measured percentage for the correctness of the entire grammar.

How many separate theorems does that coverage depend on? The
[minimum cover](reports/whole-support.md#how-many-selected-theorems-are-needed-together)
gives two checkable lists. One shows which theorems suffice. The
other shows why choosing fewer from the current list cannot work.

For each of the [32 quarters](reports/whole-support.md#how-much-of-a-quarter-does-one-theorem-reach),
you can compare the combined count with the largest set of references
in a single theorem. The [gap table](reports/whole-gaps.csv)
now contains just its header.

### Can we tell which rule won?

We tried all 24 ways of ranking four rules that assign grammatical
roles. In this model, **only 18 behaviors can be told apart**, even
if we see every clause the generator can produce. Two rules assign
the object role under mutually exclusive conditions. Whenever those
two are adjacent in the ranking, swapping them leaves every output
unchanged. [Five yes or no questions](docs/whole-grammar.md#can-the-text-reveal-which-rule-has-priority)
distinguish all 18 behaviors. Lean proves that four cannot suffice.

The same 18 behaviors survive [when one event affects the next](docs/whole-grammar.md#does-following-a-longer-story-reveal-more-about-priority).
The reader can reject a sentence even when each individual word passes.
[One example](docs/whole-grammar.md#is-it-enough-to-check-each-mention-separately)
shows exactly where the word-by-word test goes wrong.

### Can we save a question by listening to the answers?

Hide both the role ranking and where the reader allows an exception
for a river name. Now 96 settings give 54 different behaviors. If we
choose all the test sentences in advance, we need **seven** yes-or-no
answers in the worst case. Choosing the next test after each answer
takes **six**. The seven-question minimum holds even if each question
can ask about any property of the set of readings for one input.
[See why both numbers are optimal](docs/whole-grammar.md#can-an-earlier-answer-save-a-question)
or run `lake env lean --run tools/Interview.lean -- LUDI 01`.

### What if two people have the same name?

In a [three-clause example](docs/whole-grammar.md#can-the-third-clause-tell-us-who-was-seen),
either of two participants could be the subject of the final clause.
The earlier clauses can rule one out even when every word stays the
same. Run `lake env lean --run tools/Story.lean` to see the possible
identities change as the evidence changes.

A [pitch observation](docs/whole-grammar.md#can-a-pitch-tell-us-who-was-seen)
can also distinguish the two people in a constructed example. Move
one particle next to the verb and that clue disappears. Try
`lake env lean --run tools/Pitch.lean`.

What if we know neither person's identity? In a
[sequence of paired examples](docs/whole-grammar.md#what-if-neither-actor-is-known),
pitch can tell us when the actor changed. Even perfect information
about every change leaves two ways to assign the names. Try
`lake env lean --run tools/Adjacent.lean`.

### Who sees whom?

In one [test with two known nouns](docs/whole-grammar.md#does-joining-the-nouns-hide-the-agent),
swapping who sees whom changes the spelling when both nouns are
singular and masculine. In the dual, both readings give exactly
*rāmāvaśvāvatrapaśyataḥ*. We can also
[work backwards from the unspaced text](docs/whole-grammar.md#how-much-can-a-reader-recover-without-spaces)
without being told how many nouns to look for. This reader covers
two genders of *a*-stems, restricted word junctions and three verbs.

For example, [one combined proof](Panini/Whole/GomatiWord.lean) follows
a possession claim into the word *gomatī*. An intermediate spelling
hides a marker needed by a later rule. If the program forgets that
marker, the spelling is unchanged but this derivation fails.
[See the test and its limits](docs/whole-grammar.md#what-a-deleted-sound-can-still-tell-us).

The same word enters a [test of rule 3.3.120](docs/connected-readings.md#can-we-still-hear-the-difference-in-a-sentence).
Try `lake env lean --run tools/Ford.lean`. In one constructed sentence,
adding a river-crossing interpretation doubles the number of derivations
from six to twelve. A reader still sees exactly six spellings.
If we can specify what the word means, [three yes-or-no questions](docs/connected-readings.md#which-observations-would-settle-the-question)
distinguish every observable setting in this singular example. Two
questions cannot do it. If every meaning is allowed, even the full list
of spellings leaves the naming rule undecided.

### How far can we follow a word?

For ordinary masculine and neuter short-*a* nouns, Lean now checks the
complete path from a case and count to every spelling at a pause. For
example, the ablative singular of *rāma* allows *rāmāt* and *rāmād*.
Returning just one, or the same spelling twice, fails the proof.
A [second checker](Panini/Whole/Replay.lean) takes a proposed noun history
and verifies its intermediate decisions directly.
[See a worked example, the exact scope and the remaining gaps](docs/whole-grammar.md).

### Who is doing the seeing?

In *mitre atra paśyataḥ*, the two friends could be seeing someone or
someone could be seeing them. Change the last word to *paśyati*.
The verb now has a singular subject. In this experiment the two friends
can only be the ones seen.

Try `lake env lean --run tools/Clause.lean -- mitreatrapaśyataḥ`.
The [reader](docs/whole-grammar.md#can-we-tell-who-sees-whom) takes
the whole string without spaces. Lean checks both that every reading
can be generated and that the reader misses none in this small grammar.

### Does it matter which two vowels meet first?

Try *i + i + a*. Starting on the left gives *y a* or *i a*.
Starting on the right gives *i y a* or *ī a*. In this model of ordinary
vowel contacts, **294 of 2,197 triples** have no answer in common
between the two orders. For 1,091 triples the two sets agree exactly.
[See the experiment and its limits](docs/whole-grammar.md#does-the-order-of-two-contacts-matter).

### Who gets the benefit?

Take a god who has a boy cook fruit. In [one reading of the causative
rules](docs/whole-grammar.md#when-two-agents-appear-in-one-sentence),
*pācayati* is possible when the god does not receive the main benefit.
It is also possible when he does and the benefit is explicitly stated.
Lean checks exactly when two such inputs can give the same sentence.

### What can a word tell us on its own?

In the two ordinary short-*a* paradigms and six listed nouns ending in
*n*, [Lean proves a maximum of six analyses](Panini/Whole/Bound.lean)
when the stem and gender are unknown. For *rāmābhyām*, the spelling
permits three cases and two genders. An actual dictionary can narrow
those choices. With gender, stem and number unknown, a spelling can
have at most **four cases** in this model. The accusative and instrumental
never coincide. [Try the noun reader](docs/whole-grammar.md#how-many-analyses-can-one-word-have).

For *rājñaḥ* in one object construction, the choice between a singular
genitive and a plural accusative depends on how the governing participle was formed.
[Compare the two derivations](docs/whole-grammar.md#does-the-origin-of-a-participle-matter).

### Can we read a whole phrase?

The [phrase reader](tools/Phrase.lean) recognizes 250 joined spellings.
For *cauraputraḥ*, the head is singular. The ending of the first member
has disappeared, so **singular, dual and plural all give the same text**.
With the two uses modeled here, the reader returns six readings.
[Compare the three readings of *caurasyaputraḥ*](docs/whole-grammar.md#what-does-a-lost-ending-hide).

For the [earlier three constructions](docs/whole-grammar.md#reading-a-joined-expression),
the spelling identifies a single reading. The [order proof](docs/whole-grammar.md#can-the-nouns-be-derived-in-either-order)
also checks every way of interleaving two stages on their dependent nouns.

```sh
lake env lean --run tools/Phrase.lean -- devobālenaphalaṃpācayate cauraputraḥ
```

An uninterrupted spelling can still contain separate words.
[See why the two genitives stay separate](docs/whole-grammar.md#is-a-continuous-spelling-a-compound)
in all 36 spellings of the place construction.

For longer nominal sequences, [the grouping proof](docs/whole-grammar.md#which-words-belong-together)
checks every possible grouping under supplied dependency and meaning
data. It covers arbitrary input lengths in this structural fragment.

For ordinary short-*a* compounds with unchanged word boundaries, [the
ending cannot resolve the grouping](docs/whole-grammar.md#can-the-ending-settle-the-grouping).
In one three-word test, two groupings and three cases give six readings
of *devalokagajābhyām*.

In a [four-rule test of case priority](docs/whole-grammar.md#three-tests-for-four-case-rules),
three questions about *dhanam* and *dhanasya* decide whether a scoring
agrees with the chosen interpretation on every noun input. Lean also
shows why two contexts cannot give that guarantee.

Can a word tell us which rule was used? In a test with time
expressions, *māsayordviḥ* has two readings. The action occurs twice
in both. The noun is dual, and either a genitive or a locative produces
the same spelling. The [reader](tools/Expressions.lean) checks this
distinction for three counting adverbs and also reads a separate
family of commands.

Calling someone by name can give the same spelling two different
pitches. The [vocative proof](docs/whole-grammar.md#calling-someone-by-name)
shows exactly when earlier words make that difference in the selected
reading. Try `lake env lean --run tools/Address.lean -- rāma rāmau rāmāḥ`.

For *asmabhyam*, where does the second *a* come from? Two readings
give *asma + bhyam* and *asm + abhyam*. Their [full pronoun tables](docs/whole-grammar.md#two-analyses-of-the-personal-pronouns)
agree at pause. Lean pinpoints the six stems in each table that differ
before the ending is attached.

How many times did someone eat before leaving? Under our
[reading of repeated actions](docs/whole-grammar.md#how-many-earlier-actions-could-the-string-describe),
*bhuktvā bhuktvā vrajati* can describe two, three, or any larger number
of eating episodes. The [reader](tools/Loose.lean) constructs a timed
example for any requested count in the permitted range.

Can a noun and two verbs each pass their own checks while the sentence
fails? [Try the six-sentence example](docs/whole-grammar.md#can-three-good-words-make-a-bad-sentence).
Its proof uses results from every chapter and checks that the same person
participates in both actions. It covers one construction.

How many actions can one sentence describe? In a [small model of
repetition](Panini/Whole/TripReplay.lean), a written pair of identical
forms can describe any number of episodes from two upward. Lean checks
a reader that can build a matching history for every permitted count.

Who sees whom in *rājānau bālau paśyataḥ*? With two kings and two
boys, the [three-word reader](Panini/Whole/SightExamples.lean) permits
either group as the subject. With one king and one boy the noun
endings settle it. [See the criterion and examples](docs/whole-grammar.md#who-sees-whom).

The [blessing example](docs/whole-grammar.md#what-an-earlier-proof-missed)
shows why checking the interpretation matters. An earlier version passed
Lean but missed an exception in the commentary. We corrected the
derivation and kept the earlier prediction for comparison.

Try [a sentence without spaces](docs/whole-grammar.md#can-the-reader-find-the-object-without-word-breaks).
The proof recovers *gomatī*, *jalam*, *pibati* and *atra* from
*gomatījalaṃpibatyatra* in a small, explicitly defined construction.
The [chapter breakdown](reports/whole-support.md#which-individual-results-draw-on-all-eight-chapters)
shows when a single theorem uses local results from all eight chapters.

Can a word in another sentence reveal where to split the text?
[The joint reader](docs/whole-grammar.md#can-another-sentence-settle-the-missing-breaks)
checks when this works.

How many roads does *pathaḥ* refer to? In the noun table it could be
one or several. [As the reference point for ‘near’](docs/whole-grammar.md#how-much-can-case-context-tell-us),
it leaves two readings, both singular.

Can we tell which rule won if its suffix disappears?
[Try all 5,040 rankings](docs/whole-grammar.md#when-does-a-deleted-suffix-hide-the-priority-order)
in a seven-rule example. Changing who is counted makes the difference
between one and three possible sequences before pronunciation.

Why does the literal sound list need 57 positions? For 41 groups,
vocalic *ṛ* and *ḷ* always occur together. Allow one position to stand
for both and the [minimum drops to 56](docs/whole-grammar.md#when-can-we-save-one-sound-position).
The shorter table cannot answer a query that separates the two.

[Why keep the actual vowel?](docs/whole-grammar.md#what-does-a-sound-group-lookup-forget)
In a two-rule test, *ṛ + a* gives *ra*, while *ḷ + a* gives *la*.
The two vowels agree on every group membership question above.

In a [two-rule experiment](docs/whole-grammar.md#does-repeated-vowel-substitution-always-stop),
every order of vowel edits stops. Six *i* vowels give 120 orders and one
answer, *ī*. For *i + i + a*, the choice of which adjacent pair to edit
first changes the answer from *ya* to *iya*.

The [word boundary proof](docs/whole-grammar.md#when-must-two-vowels-stay-separate)
adds exceptions before those edits. It shows why a particle pronounced
*u* can have one reading while the special particle *uñ*, pronounced the
same way, has three before non-Vedic *iti*.

See [which local proofs support the connected derivations](reports/whole-support.md).
The table traces Lean dependencies. The remaining work includes the
interactions outside these examples and independent Sanskrit review.

## Explore a disagreement

[Download the offline proof reader](https://raw.githubusercontent.com/joshi-rajat/panini-lean/main/reports/explorer.html)
and open the saved HTML file in a browser. Search for **3.3.120**.
Must a river crossing have an established name for the suffix *ghañ*
to apply? Change the two selections to compare
the strict reading with a model that admits the Kāśikā’s river example.
[Lean characterizes every disagreement](Panini/ReadingContrast.lean)
between the two programs. [Read the assumptions](docs/interpretations.md).

## Reproduce the results

Use [Lean 4.19.0 and Lake](https://lean-lang.org/install/) with Python
3.9 or later. Run these commands from the repository root.

```sh
./verify.sh
python3 tools/context_controls.py
```

The first command builds the library, [audits theorem dependencies](Audit.lean),
checks the numbered index and regenerates the reports. The second
prints just the context comparison using the included data.

[Earlier work and scope](docs/research-contribution.md) ·
[Milestones and worked examples](docs/project-history.md) ·
[How rules combine in two plural forms](reports/plurals.md)
