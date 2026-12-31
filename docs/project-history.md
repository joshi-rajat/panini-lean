# Project history and worked examples

These notes preserve the milestones of 27–31 December 2026. The
counts under each date describe that checkpoint. See the [project
overview](../README.md) for the current results and the
[comparison with earlier work](research-contribution.md) for attribution.

## Who was Pāṇini, and what is the Aṣṭādhyāyī?

**Pāṇini** was a scholar in ancient India. His book on Sanskrit grammar
is known as the [**Aṣṭādhyāyī**](https://learnsanskrit.org/guide/vyakarana/introduction/)
(अष्टाध्यायी). The title means **“The Eight Chapters.”** The book uses
nearly 4,000 short rules, called *sūtras*, to explain how to build words
and how their forms change in a sentence.

### Look up a rule

Open the [proof reader](../reports/explorer.html) in a web browser. If
you are viewing the repository online, download the HTML file first.
It works offline. Enter a number such as **1.4.2**, a Sanskrit phrase,
or an English topic such as *vowel*. You can also type *vrddhiradaic*
without diacritics. Each entry shows the original text, Roman spelling,
sound boundaries, the limits of the checks and a button that opens the
Lean source. Entries with the same text have links to one another.

**All 3,983 sūtras in this edition have a certified local reading.**
Lean checks each rule against a stated interpretation. The
[proof index](../reports/README.md) covers all eight chapters and 32
sections. The question of how to combine all these rules into a
working grammar remains open.

A **first pass** might check a single word. For a **certified local
reading**, Lean checks that a program accepts every answer allowed
by a written interpretation of the rule and rejects every other answer
within its input domain. A different AI agent reviews the interpretation
against the Sanskrit. The [register](../reports/certificates.md) lists
the assumptions, sources and reasons for each decision. The
[method](certification.md) explains why checking a rule in isolation
still leaves work on the grammar as a whole. See
[five examples of corrections](review-examples.md), including a
case where treating the final letter of *nau* like the final vowel
of *guru* led to the wrong answer.

The [first proof for 8.1.1](../Panini/Batch/B181.lean) checks that when
the model repeats an expression, each copy keeps the syllables in order.
The [later proof](../Panini/Certified/Repetition.lean) also checks where
this instruction applies and makes both copies use the same chosen
form. Other rules decide when to call for repetition.

[1.1.7](../Panini/Certified/Opening.lean) has a certified local reading.
For **any** proposed sequence of sounds in the model, the program
recognizes a consonant cluster exactly when there are at least two
consonants and no intervening vowel. Try *kr*, *k* and *kar*.
Only *kr* qualifies as a whole.

## How do you say “two fruits” in Sanskrit?

In English, we say “two fruits” and “three fruits.” The word *fruits*
stays the same. In Sanskrit, the ending of the word can tell you that
there are exactly two. Here is how [the word for fruit](https://learnsanskrit.org/guide/nominals/a-stems/)
changes when it is the subject of a sentence.

| How many? | Sanskrit | In Roman letters |
|---|---|---|
| One fruit | फलम् | *phalam* |
| Exactly two fruits | फले | *phale* |
| Three or more fruits | फलानि | *phalāni* |

## What are we building?

**Our goal is to turn all eight chapters into rules a computer can follow
and check.** The fruit example now works in a small part of the grammar.
Give it *phala* and the count two. It chooses the dual ending, changes
that ending, removes a marker and combines two vowels to get *phale*.
It can also show [each step and its rule number](../Panini/Fruit.lean).

We use [Lean 4](https://lean-lang.org/), a programming language that can
check mathematical proofs. If scholars read a rule in two different ways,
we can write down both versions and see where they give different answers.
Lean checks what follows from each version. Sanskrit scholars still have
to decide which reading best fits the text.

### What changes when we read a rule differently?

Consider a place where people cross a river. Does it need an established
name for one particular suffix to apply? In [the reader for 3.3.120](../reports/explorer.html#3.3.120),
change the description to a name and compare the two answers.
[Lean proves](../Panini/ReadingContrast.lean) precisely when the two
programs disagree. The river example comes from a traditional
commentary. See [the interpretations and assumptions](interpretations.md)
and [what the project adds to prior work](research-contribution.md).

## Milestones

### 31 December 2026 — When does the order of edits change the answer?

For the test input *i + i + a*, editing the first pair gives *ī + a*
and then *ya*. Editing the second pair first gives *iya* and stops.
In the [two-rule experiment](whole-grammar.md#does-repeated-vowel-substitution-always-stop),
Lean proves that these are the only two histories. Every finite input
terminates because each edit removes one vowel. Many histories can
still agree. Six *i* vowels have 120 histories, all ending in *ī*.

The [word boundary derivation](whole-grammar.md#when-must-two-vowels-stay-separate)
also checks when a vowel must stay separate. On a related example,
two procedures accept the same pair of readings for *vāyo* before
non-Vedic *iti*. The [comparison](../tools/CheckContinueO.lean) proves
that taking the first answer alone makes the result depend on which
procedure ran.

At the checkpoint `7fbe400`, the [dependency table](../reports/whole-support.csv)
traced 869 selected theorems to 2,678 of the existing 3,983 individual
proofs (67.24%). The other 1,305 already had proofs. Of the selected
theorems, 57 used at least one proof from every chapter. Their combined
paths reached 213 entries, and the largest individual set reached 126,
as in [Trip.exact](../Panini/Whole/TripClause.lean).

A dependency can occur in a branch that a given input never takes.
These counts measure reuse. The [whole grammar goal](whole-grammar.md#open-obligations)
still needs a common input model, coverage of competing rules and
exceptions, termination across rule families, and independent review
of the Sanskrit interpretations.

### 29 December 2026 — A local proof for every number in all eight chapters

**3,983 of 3,983 (100% local coverage).** The [last 36 readings](2026-12-29-local-coverage.md)
passed review. The [Lean index](../reports/CertifiedIndex.lean) checks
that each valid number retrieves its own program, specification and
proof, with no gaps or duplicates. A separate AI agent reviewed each
interpretation. Specialist review and a proof of the combined grammar
remain open.

In this edition, a lookup returning just one number for each Sanskrit
text can recover at most **3,914 of 3,983** entries. Some phrases repeat.
Adding the text of the nearest earlier rule listed as supplying omitted
words, or recording that there is none, recovers every entry. See the
[lookup proof](../Panini/TextLookup.lean) and [all repeated texts](../reports/repeated.md).

### 29 December 2026 — Local proofs for over 99% of the sūtras

**3,947 of 3,983 sūtras (99.10%)** have a certified local reading at
this checkpoint. The [Lean index](../reports/CertifiedIndex.lean) also
checks that exactly **36** numbers remain. The [chapter totals
and list of open rules](2026-12-29-nine-tenths.md) record the
723 additions and show how review changed four interpretations.
Chapters 1, 2 and 8 now have a local proof at every number.
A proof of the combined grammar remains open.

### 29 December 2026 — Local proofs for more than three quarters of the book

**3,224 of 3,983 sūtras (80.94%)** have a certified local reading at
this checkpoint. The [Lean theorem `atLeastThreeQuarters`](../reports/CertifiedIndex.lean)
checks the threshold using distinct sūtra numbers. The [chapter totals
and examples](2026-12-29-three-quarters.md) show where the 1,210
new readings fit and how review caught three mistakes. Combining the
rules into a complete grammar remains an open problem.

### 29 December 2026 — Local proofs for more than half the sūtras

**2,014 of 3,983 sūtras (50.56%)** have a certified local reading at
this checkpoint. The [Lean theorem `atLeastHalf`](../reports/CertifiedIndex.lean)
checks the threshold using distinct rule numbers. The [dated report](2026-12-29.md)
shows the 596 new entries by chapter. It also explains how review caught
a missing step in a rule about grammatical gender. Connecting all
the rules into one working grammar remains an open question.

### 28 December 2026 — A local proof for every rule in Chapter 1

All **351** rules in Chapter 1 have a reviewed local reading.
The [Lean theorem `chapter_1`](../reports/CertifiedIndex.lean) checks that
any valid number in this chapter has an entry with its own proof.
Some readings require an earlier decision about a word's meaning or
history. Showing that all those decisions fit together remains open.
The [dated account](2026-12-28.md) records the totals across
the book and [33 readings that needed revision](revisions.md).

### 28 December 2026 — Testing how rules work together

The [first six rules](../Panini/GradeResolution.lean) now work together
in a test of vowel changes. Given a proposed position and the history
of the word, the test checks whether a replacement is allowed and
whether its vowel has the requested grade. An exception can lift one
restriction while another still blocks the change.

We also [connected the two declensions to four rule readings](../Panini/LiveBhis.lean).
The [worked example](../reports/plurals.md) follows *mantra* from case and
count to the pronounced ending. One spelling, *mantrebhyaḥ*, still
fits two different cases.
The [latest report](../reports/README.md) lists each section with a local
certificate at every number. See the notes on [usage in Chapter 1](usage-limits.md)
and [compounds and case endings in Chapter 2](attested-limits.md)
for questions that depend on a choice of commentary or on further evidence.

### 28 December 2026 — One in five local readings

At the first checkpoint above one fifth, **807 of 3,983** rules had a
certified local reading. The [Lean index](../reports/CertifiedIndex.lean)
checks the rule numbers and the inequality. At this checkpoint
1,982 other rules had additional checks and 1,194 had only the initial
work. All eight chapters were represented. The [current report](../reports/README.md)
keeps the latest figures separate from this milestone.

### 28 December 2026 — Checking individual rules in both directions

The [new proof type](../Panini/RuleExact.lean) requires both directions of
a claim. Consider [1.1.1](../Panini/Certified/Opening.lean). It is one thing
to show that the vowel ā receives the label *vṛddhi*. It takes a stronger
proof to identify exactly which sounds qualify, checking every duration
in the model. Each review is tied to the source files that were checked.
The [live counts](../reports/README.md) change when we rerun the audit.

### 28 December 2026 — A second pass through Chapter 4

All 635 sūtras of Chapter 4 now have [additional checks](../reports/extensions.md).
That brings the first four chapters to **1,885 of 1,885** with a second
check. Each proof has a limited scope.

What can a word tell us about a person? In one [study of names for
students](../Panini/Derivation/TeachersTexts.lean), 72 forms tell us both
the tradition being studied and whether the word refers to one person,
two or several. The same forms can describe someone who already knows
the text. We cannot infer that distinction from these spellings.
[The research log](2026-12-28.md#second-pass-checkpoint) records
the counts and the gaps still open across all eight chapters.

### 28 December 2026 — Testing the opening two definitions

The first sūtra gives the name *vṛddhi* to **ā, ai, au**. The second
calls **a, e, o** *guṇa*. A small *t* in each definition helps specify
which lengths count. [What happens if we drop a length check?](integration.md#what-does-the-t-restrict)
Lean answers this for [168 modeled pronunciations](../reports/grades.md)
and also checks [which pitch patterns the definitions accept](../Panini/GradeNames.lean).

### 28 December 2026 — Which abbreviations must change?

The sound table uses the closing letter Ṇ twice. Suppose every closing
letter has to point to just one place, and every abbreviation still
starts at the first occurrence of its original sound. How many names
can we keep?

**39 of 41.** The two changes are forced. The short *aṆ* becomes *aV*
and *chaV* becomes *chaY*. For example, *aV* still picks out just
*a i u*. [See all 41 names](../reports/abbreviations.md) or
[read the proof](../Panini/Starts.lean). The alternative uses 45 sound
positions and 13 closing letters. [Every shortest table with these
starts and 13 stops](../Panini/Forced.lean) must repeat exactly *h*, *k*
and *p*.

What if the order matters? The construction keeps **29 of the 41
sequences** intact. [Lean proves](../Panini/Recital.lean) that the
remaining twelve must change under these limits. Keeping even the
last sound of every group requires all 14 stops. The experiment
leaves the text of the sūtras unchanged.

### 28 December 2026 — A second pass through Chapter 3

All 631 sūtras of Chapter 3 now have [additional checks](../reports/extensions.md).
For example, *apacata* can describe one person cooking or address a
group of cooks. [The proof](../Panini/Derivation/LetEndings.lean) shows
exactly which participant counts, roles and intended beneficiaries
allow the same spelling in a small model. It also checks how the Vedic
subjunctive interacts with optional changes in the endings.
These results cover specific readings of each rule.

### 28 December 2026 — How much context identifies a sūtra?

Our 3,983 entries use **3,914 different Sanskrit texts**. For example,
*bahulaṃ chandasi* appears eleven times. How do we know which one a
reader means? For this edition it suffices to give the wording and
the text of the nearest earlier rule listed as supplying carried words,
or to say there is none. [Lean proves this for every entry](../Panini/Identification.lean).
Other sources may still matter for interpreting a rule.

[Compare all 47 repeated texts](../reports/repeated.md) or
[read the transcription](../reports/transcription.tsv). Each original
spelling survives a [round trip through sound tokens](integration.md#reading-the-printed-text).

### 28 December 2026 — Three forms and six explanations

Can we tell which rule came first just by looking at the word?
[Compare the 24 combinations](../reports/experiments.md) in an experiment
with *bhavanti*, *ajābhiḥ* and *bhavya*. Six combinations give all
three expected forms. [Five tests](integration.md#the-five-tests)
distinguish them all, but two require looking inside the derivation.
The experiment includes deliberately changed orders of operations.

### 28 December 2026 — A second pass through Chapter 2

All 268 sūtras in Chapter 2 now have [additional checks](../reports/extensions.md).
One [study of names](../Panini/Derivation/LineageLoss.lean) tests how
removing an ending too early affects a later word for a pupil. Another
[study of compounds](../Panini/Derivation/CompoundNumber.lean) checks
when two words of different genders share the same dual form. Each proof specifies
the words, meanings and alternatives it covers. All 268 entries remain
partial.

### 28 December 2026 — A second pass through Chapter 1

All 351 sūtras in Chapter 1 now have [additional checks](../reports/extensions.md).
For example, two apparently identical deletions can lead to different
agreement choices. The [new studies](../Panini/Derivation) also test how
context affects the choice of verbal endings. These checks are limited
to their stated inputs. Chapter 1 still needs broader coverage and review.

### 28 December 2026 — Nine behaviors from three competing rules

With ties allowed, [the three-rule model](../Panini/Forks.lean) has exactly
nine different patterns of predictions. Four give a single result on
every input. Only one pattern gives both target *mantra* forms without
extra alternatives. [Changing the sound table](../Panini/Readback.lean)
preserves every prediction when the 41 sound groups retain their members.

### 28 December 2026 — The shortest sound table for every marker budget

A marker tells you where to stop reading a group of sounds. Can we
remove one and still describe all 41 groups in this study? Yes, if
we allow more space for repeated sounds. Each successive saving costs
more. The first costs two sound positions, the next four, the last nine.

| Available markers | Fewest sound positions |
|---|---:|
| 14 or more | 43 |
| 13 | 45 |
| 12 | 49 |
| 11 | 58 |
| 10 or fewer | Impossible |

[See all four layouts](../reports/layouts.md) with the start and stop of
every sound group. [Lean checks all budgets](../Panini/Design.lean), allowing arbitrary
rearrangement and reassignment of the starting and stopping positions.
The result concerns the 41 literal sound sets defined in
[our inventory](../Panini/Inventory.lean).
See [why 12 markers require 49 positions](integration.md#why-twelve-cuts-require-49-sound-positions)
and [why 11 require 58](integration.md#why-eleven-cuts-require-58-sound-positions).

### 28 December 2026 — A structural result across all eight chapters

Some rules leave out words supplied by earlier rules. The working
edition records where to look for that material and which headings
apply. How many times can we follow these pointers to an earlier rule?

**The maximum is 21 steps, visiting 22 sūtras.** Exactly three starting
points can reach this length, namely 6.4.117, 6.4.118 and 7.3.115.
[Lean checks the result](../Panini/Inheritance.lean) on the edition's
numerical annotations for all 3,983 entries. The [source report](../reports/inheritance.md)
shows the paths. This is a result about the recorded references. It
places no limit on the number of operations needed to build a word.

[The smallest navigation index](../Panini/Reduction.lean) needs **3,923
links** to preserve all the earlier sources reachable through the
edition's 20,890 distinct links. It lets a reader find the same source
rules. The original links still matter for identifying which words or
headings are inherited. [Look up a route](../reports/navigation.md).

### 28 December 2026 — Following a word through several rules

If all you see is *phale*, can you tell how many fruits there are? It
depends on what you know about the sentence. As a subject or a direct
object it refers to two fruits. The same spelling can be the locative
singular, as in “in one fruit.” The [seven-case search](../Panini/Grammar/Paradigm.lean)
finds all three readings for *phala* in the modeled settings.

We now generate and read back the seven non-address cases in three
numbers for ordinary masculine and neuter nouns ending in short *a*.
We supply the stem and gender. [Lean checks](../Panini/Concordance.lean)
where the two neuter calculations agree and when the difference between
*n* and *ṇ* changes a spelling. Other studies cover parts of verb
formation, compounds and sound changes between words.

The [integration log](integration.md) gives examples and limits.
The [chapter report](../reports/extensions.md) counts sūtras with additional
checks since the first pass. It updates whenever the audit runs.

In a [three-word example](../Panini/Clause.lean), one or more boys cook
fruit. We vary the number of boys, the number of fruits and the choice
between active and passive. Lean checks that the 18 readings yield 40
different joined spellings. Each spelling determines one reading in
that small model.

### 28 December 2026 — From rule numbers to testable claims

Our [working edition](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt)
has **3,983 numbered sūtras**. Lean checked that [our catalog](../Panini/Catalog.lean)
assigns each one exactly once to 200 groups. The first 183 groups contain
20 sūtras each. The remaining 17 contain 19 each.

The first [proof index](../reports/README.md) linked every sūtra to at least
one checked claim. **At that stage every entry was partial.** For example,
the [first section](../Panini/Initial.lean) tests definitions of vowels, and
the [pronoun study](../Panini/Pronouns.lean) asks when an expression can
receive a particular grammatical label. The models often start with
information a reader has already supplied, such as the sense of a word.
They still need to work together in a full derivation.

The [research log](2026-12-28.md) records the results, the choices
behind them, how to repeat the checks and where to resume.

For the [fruit example](../Panini/Fruit.lean), Lean proves that the program
returns *phale* exactly when the count is two. It also proves that the last
line of the explanation agrees with the program's answer. We assume an
ordinary neuter noun ending in short *a*, used as a subject. The program
does not infer the word's gender or its role in a sentence.

An [independent model of endings](../Panini/Batch/B160.lean) makes the
[same three choices](../Panini/FruitAgreement.lean) for this class. A
[comparison of two vowel models](../Panini/GradeAgreement.lean) checks
the last step of *phale* and explains why the plural needs different treatment. We also
settled [two questions about the 41 sound groups](../Panini/Frontier.lean).
Every solution with 57 places uses exactly 43 sounds and 14 cuts, and
the best possible sound count with 13 cuts is 45.

### 27 December 2026 — First objective achieved

We first used Lean to check proofs about two smaller questions.

**[Why does the sound h appear twice?](#why-the-sound-h-occurs-twice)**

“Monday through Friday” names five days by giving just the start and end.
Pāṇini uses a similar shortcut for groups of sounds in a list. We proved
that any list using this shortcut for all 41 groups we studied must
include *h* at least twice. Under [our counting rules](#what-counts-as-short),
the traditional list is as short as possible. Its 43 sound positions
and 14 end markers take up **57 places in total**.

**[Which rule wins when several apply?](#what-can-two-words-tell-us-about-rule-priority)**

We studied three rules that can change the ending of a word or the vowel
just before it. We tested them on two forms of the word *mantra*.
In our model, only one way of ranking the rules gives the right answer
in both cases without also allowing unwanted forms. Two different
explanations lead to that same ranking. To tell them apart, we need
an example where their predictions differ.

All 15 modules passed the proof audit at
[commit `353139e`](https://github.com/joshi-rajat/panini-lean/commit/353139edc35b007b7fd5c4cddd428e2ab0c55117).
[Read the main theorems](../Panini.lean) or [reproduce the checks](#reproduce-the-verification).

## Research questions for the full grammar

- Which rules apply at each step? When several apply, how do we choose?
- Can the rules send us around in circles, or do we always reach an answer?
- If we start with different rules, can we still reach the same answer?
  When does Sanskrit allow more than one answer?
- Can two rules give contradictory instructions?
- Using examples and rules checked independently by Sanskrit scholars,
  how can we tell whether the computer misses a valid form or accepts
  an invalid one?
- Can we remove any rules or symbols without changing the results?

The [open questions from the first two studies](#open-questions) give
concrete next steps toward these goals.

## Why the sound h occurs twice

**Three sound classes force h to occur twice.** Any two classes can always
be put in a single list without repeating a sound. Three is therefore the
smallest possible example. The result holds even if the other sounds can
repeat as often as desired.

The proof uses the way Pāṇini groups sounds in the
[Śivasūtras](https://learnsanskrit.org/panini/shivasutras/), a list of
sounds arranged in 14 rows.

## The short proof

Each group must occupy an unbroken stretch of the list. To see the
problem, keep only four sounds and cross out the rest. A stretch that
was unbroken stays unbroken. A check mark means the group includes
that sound.

| Group | Example rule | a | h | ñ | ś |
|---|---|:---:|:---:|:---:|:---:|
| aṬ | 8.3.3 | ✓ | ✓ | | |
| haŚ | 6.1.114 | | ✓ | ✓ | |
| śaL | 3.1.45 | | ✓ | | ✓ |

Suppose *h* appears just once. Each group must connect that *h* to one
of *a*, *ñ* or *ś* without passing through either of the other two.
There are three sounds to reach and only two directions to go. At least
two sounds must lie on the same side of *h*. To reach the farther one,
we would have to pass through the nearer one. That breaks the rule.
Even if those three sounds repeat, we can pick one occurrence from
each group and use the same argument.

With both occurrences, the traditional order restricted to the four
sounds is **a h ñ ś h**. Each required pair now sits together. For
the converse, put any two sets P and Q into four blocks in this order
— P only, both, Q only, neither. P and Q each occupy consecutive blocks.
See [the proof for h](../Panini/Minimum.lean) and [the two-set construction](../Panini/TwoClasses.lean).

## What counts as short?

The target is [41 distinct sets](../Panini/Inventory.lean) of 42 sound labels.
A competitor may reorder the sounds, repeat any label, and choose a new
start and end for every group. Each group has to be exactly the set of
labels in one interval. All the intervals must end at designated cuts.
Many groups may share one cut. We count cut positions, so the repeated
marker letter Ṇ at rows 1 and 6 contributes two positions.

| Question | Exact minimum | Checked witness |
|---|---:|---|
| How many sound positions are needed? | 43 | Traditional order |
| With just 43 sounds, how many closing positions? | 14 | Traditional order |
| How many positions in total, at equal cost per sound and cut? | 57 | 43 + 14 |
| With at most 13 cuts, how many sounds? | 45 | [An optimal layout](../Panini/Frontier.lean) |
| With at most 12 cuts, how many sounds? | 49 | [An optimal layout](../Panini/TwelveMinimum.lean) |
| With at most 11 cuts, how many sounds? | 58 | [An optimal layout](../Panini/ElevenMinimum.lean) |
| At 43 sounds, what if consonantal l comes before a? | 17 cuts | [Reordered sounds](../Panini/Markers.lean) |
| How few cuts if extra sounds are free? | 11 cuts | [A layout with 58 sound positions](../Panini/Tradeoff.lean) |

The [first construction](../Panini/Chains.lean) used 231 sound positions for
11 cuts. [Sharing sounds across groups](../Panini/Tradeoff.lean) brings that
down to 58. [The lower bound](../Panini/ElevenMinimum.lean) rules out
every shorter list with that few cuts.
The [new lower bound](../Panini/Frontier.lean) shows that saving even one
cut from the usual 14 forces the total up to at least 58. This rules out
every other split of 57 places and proves that 45 sounds is optimal with
13 cuts. Different orders can still be optimal. Exchanging e and o
preserves every target set in this model.

The proof of [the total of 57](../Panini/Total.lean) counts extra copies and
cuts together. A sound that occurs only once needs a cut after it. If
two such sounds have groups separating them in both directions, their
first following cuts must differ. We choose a list of sounds with this
property, charging each either to its own cut or to its extra copy.
The relative order of y and v accounts for the final unit of cost.
For [the lower bound of 11](../Panini/Width.lean), intervals that end
together are nested, yet the inventory contains eleven groups that are
pairwise incomparable under inclusion.

## What can two words tell us about rule priority?

[The second model](../Panini/Conflict.lean) starts with a short-a stem and
four case endings. It tests 7.1.9 (replace *bhis* with *ais*), 7.3.102
(lengthen the stem vowel) and 7.3.103 (change it to *e*). Eligibility
uses the actual decoded yaÑ and jhaL groups. The scores are fixed natural
numbers, higher scores win and ties retain all top outcomes.

Requiring *mantraiḥ* and *mantrebhyaḥ* as the unique outputs forces
**7.1.9 > 7.3.103 > 7.3.102**. Either target alone leaves room for other
orders. Always taking the later rule produces the erroneous *mantrebhiḥ*
in this fragment. The traditional reading also considers relative strength.
Our two simplified policies, favoring a suffix change or favoring a strict
exception within the sample, agree on every modeled state.

We can also recover both forms [without assigning scores](../Panini/DeclensionPriority.lean).
First give precedence to a rule that applies in a strictly smaller set
of circumstances. This is an explicit assumption. Only equally strong
competitors reach the later-rule comparison in 1.4.2. The result holds
whether the stem and ending count as one site or two.

Could more examples of ordinary *bhis* reverse that comparison?
[The linked proof](../Panini/LiveBhis.lean) checks the three actual rule
implementations. Whenever 7.1.9 can change the ending, 7.3.103 can
also propose a vowel change at that stage. Adding any finite number
of such analyses cannot give 7.1.9 an independent case against 7.3.103.
The argument leaves the Vedic variations in 7.1.10 open.

[The test selection proof](../Panini/Priority.lean) considers every list of
endings in this model, including lists with repetitions. A list identifies
the strict order exactly when it contains both *bhis* and *bhyas*.

The [comparison with another model](../Panini/PriorityAgreement.lean)
shows why the reader's analysis matters. For example, one fixed ranking
cannot predict both the ordinary and Vedic choices for *deva* if it
receives exactly the same information in both cases.

This is a conditional result about the specified rules, targets and
rendering. The separate *ajābhiḥ* example illustrates how the stage of
feminine stem formation affects eligibility. Which schedule Sanskrit
licenses, and how 1.4.2 works throughout the grammar, remain open here.

### A verb where the predictions can differ

Take *bhavanti* (“they are” or “they become”). At one stage the model
has three pieces, *bhū + a + jhi*. When can *jhi* change to *anti*?
If it has to wait until the first two pieces have formed *bhava*, every
way of ranking the available steps leads to *bhavanti*. If the ending
can change earlier, always choosing the operation farther to the right
leads to the unwanted form *bhuvanti*. Our other policy still gives
*bhavanti*.

[See all six possible paths](integration.md#when-can-the-ending-change)
and the [Lean proof](../Panini/Bhavanti.lean). The comparison shows why
we must specify when rules become available before testing priority.

## Reproduce the verification

Run from this directory.

```sh
./verify.sh
```

Use [Elan](https://github.com/leanprover/elan) with the included
`lean-toolchain`, or put Lean 4.19.0 and Lake on the path. The Lean proofs
use the standard distribution. The script also uses Python 3.9 or later
with its standard library to build the [index](../reports/coverage.csv).
It checks each link against a theorem name exported by the Lean audit,
the source module and the catalog assignment. To check just the proofs,
run `lake build` and `lake env lean Audit.lean`.

To trace a form, look up possible readings, or print the 21 cells of a
paradigm, run these commands after the build.

```sh
lake env lean --run tools/Words.lean derive phala gen 3
lake env lean --run tools/Words.lean read phala neuter phale
lake env lean --run tools/Words.lean paradigm rāma masc
lake env lean --run tools/Words.lean pac pacatām
lake env lean --run tools/Words.lean clause passive 1 3
lake env lean --run tools/Words.lean parse-clause bālenaphalānipacyante
lake env lean --run tools/Plurals.lean
lake env lean --run tools/CompareReadings.lean
lake env lean --run tools/Layout.lean price 1 5
lake env lean --run tools/Layout.lean names
lake env lean --run tools/Grades.lean a HLLL
lake env lean --run tools/Sources.lean 6.4.117
lake env lean --run tools/Sources.lean phala acc 3
```

After building, try these lines in a Lean file in this project.

```lean
import Panini.Fruit

#eval Panini.Fruit.derive? "phala" 2
#eval Panini.Fruit.explain? "phala" 2
#check Panini.Fruit.phale_iff
```

[Panini.lean](../Panini.lean) collects the main statements. [Audit.lean](../Audit.lean)
walks the transitive dependencies of all imported project theorems, including
private lemmas. It rejects any axiom beyond `propext`, `Classical.choice`
and `Quot.sound`. This catches unfinished proofs. The code uses no
`native_decide`. The finite certificates are checked by the Lean kernel.

## Open questions

- Which different orderings attain each minimum? The proof determines
  the sizes. It does not classify all the arrangements at each size.
- Can independent evidence settle when a base is ready for an ending
  to change? The answer affects what *bhavanti* can tell us about 1.4.2.

## Updating the project

Import new proof modules through [Panini.lean](../Panini.lean) so the audit
visits them. Run `./verify.sh` before pushing. For a change confined to
the proof library and documentation, the following commands stage those
files and show the proposed update.

```sh
git add -- Panini/ Panini.lean README.md
git diff --cached
```

The [GitHub Actions template](../ci/verify.yml) is inactive. A maintainer
with workflow access can move it to `.github/workflows/verify.yml` to run
the same checks on pushes and pull requests.

## Sources and modeling choices

- [The Śivasūtras](https://learnsanskrit.org/panini/shivasutras/) and
  [the Sanskrit sound table](https://prakrit.info/vrddhi/grammar/chapter-1/)
  give the [14 rows](../Panini/Table.lean). We interpret literal membership
  before extensions to related sounds. Written abbreviations and intervals
  are distinct. The same written marker can identify two rows.
- [Wiebke Petersen’s paper](https://user.phil.hhu.de/~petersen/paper/petersen_jolli_proof.pdf#page=6)
  distinguishes minimizing sound repetitions first from minimizing total
  length. The [combined bound](../Panini/Total.lean) permits arbitrary repetitions
  and counts one unit per sound position and per cut.
- [Petersen’s dissertation](https://docserv.uni-duesseldorf.de/servlets/DerivateServlet/Derivate-16535/petersen_dissertation.pdf#page=40),
  figure 2.7, pp. 32–34 and §6.1, motivates the inventory and the
  sound-first optimization problem. We separate the two aṆ readings, use
  the later Ṇ for iṆ, and omit the disputed *rĀ* entry. The
  [sūtra index](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/)
  helps check the Sanskrit forms. No historical novelty is claimed.
- [Rishi Rajpopat’s thesis](https://www.cam.ac.uk/system/files/rajpopat_phd_thesis_15_dec_2022.pdf#page=51)
  discusses the competing operations. [Peter Scharf’s review](https://www.sanskritlibrary.org/pub/scharf-ReviewOfRajpopat-InPaniniWeTrust.pdf#page=4)
  and [Rajpopat’s reply](https://list.indology.info/pipermail/indology/attachments/20230410/9738f590/attachment.pdf#page=1)
  motivate the scheduling example.

Lean verifies the consequences of these definitions. Textual interpretation,
the choice of inventory, and the accuracy of transcription require separate
scholarly judgment. Alternative layouts here may identify occurrences by
position. We make no claim that each one gives unambiguous spoken codes.
