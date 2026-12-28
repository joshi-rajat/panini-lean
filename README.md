# Pāṇini in Lean 4

## Who was Pāṇini, and what is the Aṣṭādhyāyī?

**Pāṇini** was a scholar in ancient India. His book on Sanskrit grammar
is known as the [**Aṣṭādhyāyī**](https://learnsanskrit.org/guide/vyakarana/introduction/)
(अष्टाध्यायी). The title means **“The Eight Chapters.”** The book uses
nearly 4,000 short rules, called *sūtras*, to explain how to build words
and how their forms change in a sentence.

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
and check.** Imagine asking the computer to use *phala* (“fruit”) as the
subject of a sentence about two fruits. We want it to give the answer
*phale* and show which rule justifies each step along the way.

We use [Lean 4](https://lean-lang.org/), a programming language that can
check mathematical proofs. If scholars read a rule in two different ways,
we can write down both versions and see where they give different answers.
Lean checks what follows from each version. Sanskrit scholars still have
to decide which reading best fits the text.

## Milestones

### 27 December 2026 — First objective achieved

The fruit example illustrates the long-term goal. So far, we have used
Lean to check proofs about two smaller questions.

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
[Read the main theorems](Panini.lean) or [reproduce the checks](#reproduce-the-verification).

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
See [the proof for h](Panini/Minimum.lean) and [the two-set construction](Panini/TwoClasses.lean).

## What counts as short?

The target is [41 distinct sets](Panini/Inventory.lean) of 42 sound labels.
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
| At 43 sounds, what if consonantal l comes before a? | 17 cuts | [Reordered sounds](Panini/Markers.lean) |
| How few cuts if extra sounds are free? | 11 cuts | [11 nested families](Panini/Chains.lean) using 231 sound positions |

The last construction proves 11 is attainable. The minimum number of
sound positions at 11 cuts is a separate question. One cannot infer a
unique order from optimality either. Exchanging e and o preserves every
target set in this model.

The proof of [the total of 57](Panini/Total.lean) counts extra copies and
cuts together. A sound that occurs only once needs a cut after it. If
two such sounds have groups separating them in both directions, their
first following cuts must differ. We choose a list of sounds with this
property, charging each either to its own cut or to its extra copy.
The relative order of y and v accounts for the final unit of cost.
For [the lower bound of 11](Panini/Width.lean), intervals that end
together are nested, yet the inventory contains eleven groups that are
pairwise incomparable under inclusion.

## What can two words tell us about rule priority?

[The second model](Panini/Conflict.lean) starts with a short-a stem and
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

This is a conditional result about the specified rules, targets and
rendering. The separate *ajābhiḥ* example illustrates how the stage of
feminine stem formation affects eligibility. Which schedule Sanskrit
licenses, and how 1.4.2 works throughout the grammar, remain open here.

## Reproduce the verification

Run from this directory.

```sh
./verify.sh
```

Use [Elan](https://github.com/leanprover/elan) with the included
`lean-toolchain`, or put Lean 4.19.0 and Lake on the path. The project
uses the standard distribution only. The same checks can be run with
`lake build` and `lake env lean Audit.lean`.

[Panini.lean](Panini.lean) collects the main statements. [Audit.lean](Audit.lean)
walks the transitive dependencies of all imported project theorems, including
private lemmas. It rejects any axiom beyond `propext`, `Classical.choice`
and `Quot.sound`. This catches unfinished proofs. The code uses no
`native_decide`. The finite certificates are checked by the Lean kernel.

## Open questions

- What is the minimum sound count for 11, 12 or 13 cuts? The current
  11-cut witness gives an upper bound of 231 sounds.
- Which orders attain the total cost of 57 with more than 43 sounds,
  if any?
- Which additional rules and attested forms could distinguish competing
  readings of 1.4.2? The two policies currently agree on every state.

## Updating the project

Import new proof modules through [Panini.lean](Panini.lean) so the audit
visits them. Run `./verify.sh` before pushing. For a change confined to
the proof library and documentation, the following commands stage those
files and show the proposed update.

```sh
git add -- Panini/ Panini.lean README.md
git diff --cached
```

The [GitHub Actions template](ci/verify.yml) is inactive. A maintainer
with workflow access can move it to `.github/workflows/verify.yml` to run
the same checks on pushes and pull requests.

## Sources and modeling choices

- [The Śivasūtras](https://learnsanskrit.org/panini/shivasutras/) and
  [the Sanskrit sound table](https://prakrit.info/vrddhi/grammar/chapter-1/)
  give the [14 rows](Panini/Table.lean). We interpret literal membership
  before extensions to related sounds. Written abbreviations and intervals
  are distinct. The same written marker can identify two rows.
- [Wiebke Petersen’s paper](https://user.phil.hhu.de/~petersen/paper/petersen_jolli_proof.pdf#page=6)
  distinguishes minimizing sound repetitions first from minimizing total
  length. The [combined bound](Panini/Total.lean) permits arbitrary repetitions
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
