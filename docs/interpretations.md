# What does a proof of one sūtra establish?

Take a place on a river where people cross. Would the same rule let
us form a word for the crossing when it has an established name and
when someone is simply describing it?

For [3.3.120](https://avg-sanskrit.org/sutras/3-3-120.html), the
answer depends on how we read the surrounding rules. The strict
formulation requires a name. The Kāśikā also gives *avatāro nadyāḥ*
as a use outside names. The phrase is old. What we can check in Lean
is the exact effect of allowing that example in our two programs.

## Try the two readings

Open [3.3.120 in the offline reader](../reports/explorer.html#3.3.120).
The example holds the preverb *ava*, root *tṝ*, masculine gender and
the sense of a place fixed. Change the two selections. Lean computes
these answers to the question of whether this rule licenses the
suffix *ghañ*.

| Place | Use | Require a name | Also admit the river example |
|---|---|---|---|
| River crossing | Description | No | Yes |
| River crossing | Established name | Yes | Yes |
| Another place | Description | No | No |
| Another place | Established name | Yes | Yes |

The [certified reading](../Panini/Certified/InstrumentNames.lean)
uses the strict condition as stated in the AVG gloss and Tattvabodhinī.
The [earlier program](../Panini/Batch/B054.lean) includes the river
example when resolving several rules. We restrict its answer to
the roots and preverb of 3.3.120 so that another source of *ghañ*
cannot distort the comparison.

The [comparison proof](../Panini/ReadingContrast.lean) ranges over
every input in the shared model, including other roots, genders, roles
and either transitivity. The theorem `additional_iff` proves that the
second model retains every positive answer of the first.
`disagreement_iff` identifies the entire difference. It requires
*ava* + *tṝ*, a masculine place expression, a river crossing and
descriptive use without a name. Changing any of these conditions
removes the disagreement. The [four displayed cases](../tools/CompareReadings.lean)
illustrate that theorem. Only the strict reading enters the count.
The full range of exceptions intended by *prāyeṇa* remains open.

## What a documented interpretation records

A reading specifies the question, which facts we supply, the result
of this particular rule and the source for those choices. A different
commentary can lead to a different specification.

| Example | Our choice | What the program needs |
|---|---|---|
| [2.1.57, a blue lotus](../Panini/Certified/AttributeUsage.lean) | In the [Nyāsa reading](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm), *blue* narrows the possible lotuses and *lotus* narrows the possible blue things. The Kāśikā allows both the compound and separate words here. | The intended meanings and sets of possible referents. The linked page uses 2.1.56 in its heading, so compare the Sanskrit wording. |
| [5.3.14, forms with honorifics](../Panini/Certified/Diminutives.lean) | The attested paradigm of *tad* extends to the four honorifics. Other pronouns require [evidence of use](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.14.htm) in the same construction. | Pronoun, case, companion word, variety of Sanskrit and an independently analyzed example where required. A locative example alone cannot justify nominative use. |
| [6.1.35, changing a verb root](../Panini/Certified/RootReplacements.lean) | Following the [Kāśikā and Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.35.htm), compare the changed and unchanged spellings at the same position in a Vedic passage. | An identified occurrence, suffix and independently analyzed text. Missing or conflicting evidence leaves this test inconclusive. |

For each cited rule the [register](../reports/certificates.md)
links its input assumptions, source and AI review. A negative result
always refers to the question asked. A test for positive textual
evidence can fail simply because a citation is missing. That failure
cannot prove a form impossible in Sanskrit.

## How to go from local checks to a grammar

1. **Check the readings independently.** Ask Sanskrit specialists to
   specify permitted and excluded examples before seeing the programs.
   Record disputed readings separately and identify cases in which the
   programs would give different answers.
2. **Connect the inputs.** For each operation, prove that the preceding
   steps produce the analysis it needs, or declare exactly which
   facts come from a lexicon, a text, or the speaker's intended meaning.
   Check that each conversion between representations preserves the
   required distinctions.
3. **Check interactions.** State when a rule is visible, when a more
   specific one wins and which alternatives can coexist. Prove that
   the chosen procedure terminates on the declared domain, including
   cases with exceptions and optional outputs.
4. **Check whole derivations in both directions.** Prove that each
   generated result has a valid derivation and that every derivation
   permitted by an independently stated reference system is covered.
   Compare the results with held-out examples and counterexamples
   chosen by specialists. Report disagreements and exclusions.

The [plural study](../reports/plurals.md) is a small working example
of this second kind of proof. It explains why *mantraiḥ* and
*mantrebhyaḥ* differ and why the latter has two possible case readings.
It takes a particular stem class and priority policy as inputs. The
larger proof must justify when those assumptions apply.
