# What can a finished word tell us about a disputed rule?

## A river crossing

Does *avatāra* require a conventional name? The
[Kāśikā on 3.3.120](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.120.htm)
discusses a river crossing outside that restriction. The [original comparison](../Panini/ReadingContrast.lean)
isolated the one disagreement about the suffix *ghañ*. The [new proof](../Panini/Whole/FordWord.lean)
asks if it survives when we decline the noun.

Both readings use the marked suffix to test whether the last vowel of
*tṝ* becomes *ār*. The marker disappears, leaving *avatāra* for the nominal
rules. In the river example, the strict reading has no output on this
route. The extended reading produces *avatāreṇa* in the instrumental
singular and both *avatārāt* and *avatārād* at pause in the ablative
singular. Lean proves the difference for **every case and positive count**.
It also proves the converse. Only the non-name river analysis creates an
extra word through this route. Other routes to the same word remain open.

### What if we hear the word without its intended meaning?

Suppose two explanations are available for *avatāraḥ*. One treats it as
a conventional name, the other as the river crossing. The stricter reading
returns the word once and the broader one twice. A listener who hears only
the spelling cannot tell which reading was used.

[NamePool.observable](../Panini/Whole/NamePool.lean) checks arbitrary
lists of competing analyses. Given a positive count, the two readings
produce different sets of spellings exactly when a non-name river analysis
is present and no other route already supplies *avatāra*. In particular,
*avastāra* cannot hide the difference. This works for all seven cases.

The proof uses a general fact about ordinary masculine and neuter
short-*a* nouns in this model. With gender, case and number fixed,
all permitted endings have the same length in precomposed IAST characters.
Remove that many characters, restore *a*, then check the recovered stem
by generating the word again. Both *avatārāt* and *avatārād* recover
*avatāra*. The decoder rejects *avatārena* in the instrumental singular,
where this model requires *ṇ*. It assumes the stated paradigm and a
word at pause.

Run `lake env lean --run tools/NamePool.lean` for 220 recovery tests
and 147 comparisons across the 21 case and number combinations.

### Can we still hear the difference in a sentence?

Take the constructed example *gomatī avatāram paśyati*, “The woman
with many cattle sees a river crossing.” Following the
[Nyāsa on 5.2.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm),
each accepted record of cattle represents an abundant holding. A single
record can therefore stand for many cows. The three words are shown
separately here so the two contacts are visible. The input records a
possession claim, who sees what, time, counts and candidate readings
of the object. A wrong bearer, repeated participant ID or incompatible
number blocks this singular construction.

The [object selection](../Panini/Whole/FordScene.lean) considers rival
instrument and place names from 3.3.118–125. [FordSight](../Panini/Whole/FordSight.lean)
derives the possessive feminine subject, the accusative object and
the agreeing present verb. [FordContact](../Panini/Whole/FordContact.lean)
then examines the two word boundaries. For the ordinary short-*a*
onset and unprotected final *ī* considered here, the union of the
included recitation choices gives these six spellings.

| First contact | Anusvāra before *p* | Labial nasal before *p* |
| --- | --- | --- |
| Glide | gomatyavatāraṃpaśyati | gomatyavatārampaśyati |
| Glide with doubled *t* | gomattyavatāraṃpaśyati | gomattyavatārampaśyati |
| Shortened vowel in hiatus | gomatiavatāraṃpaśyati | gomatiavatārampaśyati |

[FordJoined.six_or_zero](../Panini/Whole/FordJoined.lean) compares the
sets of spellings for any finite list of candidate analyses. The broader
reading adds all six exactly when the event passes the checks, the
non-name river analysis is present and there is no conventional name
for *avatāra* in the list. Otherwise it adds none. A rival such as
*avastāra* cannot hide the distinction. The inverse reader recovers
the subject type and the object base from the continuous string.

When both the name and the river analysis are available once, the
broader reading has twelve derivations for the same six spellings.
Thus even observing every spelling in this experiment cannot settle
the choice of interpretation without evidence about meaning.

This is a constructed test. The six spellings pool choices across
readings. Their count does not establish which ones a single school
would use. The contact model assumes the stated initial vowel and
verb. It tests only *t* for doubling. It omits supplementary doubling
of *y* (see the discussions of [1.1.58](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.58.htm)
and [8.4.47](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm)).
It does not repeat the doubling step after nasal assimilation or model accent.

Run `lake env lean --run tools/Ford.lean` to print the spellings.
Add `-- --check-all` to run 189 comparisons, replay 270 outputs, reject
540 altered strings and check all 16 combinations described below.

### Which observations would settle the question?

Suppose we can specify the meaning and ask whether a spelling is
permitted. For this singular construction, try just these three questions.

| Permitted meaning of *avatāra* | Proposed spelling | What a yes tells us |
| --- | --- | --- |
| River crossing only, outside the naming restriction | gomatyavatāraṃpaśyati | The broader reading is in use. |
| Conventional name only | gomatiavatāraṃpaśyati | Shortened hiatus is available. |
| Conventional name only | gomattyavatāraṃpaśyati | The *t* may double. |

[FordTests](../Panini/Whole/FordTests.lean) varies the naming reading,
the availability of hiatus and four treatments of doubling independently.
The 16 combinations give eight answer patterns. Two settings agree on
these three questions **if and only if** they agree on every spelling
question in this experiment, for every event and candidate list. Two
yes-or-no questions cannot do that, even if we choose the second after
hearing the first answer. These are hypothetical grammatical judgments.
A missing corpus example cannot by itself supply a negative judgment.

If we allow any lexical explanation, the naming distinction disappears.
[FordCatalog](../Panini/Whole/FordCatalog.lean) finds 38 stem and source
pairs under the strict reading and 39 under the broader one. Either way
there are 28 stems. Only three begin with short *a* in this inventory,
as required at the first contact. [FordLanguage](../Panini/Whole/FordLanguage.lean)
checks the complete set of spellings for those three objects and the three
possible possessive subjects. Linking the two Śākalya provisions, or
omitting the hiatus option when using the other doubling views, gives
four spellings per pair and **36** altogether. Pooling the options gives
six per pair and **54** altogether. These combinations test assumptions
in [FordSchools](../Panini/Whole/FordSchools.lean). They do not count
historical schools.

The [order of work](../Panini/Whole/FordSchedule.lean) poses a different
question. Once we have the three citation words, we can interleave the
steps at the two contacts. The proof checks all permitted orders and
rules out infinite runs in this contact system.
[FordExecution](../Panini/Whole/FordExecution.lean) also checks each
allowed partial history. With a policy fixed, every such history of
an admitted singular example can finish in at most four contact steps
in total. Changing which available side to work on first preserves
the spellings and how often each one occurs.

### Can two good choices make an impossible combination?

For the same singular subject, vary the number of objects seen. The
[citation words](../Panini/Whole/FordPlural.lean) have accusatives
*avatāram*, *avatārau* and *avatārān*. After the two joins the
[reader](../Panini/Whole/FordCounted.lean) recovers the subject type,
object base and grammatical number from the connected text alone.
For every plural output, changing the count to any other integer of
at least three leaves that spelling possible.

| Count of objects | Pooling each contact separately | Choosing one linked policy for both, then pooling |
| --- | ---: | ---: |
| One | 6 | 6 |
| Two | 3 | 3 |
| Three or more | 6 | 5 |

The table counts distinct spellings for one admitted subject and base
in this construction. The [second contact](../Panini/Whole/FordNumberEdge.lean)
uses the cross-word doubling reading documented there. The spelling
*gomatiavatārānnpaśyati* requires hiatus at the first contact and a
doubled *n* at the second. In the linked comparison, only the Śākalya
setting offers that hiatus and that setting requires a single *n*.
[FordConsistent](../Panini/Whole/FordConsistent.lean) shows that this is
the only extra combination for the plural and that changing the parse
cannot rescue it. The restriction comes from linking the settings.

For a collection of positive observations, we can also require **one
policy for the entire collection**. Each observation gives an event,
candidate meanings and a spelling. The dual *gomatiavatāraupaśyati*
and the plural *gomatyavatārānnpaśyati* each work separately. They
cannot share a policy. [FordEvidence](../Panini/Whole/FordEvidence.lean)
proves that whenever a collection fails this test, one or two of its
observations suffice to explain the failure. Its checker finds them in
two passes. The proof uses the inclusion of positive predictions of the
other non-hiatus settings in the unrestricted non-hiatus setting. It
does not cover negative judgments or unrestricted Sanskrit.

### Can a second use of the same name hide the difference?

The [three-clause test](whole-grammar.md#where-can-the-river-exception-be-heard)
requires the person seen in one clause to be named first in another.
If the later use requires a conventional name, relaxing that requirement
in the sighting alone cannot change any answer. Using *avatāra* only
later in the final clause lets us test the two assumptions separately.

## From an event to a noun

* [EventGrants](../Panini/Whole/EventGrants.lean) follows the interpretation
  of a reciprocal or pervasive action through primary choice and the
  same-meaning suffixes of 5.4.14–15. [EventChoice](../Panini/Whole/EventChoice.lean)
  checks preverb spans and preserves the alternative *ap* when *ṇa* applies.
* [RelationGrants](../Panini/Whole/RelationGrants.lean) distinguishes the two
  sources of *ghn* in derivatives of *han*. Its output still records the
  intended suffix, markers and outstanding instructions.
* [AgentGrant](../Panini/Whole/AgentGrant.lean) connects word relations and
  marked suffixes to the possibility of *śap*. [CustomaryAgent](../Panini/Whole/CustomaryAgent.lean)
  starts with an event and applies two prohibitions on *yuc* in the
  habitual readings. These results end before full word formation.
* [FinalToneChoice](../Panini/Whole/FinalToneChoice.lean) compares the pitch
  proposals that can survive on the final member of a compound. The supplied
  positions of the vowels remain fixed.

The [dependency table](../reports/whole-support.md) measures which local
proofs these derivations reuse. The [overall goal](whole-grammar.md) also
requires shared inputs, a complete treatment of rule conflicts and evidence
that each formal interpretation matches the intended Sanskrit.

## Which alternatives are still visible?

[AgentTail](../Panini/Whole/AgentTail.lean) identifies when a suffix
goes silent. A related problem occurs when distinct suffixes survive with
the *same* audible ending. For the [gerundive comparison](../Panini/Whole/GerundiveBranch.lean)
at 3.1.139 the two classes can both give *a*. The proof concerns
exposed suffixes, before all later host changes. [RelationSuffix](../Panini/Whole/RelationSuffix.lean)
takes a net name further, from *ā* and *nī* to *ānāya*.
[Prospective](../Panini/Whole/Prospective.lean) compares conditions on a
future or hypothetical action, preserving the grounds for a proposed ending.

[CompoundEntry](../Panini/Whole/CompoundEntry.lean) and
[CaseHead](../Panini/Whole/CaseHead.lean) handle grouping, case relations,
member order and changes to a head. [CollectiveNumber](../Panini/Whole/CollectiveNumber.lean)
follows collective readings to ordinary neuter endings. These procedures
start with analyzed members.

The [first](../Panini/Whole/FirstToneChoice.lean) and
[later](../Panini/Whole/MiddleToneChoice.lean) compound accent comparisons
require stable vowel positions. [LateAccentVeto](../Panini/Whole/LateAccentVeto.lean)
checks the specific priority between 6.2.173 and 174.
[BaseToneSelection](../Panini/Whole/BaseToneSelection.lean) checks the effects
of earlier accent proposals on dependent pitch. [DispositionName](../Panini/Whole/DispositionName.lean)
shows when two Vedic histories can be distinguished by accent.
The comparisons leave open conflicts across these groups.

## Does the same vowel always signal the same suffix?

For a masculine tool or site name with *ā* and *khan*, the
[Kāśikā on 3.3.125](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.125.htm)
gives two alternatives followed by four supplements. The
[declension proof](../Panini/Whole/ToolNames.lean) uses the deleted
marker to distinguish *ākhanaḥ* from *ākhānaḥ*. It tests all six names
and the twelve results at pause for the ablative singular. With *ud* and
*añc*, a water context instead blocks both *gha* and *ghañ*. The remaining
*lyuṭ* route must pass its own test. For an arbitrary positive count the
proof recovers the water condition and the required nasal marking from
the surviving history. This inversion uses the recorded source of the
word. It assumes the lexical identification of the two vessel stems.

The [preverb](../Panini/Whole/PreverbReadings.lean) and
[adverbial](../Panini/Whole/AdverbialChoice.lean) derivations follow
the meaning of the base through a change or loss of its suffix.
[ItArbitration](../Panini/Whole/ItArbitration.lean) derives choices about
inserting *iṭ*, including vetoes and exceptions. [NamedSut](../Panini/Whole/NamedSut.lean)
checks how grade and the change of *c* to *k* feed the accent test for
*pāka*. Each of these arguments uses its own domain of analyzed inputs.

## When does a spelling test go wrong?

Two earlier checks passed because their programs and specifications
shared the same assumption. The tests below now compare each assumption
with a separate representation.

* The stem-ending consonant list omitted SLP1 `R` (retroflex ṇ). Lean
  now proves equality with all three earlier tables for every character.
  [Seven regression tests](../tools/CheckStemEndings.lean) also compare
  with the decoded *haL* class and exercise the affected rules in 6.4.
* In a normalized IAST lexical key, *nau* ends in the diphthong *au*.
  Treating the final character as *u* incorrectly selected *yat* in
  the benefit model. The shared [ending test](../Panini/IASTFinal.lean)
  excludes final *ai* and *au* from short-*i* and short-*u* tests for
  every prefix. [Regression tests](../tools/CheckIASTFinal.lean) check
  feminine suffix choices, the benefit choices for *nau* and *guru*,
  and the special treatment of offerings. These include synthetic keys
  to isolate the spelling condition. The test assumes an explicit
  boundary for hiatus.
* At the join of *devas* and *aṅge*, the spelling *aṅge* had displaced
  the supplied lexical key *aṅga*. This lost an exception that preserves
  the initial *a*. [BeforeContact](../Panini/Whole/BeforeContact.lean)
  now preserves the supplied key while taking the next sound from the
  actual form. Its tests cover *aṅge* in the specified Yajus context
  and *avratās* in the same verse quarter, with and without lexical keys.
* Vedic *āṅ* initially receives an ordinary designation. An independent
  exception then requires nasal long *ā* in the project's reading of
  6.1.126. Looking only at the initial designation had left an extra oral
  spelling before *ṛ* and *ḷ*. [ShortGrant](../Panini/Whole/ShortGrant.lean)
  now proves that neither shortening option can undo this protection.

## What happens at a new contact?

[TripContinuous](../Panini/Whole/TripContinuous.lean) joins a possessive
subject, a derivative of *kṛ* and a sequence of earlier actions ending
in *vrajati*. It checks both new contacts, including when *p* or *v*
may double before *r*. The inverse reader recovers a history for a given
request. When the request is unknown it computes the possible numbers
of intervening episodes under the selected school and register.

[SutAfter](../Panini/Whole/SutAfter.lean) follows the inserted *s* into
the next sound changes. It distinguishes the two treatments after
*pari* with an intervening augment. For *sam* directly before the
insertion it proves that the special *ru* rule wins over ordinary
anusvāra. This route stops at the intermediate visarga.
