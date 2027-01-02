# What would a proof of the whole grammar establish?

For a given meaning, vocabulary and reading of the rules, which finished
expressions are possible, and how can each be derived? A program could
return a correct word by applying a rule in the wrong place. It could also
return one good word while silently losing an allowed alternative.
Checking the complete history catches both problems.

The target is a single account of the eight chapters with a stated domain
of inputs, independent rules for legal derivations, and a terminating
procedure. Every returned derivation should be legal (soundness), every
legal derivation should be found (completeness), and no legal choice should
get stuck. The 3,983 local certificates establish properties of separate
operations. Their count gives no percentage for this target.
The [support report](../reports/whole-support.md) traces selected derivation
theorems back to specific local proof terms. The verification script
regenerates the paths and checks that the expected dependencies survive.
It also fails if any numbered entry loses its last path, even if every
theorem still meets its individual minimum.

On 1 January 2027, 1,173 selected theorems first reached all 3,983
local proofs. At that checkpoint, 57 results each referenced at least
one local proof in all eight chapters. The largest such set had 126
entries. See the [current breakdown](../reports/whole-support.md#which-individual-results-draw-on-all-eight-chapters).
The [open obligations](#open-obligations) remain.

See [how a disputed suffix affects the final word](connected-readings.md)
and which steps of noun formation the newer proofs cover.

## One word, with the decisions left in

Take *phala* in the instrumental plural. The count picks the plural column.
The third case and that column pick the ninth of the 21 endings, *bhis*.
The competing rules in this model select 7.1.9. After substitution and
joining, the ending is *ais*. At a pause it becomes *aiḥ*, giving *phalaiḥ*.
The [check and negative tests](../Panini/Whole/Nominal.lean) reject a
history that keeps *phalaiḥ* but credits 7.3.103, uses the wrong ending
index, or records the wrong intermediate spelling.

The input here is an ordinary masculine or neuter noun ending in short
*a*, a case and a positive count. The parser checks a nonempty prefix in
the [supported alphabet](../Panini/Integration/Retroflex.lean). Callers
supply lexical status and gender. The model covers seven cases, three
numbers and two genders. It excludes address, exceptional stems, Vedic
overrides, accent and the effect of a following word.

| What Lean checks | Where to read the statement |
| --- | --- |
| Every legal intermediate can continue. A chain retains every licensed choice. | [Pass.continues and chain](../Panini/Whole/Pass.lean) |
| Number and the underlying ending agree across two transcriptions, including the two spelling differences. | [recitations and selected](../Panini/Whole/Attachment.lean) |
| At four visible endings, narrower scope wins. Catalog order resolves the remaining competition. The winner leaves no further move among these three rules. | [winner_iff and quiescent](../Panini/Whole/Boundary.lean) |
| Seven of the 21 cells per gender use that conflict computation. All 42 cells match an explicit table before pause. | [resolve_exact](../Panini/Whole/Resolution.lean) |
| At pause both final *t* and *d* survive in the ablative singular. The lexical prefix controls internal *n* in the affected endings. | [dental_exact and spellings_iff](../Panini/Whole/Surface.lean) |
| For every request exactly the licensed histories are returned. The old generator agrees even on order and multiplicity. The analyzer recovers every compatible reading. | [sound_complete, agreement and inverse](../Panini/Whole/Nominal.lean) |

For example, the ablative singular of *rāma* gives *rāmāt* and *rāmād*.
The proofs of multiplicity and distinctness rule out returning *rāmāt*
twice. Only the ablative singular has two spellings here. Changing the
definition of a site in the boundary comparison preserves these histories
with the same priority criteria. The proof does not vary all priorities.

The stages above are finite by construction. Their proofs use no search
cutoff. The implementation shares parts of the earlier paradigm code.
Agreement with that code is a consistency check. The separately stated
conditions and the explicit pre-pause table are the specification being
checked. They still need independent Sanskrit review.

## Where did the case come from?

A [construction](../Panini/Whole/Construction.lean) now supplies possible
cases from an analyzed context. Every allowed choice at an admitted count
and stem extends to a complete history. The [citation proof](../Panini/Whole/Cases.lean)
checks the suffix actually attached in that history. Knowing just the
spelling *bhyām* cannot distinguish instrumental, dative and ablative dual.

* [Ordinary arguments](../Panini/Whole/Arguments.lean) carry an event,
  participant, role and record of earlier expressions. If the only
  outstanding relation is already conveyed elsewhere, the noun has only
  its intrinsic content left to express. This gives the first case.
* [Object exceptions](../Panini/Whole/Object.lean) distinguish adding a
  choice from replacing the default. In the bodily motion example
  *grāmam* and *grāmāya* are available when the target is a destination.
  Marking that same target as a path traversed removes the dative.
  An omitted goal verb in the separate purpose construction requires
  the dative. A marked offering register adds a case choice only. The
  ordinary spelling stage does not establish a Vedic realization.
* [Separation](../Panini/Whole/Alternatives.lean) with a licensed
  *vinā*, *pṛthak* or *nānā* link gives four histories at the singular
  and three each at the dual and plural. In the dual, instrumental and
  ablative each give the same form, e.g. *rāmābhyām*. A second example
  shows how a directed disregard relation can add a genitive reading
  with the same dual spelling as the locative.

These are separate constructions. The input fixes the kind of construction,
who is involved, and the relevant facts about them. The negative controls
in [Examples](../Panini/Whole/Examples.lean) change event identifiers,
purpose links, path membership and expression records one at a time.

## Can we check a proposed derivation directly?

For either noun family the [replay checker](../Panini/Whole/Replay.lean)
checks one submitted history. It reads the actual case citation, checks
the number and position in the triplet, and tests the steps through
the final spelling. For the short-*a* branch it checks each proposed
[winning rule](../Panini/Whole/LocalWitness.lean) against the live
candidates and each possible defeat. For the six *n* stems it checks the
base, grade, both sides of the junction and the pause. Lean proves that
this accepts exactly the histories the generator returns. The two
procedures share some underlying tests. They do not constitute independent
linguistic sources.

## Where did the role come from?

Consider a journey. Which participant is the destination, and was the
road itself traversed? In the [object proof](../Panini/Whole/ObjectsFromEvents.lean),
a principal's ordering identifies a desired participant. Another route
uses an effect on an unintended participant that matches a normal effect
on a chief goal. A third covers the eight-root reading of an unassigned
second object. A qualifying unexpressed object goes through the same case
exceptions and both noun families. A prior role designation and an
earlier expression of a role are different tests.

The [role procedure](../Panini/Whole/Designation.lean) takes a proposed
event analysis, participant, expression record, noun and count. It
checks which roles the supplied evidence licenses, then chooses case at
that exact event, participant and role. Every retained role has a full
continuation when the noun and count are admitted. The proof checks all
six ordinary role types. It assumes a single outstanding relation for
each candidate and no competing special case construction.

* [Source and recipient](../Panini/Whole/Participants.lean) use facts
  such as the direction of a teaching link, the first recorded appearance
  sites, or the time of an earlier request. A reply simultaneous with the
  supposed request fails the strict precedence check. These are separate
  semantic inputs whose consistency with the lexicon is still open.
* [Competing evidence](../Panini/Whole/CompetingRoles.lean) includes an
  intentionally inconsistent test input. Independent root and sense fields
  can supply two candidate roles. The diagnostic exposes the conflict even
  when both interpretations give the same word. With no earlier marks this
  happens exactly in the dual and plural. The test supplies no evidence
  that the inconsistent combination is permissible Sanskrit.
* [Changes of role](../Panini/Whole/Marks.lean) check earlier expression
  after the change. For prefixed *krudh* in the directed anger example,
  marking the old recipient leaves *rāmam* intact. Marking the new object
  gives *rāmaḥ*. For the posture group it matters which preverb is closest.
* [Entry into a place](../Panini/Whole/Entering.lean) exposes an input gap.
  A graph can record a location without registering it as a participant.
  In that case the local reading of 1.4.47 accepts a proposal that the
  general reading of 1.4.45 cannot supply. The combined procedure checks
  both. It proves that membership is precisely the missing condition for
  a proposal already accepted by the specialized rule.
* [A fixed-term exchange](../Panini/Whole/Hire.lean) and
  [the causative](../Panini/Whole/Causee.lean) illustrate two kinds of
  optionality. A maximally effective means can also be construed as
  recipient under 1.4.44. The readings coincide only in the dual.
  For the analyzed causee of *hṛ* or *kṛ* the two cases instead stay
  distinguishable even with unknown noun and count. Both comparisons
  assume no earlier expression. For [the joint designation of *div*](../Panini/Whole/Joint.lean)
  the two individual case tests have disjoint outputs. Requiring a
  single spelling to pass both would erase all results. Choosing which
  relation to express is left explicit in this experiment.

### Did the two participants separate?

The [source procedure](../Panini/Whole/Source.lean) checks the dependency
on the action before testing loss of contact, fear or protection, an
unbearable experience, prevention, or an attempt to hide. In the last
reading an observer can actually see the person trying to hide.

The [motion comparison](../Panini/Whole/Separation.lean) lets both endpoints
move. They must start together and finish apart. Given the number,
earlier expressions and final spelling, the comparison with the older
coordinate test isolates two extra requirements. The reference must be
distinct from the mover, and the nominal must contribute to this action.
A mere dependency on a noun with the same numeric identifier fails.
The controls check both *grāmāt* and *grāmād*.

### Who prompted whom?

[The paired construction](../Panini/Whole/Instigation.lean) checks that
the person prompted was a principal in the simple action, that the
instigator influenced this very person and that both participate in
the new action. A test with two earlier principals passes the instigator
test on its own but fails the combined test because the prompt was
directed at the other principal. A supplied active finite expression
marks the instigator as agent. The two names *hetu* and *kartṛ* stay
together. The alternative causee roles remain separate.

[The result](../Panini/Whole/CausativePair.lean) gives two forms at pause.
It covers all licensed pairs, with independent counts, and can recover
the causee role from the second word across the supported families.
The active example gives (*devaḥ*, *rāmeṇa*) and (*devaḥ*, *rāmam*).
These are pairs of isolated forms. The four-word example below uses a
different root with a fixed role for the person prompted.

### Comparing roles for a fixed noun

For one available entry and positive count, two case rows have disjoint
spellings or the same alternatives in the same order. A single common
spelling implies equality of both full lists. The [case proof](../Panini/Whole/Contrast.lean)
checks the common suffix table for any ordinary base and the six listed
entries. The [role proof](../Panini/Whole/RoleContrast.lean) first tests
which earlier expressions match the role.

| Number | Groups that share spellings within an entry |
| --- | --- |
| Singular | Nominative and accusative for neuter short-*a*. Ablative and genitive for the six *n* stems. |
| Dual | Nominative and accusative. Instrumental, dative and ablative. Genitive and locative. |
| Plural | Dative and ablative. Also nominative and accusative for neuter short-*a*. |

## From counts to a joined sentence

The [cooking example](../Panini/Clause.lean) fixes a present-tense
event with boys cooking fruit for someone else. It fixes the vocabulary,
word order and participants. Its earlier proof identified 40 spellings
from 18 combinations of voice and number. The new proof verifies a
route through the actual noun histories and the finite verb record.

1. [Counts](../Panini/Whole/Counts.lean) accepts arbitrary positive
   counts for both parties. Zero on either side produces no derivation.
2. The finite reading supplies the expression record for
   [both nouns](../Panini/Whole/Frame.lean). In the passive the boys
   take the instrumental and the fruit takes the nominative. The
   [verb record](../Panini/Whole/Predicate.lean) now shows the number
   of the fruit in its ending. In the active it shows the boys' number.
3. The [pre-pause state](../Panini/Whole/PrePause.lean) still has its
   final consonant. The [sentence calculation](../Panini/Whole/Sentence.lean)
   feeds those actual sounds into the boundary rules. It retains both
   noun histories and the verb record with each joined spelling.

For example, *bālenaphalānipacyante* has a singular agent and a plural
patient in this frame. The theorem `Frame.shared` characterizes the
information lost in the spelling. Two requests can share a sentence
exactly when the voices match and the two counts agree separately in
grammatical number. A count of three and a count of four are
indistinguishable. No choice among singular, dual and plural is lost.

The derivation records cover the noun and verb decisions described
above. The last boundary operations are checked by the resulting list
of utterances. This does not assign a separate proof to every
intermediate sound change in a general sentence.

### Which participant controls the verb?

The [agreement proof](../Panini/Whole/Agreement.lean) checks the marked
ending against all 18 positions, retaining its series, person, number
and citation. A pronoun only counts when its referent and role match an
expressed pair. For one expressed role and at most one associate, this
recovers the earlier controller for every cardinality, including zero.
The [joined proof](../Panini/Whole/EndToEnd.lean) uses the actual
verb record to check the count of the boys in the active and of the
fruit in the passive. It checks both noun histories before the junction.

Separately, 1.4.106 gives a useful test of interaction. In the local
reading of a teasing quotation, the two verbs change person together,
and the attendant takes singular even if several people are involved.
The paired procedure covers every supplied pair of expression records,
including overlapping speaker and addressee evidence. The theorem
establishes a unique pair of **marked endings**. Recognizing teasing
in discourse, deriving complete quoted verbs and joining the quotation
remain open. The caller supplies the construction and the two verb series.

## When two agents appear in one sentence

Take *devo bālena phalaṃ pācayati*, “The god has the boy cook fruit.”
Spaces here aid reading. The program checks the joined string. It
considers both word-final nasal alternatives before *p*. The noun
*deva* names the instigator and *bāla* names the original cook.

1. [Check the event](../Panini/Whole/Cooking.lean). The instigator
   prompted this cook. The cook acted independently in the earlier
   event. The fruit was already its object. All three participants are
   distinct and linked to the outer event.
2. [Assign case](../Panini/Whole/ThreeNouns.lean). The active verb
   expresses the instigator, leaving the cook in the instrumental and
   the fruit in the accusative. Only the instigator controls agreement.
3. [Check the benefit](../Panini/Whole/Benefit.lean). For the singular
   the choice is *pācayati* if the instigator has no recorded principal
   benefit, *pācayate* if he has one and it is implicit, and either form
   if a cue explicitly matches one such result. A cue about another
   result, person or event does not suffice.
4. [Build the verb](../Panini/Whole/Conjugate.lean) and
   [join the words](../Panini/Whole/CookBoundary.lean). The proof checks
   *pac → pāc → pāci → pāce → pācaya*, six third-person present forms
   and the resulting junctions. The plural *devās* before *b* is
   checked along one path through *ru*, *y* and loss of *y*.

The [forward theorem](../Panini/Whole/CookClause.lean) ranges over
arbitrary event records and counts. Each admitted reading reaches every
spelling in a separate table. A second procedure checks a supplied
history. A zero count or an inadmissible event yields no derivation.

The [inverse theorem](../Panini/Whole/CookInverse.lean) distinguishes
54 combinations of three grammatical numbers and two ending series
across 120 distinct spellings. Two admitted inputs share a spelling
exactly when the three numbers agree pairwise and either the principal
benefit tests agree or at least one has a matching cue. Thus even a
correct analysis of the ending can leave the beneficiary uncertain.

This result is confined to transitive *pac* with these three nouns in
this order and the active agent reading. The cues, event links, lexical
identities and lack of speaker or addressee pronouns are supplied. A cue
is evidence in the input, never a fifth spoken word in the output.
The proof does not enumerate every intermediate pronunciation history.

## Repeated steps and the timing of *jhi*

The [rank proof](../Panini/Whole/Ranked.lean) compares a search program
with a separate description of legal steps and final states. An
implementation must show that every legal step appears in its search,
every returned step is legal, and every step strictly decreases a natural
number. A [representation proof](../Panini/Whole/Representation.lean)
also checks for missing paths through states the program never named.

The [bhū example](../Panini/Whole/Bhu.lean) uses those proofs. The caller
supplies a dictionary, the selected entry, count, participant information
and any associated pronoun. The fixed reading is agentive present, in
the ordinary *bhvādi* class. [Admission](../Panini/Whole/Origin.lean)
checks the entry and action sense, derives third-person plural agreement,
retains the marker records and tests the *śap* insertion before the
five-rule experiment starts. Other requests fall outside this example.

The [visible rewrite proof](../Panini/Whole/Visible.lean) allows a proposed
history to give arbitrary lists of pieces at each step. Every legal prefix
from *bhū + a + jhi* extends to a finished path in at most four steps
in total. The result holds for both timing choices and all assignments
of numerical priorities to rules at each configuration. With tied
priorities the two choices reproduce the [earlier comparison](../Panini/Bhavanti.lean).

| When *jhi* may expand | Paths to *bhavanti* | Paths to the rival *bhuvanti* |
| --- | ---: | ---: |
| After the preceding pieces fuse | 1 | 0 |
| As soon as the preceding span is available | 5 | 1 |

These are model predictions. The proofs do not choose an interpretation
of the timing rule, establish the rival as acceptable Sanskrit or show
that other rules cannot interfere. The bound covers the five rewrites
after insertion. It says nothing about a global bound for the book.

## Which version of a stem can a rule see?

For *rājan* with *bhis*, the final *n* disappears before the finished
word is pronounced. The three earlier rules that could change a short
*a* stem or its ending must still see the *n* in this reading of
8.2.1–2. The [observer calculation](../Panini/Whole/Visibility.lean)
uses effective rule numbers from the catalog and the purpose of each
operation. It also handles the separate exception of 8.2.3 for *mu*.

The [boundary calculation](../Panini/Whole/AnBoundary.lean) checks the
*pada* designation, exclusion of *bha*, deletion and the local
prohibition test. The [comparison through pause](../Panini/Whole/An.lean)
changes only the information passed to the earlier observers. On one
side they know they are operating on or before a *sup* ending. On the
other we deliberately omit that information.

| *rājan* with | Correct view in this model | When every observer sees the deletion |
| --- | --- | --- |
| Instrumental plural | rājabhiḥ | rājaiḥ |
| Instrumental, dative or ablative dual | rājabhyām | rājābhyām |
| Dative or ablative plural | rājabhyaḥ | rājebhyaḥ |
| Locative plural | rājasu | rājeṣu |

For every admitted prefix the two views give different words in each of
these seven cells. The claim concerns an ordinary short *-an* window
with unchanged prefix, outside the *ahan* exception, compounds and
address. Lexical classification is supplied. The last column gives
deliberately altered computations, without judging those strings in
other contexts. General interaction between overlapping edits is open.

## Recovering a stem from a word

[Six alternating masculine nouns](../Panini/Whole/Alternating.lean)
now use the same [case-selection interface](../Panini/Whole/Context.lean)
as the two ordinary short-*a* paradigms. Their 126 cells cover *rājan*,
*śvan*, *yuvan*, *ātman*, *pathin* and *mathin*. All 28 cells in the
overlap with the visibility calculation agree. The separate proof
retains both *rājñi* and *rājani* in the locative singular.

The [inverse](../Panini/Whole/Unknown.lean) needs no supplied lemma,
gender or case. Every ordinary ending in the model has between one and
six characters. Trying six cuts with two genders and the six other
lexical entries gives 18 probes regardless of word length. Every entry
capable of producing the word is among those probes. The proof also
checks the inverse after applying a construction's case restrictions.

A word can suggest a plausible split at a place where there is no
lexical boundary. For example *devebhyaḥ* admits dative or ablative
plural of *deva*, as well as a masculine nominative singular if we
allow *devebhya* as a stem. The latter is a mechanical possibility.
The spelling test does not establish it as a dictionary entry. Given
a dictionary, `Unknown.fromList` restricts the analyses to its entries.

[Collision.collision_iff](../Panini/Whole/Collision.lean) proves that
this is the only way two different ordinary short-*a* stem spellings
can produce the same word in this model. The ending *-aḥ* is the
only ending in either table that is a proper suffix of another,
*-ebhyaḥ*. A known grammatical number therefore determines the
ordinary stem spelling, even when the case and gender are both unknown.
The qualification matters. For *pathaḥ*, the open spelling test admits
a singular of *patha* alongside singular and plural readings of *pathin*.

### How many analyses can one word have?

[The sharp bound](../Panini/Whole/Bound.lean) for the unfiltered model
is **six**. Count one analysis for each combination of entry (including
gender), case and grammatical number. Different internal histories for
the same combination count once. Six is attained exactly when a supported
ordinary prefix is followed by *-ābhyām*. For *rāmābhyām* the three
possible cases are instrumental, dative and ablative, all dual. The
spelling alone permits each in either gender. Fixing a dictionary can
remove candidates, including the mechanically proposed neuter analysis.

The [ordinary bound](../Panini/Whole/Capacity.lean) applies to arbitrarily
long words by comparing suffixes. For every word from a listed alternating
entry, Lean checks that its own readings together with all compatible
ordinary candidates number at most five. The maximum of six is specific
to the families and spelling conventions here.

After building the project, try the [reader](../tools/Noun.lean) on
precomposed lowercase IAST forms at pause.

```sh
lake env lean --run tools/Noun.lean rāmābhyām devebhyaḥ rājabhiḥ pathaḥ
```

Add `-- --trace` after the file name to print the decisions. Each recovered
[history](../Panini/Whole/Explain.lean) passes through the direct checker
before printing. The [projection proof](../Panini/Whole/Lexical.lean)
establishes one history per recovered reading, in order. A representative
plural count of three works for every larger cardinality as well.

```sh
lake env lean --run tools/Noun.lean -- --trace rājñaḥ rājñe rājabhyām rājabhyaḥ rājñoḥ
```

### How much case ambiguity can survive?

Forget the lexical entry, number and gender. The remaining cases for
any spelling form a subset of one of the following five rows. All five
rows occur and none can be enlarged. The proof checks the overlapping
suffixes for arbitrary ordinary stems and all the words of the six
alternating nouns. See [the cover](../Panini/Whole/CaseSets.lean) and
[the classification](../Panini/Whole/Ambiguity.lean).

| Example | All case labels in the spelling model |
| --- | --- |
| *rājñaḥ* | nominative, accusative, ablative, genitive |
| *rājabhyām* | instrumental, dative, ablative |
| *rājñe* | nominative, accusative, dative, locative |
| *rājabhyaḥ* | nominative, dative, ablative |
| *rājñoḥ* | genitive, locative |

For example, the nominative reading of *rājñaḥ* requires the hypothetical
ordinary stem *rājña*. The three remaining readings come from *rājan*.
The table deliberately allows hypotheses that a dictionary might exclude.
Six readings for *rāmābhyām* and at most four cases for any word are
consistent because several readings can have the same case.

### Can the spelling reveal which rule applied?

Six of the 21 unordered pairs of different cases never coincide here.
[The distinction theorem](../Panini/Whole/Distinguish.lean) uses these
pairs to compare constructions whose choice of case is independent of
the lexical entry and number. Each side can use a different stem,
gender and count.

* In the [extent construction](../Panini/Whole/Extent.lean) the
  accusative and instrumental are disjoint. Given this construction, an
  observed word tells us whether the measured action attained its result
  in the reading of 2.3.5–6. The controls give *māsam* when the action
  merely stopped or a different action reached the result and *māsena*
  when the same action reached it. A gap in the supplied measure blocks
  both. The spelling alone cannot identify the construction in free text.
* For [2.3.33](../Panini/Whole/Means.lean) the candidate stem itself
  enters the rule. A property used as an unexpressed instrument can give
  *alpena*, *alpāt* or *alpād*. The substantive reading retains only
  *alpena* in the singular. In the dual the first reading allows two
  histories that both produce *alpābhyām*. Reading the lemma from the
  entry prevents the permission for *alpa* from carrying over to *phala*.

## Does the origin of a participle matter?

The same affix, *śatṛ*, can arise from a direct prescription or replace
*laṭ*. The [replacement proof](../Panini/Whole/SatChoice.lean) tests
the intended agreement, a possible addressee, and directed links to
other actions. A qualifying link or address can remove the alternative
of keeping the finite form. [Both sources](../Panini/Whole/SatObject.lean)
receive the designation *sat*. The source still matters later.

Try this comparison with the root *dviṣ* in the enemy reading. The
first input proposes direct attachment by 3.2.131. The second proposes
a participle replacing *laṭ* under first-case agreement with an addressee.
Both inputs identify a separate object with no earlier expression.

```sh
lake env lean --run tools/Noun.lean -- --participles --trace rājñaḥ rājānam
```

| Object at pause | Direct *śatṛ* | Replacing *laṭ* |
| --- | --- | --- |
| *rājñaḥ* | Accusative plural or genitive singular of *rājan* | Accusative plural of *rājan* |
| *rājānam* | Three accusative singular candidates | The same three candidates |

The second line includes the listed *rājan* and two hypothetical
ordinary analyses of *rājāna*, one per gender. Only the first line
is ambiguous in case. Each printed history passes the [replay
test](../Panini/Whole/SatReader.lean).

* With the head, role and prior expression evidence fixed, the
  [case proof](../Panini/Whole/DependentInverse.lean) allows distinct
  cases on the same spelling only for the optional object prohibition
  of 2.3.69. The [overlap proof](../Panini/Whole/AccGen.lean) gives
  the complete list of spellings in the noun model. They are *rājñaḥ*,
  *śunaḥ*, *yūnaḥ*, *ātmanaḥ*, *pathaḥ* and *mathaḥ*. In every pair
  the lexical entry agrees. The genitive is singular and the accusative
  is plural.
* The [upper bound](../Panini/Whole/SatBound.lean) on object histories
  for either admitted participial input is three. Exactly *rājānam*,
  *śvānam*, *yuvānam*, *ātmānam*, *panthānam* and *manthānam* attain it.
  These statements include all ordinary candidates of arbitrary length.

The underlying [case procedure](../Panini/Whole/Dependent.lean) starts
with a supplied technical analysis of a kṛt head. It checks the ordinary
genitive, priority among coarguments under the same predicate, independent
present and locus *kta* grants, the two prohibitions, and the *kṛtya*
alternative (2.3.65–71). If no genitive survives, the ordinary expression
and case tests supply the other case. This models only the stated
interactions. The reader checks the proposed source and inflects the
object. It does not generate the finished participle or infer its meaning
from an unannotated sentence.

## Can both dependents take the genitive?

Consider an agent and object that both depend on one kṛt head and have
no earlier expression. The [joint test](../Panini/Whole/Coarguments.lean)
consults the same list of dependent occurrences for each. Under the
readings used here, the ordinary priority rule 2.3.66 lets the object
keep its claim and blocks the agent. The independent present and locus
*kta* grants are outside that restriction. Exactly those two routes
permit the two genitives together. For *kṛtya* with both claims live,
the reading of 2.3.71 used here excludes both genitives.

The [place of eating example](../Panini/Whole/Meal.lean) checks a
past event, an independent eater, the intended food and a registered
place linked to at least one of them. The particular *kta* head denotes
that place. The [two dependent nouns](../Panini/Whole/MealDependents.lean)
are *devadatta* and *odana*. With all three singular the phrase is
*devadattasya odanasya bhuktam* before the word junctions. The joined
spelling is *devadattasyaudanasyabhuktam*.

* The [head derivation](../Panini/Whole/MealHead.lean) checks *bhuj*
  before *t*, including the inapplicability of the competing *ṣ*
  replacement. The result *bhukta* takes neuter nominative inflection.
* The [joined derivation](../Panini/Whole/MealPhrase.lean) checks both
  noun histories and the inflected head. It treats *m* before *o*
  differently from *m* before *bh*. The latter has two outputs.
* The [inverse](../Panini/Whole/MealInverse.lean) recovers each of the
  27 number triples from 36 distinct spellings. It cannot distinguish
  the two ways of establishing the place, or the exact plural counts.

This is a test of the locus reading with both dependents overt, a fixed
word order and an unaccented spelling convention. The earlier
[kṛt phrase examples](../Panini/Derivation/KrtRoles.lean) leave the
object implicit for the locus reading. The broader linguistic question
of which readings are acceptable in a text remains open.

## Reading a joined expression

The [first three constructions](../Panini/Whole/Phrases.lean) take a continuous IAST string.
The caller supplies no count, voice, or choice of construction.

| Construction | Readings | Joined spellings |
| --- | ---: | ---: |
| Cooking in either voice | 18 | 40 |
| Causative of cooking in either ending series | 54 | 120 |
| Place of eating with two overt dependents | 27 | 36 |
| Total | 99 | 196 |

The vocabularies and word order make the three families distinguishable
at the start of the string. Within each family the table has no repeated
spelling. Lean proves that these tables account for every output of the
corresponding derivations over raw inputs. It also constructs a compatible
input for every row. The [replay proof](../Panini/Whole/PhraseReplay.lean)
returns exactly one example for each admitted spelling and an empty list
for every other string.

```sh
lake env lean --run tools/Phrase.lean -- bālaḥphalaṃpacati devobālenaphalaṃpācayate devadattasyaudanasyabhuktam
lake env lean --run tools/Phrase.lean -- --check-all
```

The reader prints the nouns before their final junctions. For example,
*devas* and *bālena* give *devobālena* in the second example.
The replay uses three for a plural and a representative event for
each ending series. The exact number of participants, beneficiary
evidence and location links can vary. A string outside this small
language may be perfectly grammatical Sanskrit.

## Can the nouns be derived in either order?

For the three joined constructions above the shared inputs are already
fixed. These include who acted, which relations a finite ending expresses,
and which dependent claims compete at a common head. Give each noun two
steps. First select its case and number. Then inflect it up to the point
where the following word matters. The [transition system](../Panini/Whole/Stages.lean)
keeps a record of both steps. Each step on a noun sees its own state
and the fixed shared inputs. Only after all these steps do the word
junctions read the resulting forms.

For two nouns, finishing the first one before starting the second is
legal. So is selecting both before inflecting either one. Inflecting a
noun before its own case selection is impossible. Lean proves that
[all six orders](../Panini/Whole/Schedules.lean) for two nouns and
[all 90 orders](../Panini/Whole/ThreeStages.lean) for three preserve
the same records. Every legal [partial schedule](../Panini/Whole/Continuation.lean)
can finish at the records of the given reading. The total is always
four steps or six steps respectively.

| Construction | Spellings | Orders per spelling | Pairs |
| --- | ---: | ---: | ---: |
| Cooking | 40 | 6 | 240 |
| Causative | 120 | 90 | 10,800 |
| Place of eating | 36 | 6 | 216 |
| Total | 196 | | 11,256 |

The [inventory proof](../Panini/Whole/ReaderOrder.lean) counts a
spelling together with an order of noun steps. The order within a
step stays fixed. The [general interleaving theorem](../Panini/Whole/Interleave.lean)
works for independently ranked transition systems. It makes no claim
that competing grammatical rules on the same state commute.

## Is a continuous spelling a compound?

In *devadattasyaudanasyabhuktam* the word boundaries have affected
the sounds. Yet the two genitives remain separate words in the analysis.
The [structural replay](../Panini/Whole/MealStructure.lean) checks this
for all 36 spellings of the place construction. Each genitive meets
the general condition of 2.2.8. Since the head denotes the place of
eating, 2.2.13 blocks both proposed genitive compounds with that head.

The [general decision](../Panini/Whole/GenitiveJoin.lean) tests ten
local rules, 2.2.8–17, on the same pair of occurrences. The two special
uses in 17 follow the narrower examples of [B022](../Panini/Batch/B022.lean).
Neither the lexical exception in 9 nor the special use in 17 defeats
an independent restriction in 10–15 here. This priority convention
and the linguistic inputs still need independent review.

* [Two live claims](../Panini/Whole/GovernedJoin.lean) require a common
  predicate and matching labels. If the ordinary object wins under
  2.3.66, 2.2.14 prevents the compound. When the genitive comes
  independently from the three modeled present or three location
  readings of *kta*, 2.2.12 or 13 applies instead.
* [The participle reader](../Panini/Whole/SatStructure.lean) checks that
  a recovered genitive object of direct *śatṛ* stays separate by 2.2.11.
* For [derivatives in *aka*](../Panini/Whole/Aka.lean), the ordinary
  agent noun *lekhaka* blocks the compound. A livelihood reading
  requires it. The listed agent noun *pūjaka* allows both forms.
  The future veto removes the underlying genitive even in the
  livelihood example. Marking an agent of a different event has no
  effect on the competition.

These structural decisions concern only the genitive *tatpuruṣa* route. The next section follows three pairs beyond that plan. A plan with separate words retains the original
expression. An empty list means there was no eligible input to that
route. The adapter assumes an analyzed nominative head, its lexical
key, referent and meaning. Its unclassified formation slot is for
ordinary unlisted heads outside further restrictions. It cannot
classify arbitrary Sanskrit derivatives from their spelling.

## What does a lost ending hide?

Consider *caurasyaputraḥ*. The first word has the ending expected
of a singular genitive. That still leaves three readings in the
[small vocabulary](../Panini/Whole/PairStories.lean).

| Intended use | Structure | Treatment of the genitive |
| --- | --- | --- |
| Ordinary | Separate words | Pronounced |
| Insult | Separate words | Pronounced |
| Insult | Compound | Retained by the option in 6.3.22 |

Now read *cauraputraḥ*. The head is still singular. With no internal
ending, either use and **all three dependent numbers** give that same
spelling. These six analyses count grammatical inputs. They make no
claim about which combinations are plausible as family relationships.

The [input check](../Panini/Whole/Residual.lean) tests a directed
dependency under 2.3.50 for *caura* and *putra*. Two other pairs use
objects of agent nouns in *aka*. In this vocabulary *deva* and
*pūjaka* can remain separate or compound. For *odana* and *pācaka*,
the ordinary use keeps the words separate and the livelihood reading
requires a compound.

The [member order](../Panini/Whole/MemberOrder.lean) follows the
nominal citation of the genitive in 2.2.8. In a compound, 2.4.71
removes the internal nominative ending. The [retention test](../Panini/Whole/Retention.lean)
checks 6.3.21–24 before deleting the genitive. In the overlapping
case, each optional rule relaxes only its corresponding demand.
The kinship and learning exceptions have their own structural tests
outside this three-pair vocabulary.

The [generator](../Panini/Whole/PairRun.lean) rejects either zero
count. Every admitted plan finishes. It inflects the combined stem
after deletion. When the genitive is retained, it realizes the first
member before *p* and uses the ordinary masculine nominative endings
on the right. We assume these lexical readings, no further ordering
or gender exceptions, ordinary short-*a* inflection, and no additional
compound-specific changes. The three right-hand stems are supplied.

Lean proves an [exact criterion for overlap](../Panini/Whole/PairView.lean).
Two admitted readings share a spelling precisely if the lexical pair,
head number and visible dependent number agree. The last field is
empty for a deleted genitive. Sharing even one spelling implies
equality of the entire sets of spellings. The [inverse](../Panini/Whole/PairReader.lean)
returns zero, one, three or six readings for any string.

| Reader component | Grammatical readings | Spellings | Recorded paths |
| --- | ---: | ---: | ---: |
| Three earlier constructions | 99 | 196 | 196 |
| Three pairs with five uses | 81 | 54 | 111 |
| Combined | 180 | 250 | 307 |

The [combined reader](../Panini/Whole/Joined.lean) writes *ḥ* and
*ḫ* separately before *p*. Writing both as *ḥ* gives 45 spellings
for the three new pairs. Plural *ṃ* and *m* remain distinct.
Each path uses one representative count for a plural. The path
count describes the executable inventory, without counting every
possible raw count or every ordering of the noun steps.

```sh
lake env lean --run tools/Phrase.lean -- caurasyaputraḥ cauraputraḥ devayoḫpūjakaḥ
```

## Which words belong together?

Consider three entries in this order, *rājan* (king), *puruṣa* (man)
and *gṛha* (house). Suppose the man is connected to the house. Is the
king connected to the man, or directly to the house? These questions
describe two possible inputs to the [structural test](../Panini/Whole/NestedExample.lean).
No conventional status is claimed for the resulting compounds.

```text
((rājan puruṣa) gṛha)
(rājan (puruṣa gṛha))
```

The [input](../Panini/Whole/Nested.lean) supplies a nonempty sequence
of nominal entries with unique occurrence IDs, keys, lexical senses,
semantic units, referents and numbers. It also supplies directed case
demands and candidate meanings for spans. The parser considers ordinary
genitive compounds in the given order, with the head on the right.
The lexical key at a node identifies its head. Other compound classes,
special orders, retained endings and sound changes are outside this
structural result.

At **every** internal node the two supports must agree on their unit.
The dependent must express a connection to that particular head
under 2.3.50. The genitive route must be available. A single reading
of this span must preserve exactly its lexical facts and connection
facts under the interpretation of 2.1.1. A reading of the whole cannot
supply a missing reading for one of its parts. No sentence-level
relation is asserted between roots left separate.

* The [exhaustive parser](../Panini/Whole/Grouping.lean) returns all and
  only the licensed segmentations and binary groupings, without repeats.
  For **n** entries and **r** final groups a path takes **2n + 1 − r**
  moves, counting the final close. Every prefix can finish. There may
  be many paths. This bound applies to one path.
* With distinct IDs and a fixed word order, [two different single
  compounds](../Panini/Whole/Arcs.lean) each have a connection missing
  from the other. A unique eligible governor per word gives at most
  one complete grouping. The [number of complete groupings](../Panini/Whole/Meanings.lean)
  is bounded by the number of interpretations supplied for that whole
  span. The three-word example attains the bound with two.
* [Reconstruction](../Panini/Whole/FastGrouping.lean) starts from each
  proposed meaning and tests the resulting tree. It finds exactly the
  same single compounds as exhaustive search. The [cost proof](../Panini/Whole/Probes.lean)
  gives at most **2(n − 1)** governor probes per supplied meaning for
  reconstruction. A probe scans facts. Checking the resulting tree and
  removing duplicates take additional work.

```sh
lake env lean --run tools/Grouping.lean
```

## Can the ending settle the grouping?

In one [controlled example](../Panini/Whole/CompoundDemo.lean), *deva*
and *loka* can form a unit before joining *gaja*, or *deva* can attach
to the unit *loka gaja*. Both give *devalokagajaḥ* in the nominative
singular. In *devalokagajābhyām* there are six readings. Each grouping
allows the instrumental, dative and ablative dual. These are test inputs
with supplied meanings. Attestation remains a separate question.

The [21-cell comparison](../Panini/Whole/CompoundCells.lean) checks an
independent list of expected endings against the spelling, grouping,
case and number generated in every cell. It gives **44 distinct rows**
across **17 spellings**, with a proved maximum of six rows per spelling.
There are two extra rows because either grouping allows both *-āt* and
*-ād* at an ablative singular pause. This test has its own vocabulary
and does not enter the 250-spelling phrase inventory.

The [general result](../Panini/Whole/Bracketings.lean) holds for any
length in this domain. Fix the lexical entries, context, external use
and count. If a spelling and its final inflection history work with one
complete grouping, **exactly all licensed complete groupings** work with
that same history. Computing the final inflection once returns the same
ordered list of answers as inflecting each tree separately. The
[number of paths](../Panini/Whole/Multiplicity.lean) for an eligible
input is the number of full groupings, doubled in the singular ablative.

* [Stem construction](../Panini/Whole/CompoundText.lean) tests the SLP1
  spelling against the IAST entry, checks each internal join and deletes
  the two internal endings. Ordinary right-headed masculine and neuter
  short-*a* stems have unchanged boundaries here. We restrict the initial
  consonants and exclude *r*, *ṣ*, *ṛ* and *ṝ*. Special word formation,
  retained endings, accent and changes of gender are outside this domain.
* The [outer case](../Panini/Whole/OuterCase.lean) uses the role and
  expression marks of the final referent, or a residual relation to a
  governor outside the tree. The [derivation](../Panini/Whole/CompoundUse.lean)
  also checks the raw count against the number supplied for the head.
  Lean proves that every eligible input finishes and that each path
  is licensed. A proposed path can be replayed directly.

Run the grouping command above to see both kinds of ambiguity.

## What if the word boundaries are missing?

The [inverse](../Panini/Whole/Unpack.lean) takes the unbroken
spelling and three resources. These are a bank of possible entries
with occurrence IDs, the context of dependencies and span meanings,
and a list of external uses. The entries need not be in word order.
The input does not identify the intended entries, their boundaries,
the grouping, the gender, the outer case or the number.

First find candidate noun stems by the earlier inverse. For each
ordinary stem, [compute the possible splits](../Panini/Whole/Chart.lean)
once per suffix, including the empty suffix. Each split consumes at
least two characters per entry. Lean proves that this table agrees
with the [recursive search](../Panini/Whole/Segment.lean) and that
the final answers correspond in both directions to completed compound
derivations for **every compatible raw count**. The search removes
duplicate answers. Its output size can still be large.

### How much number information was lost?

Fix one reading, keeping its tree, lexical identities, external use,
case and head number. For each nonfinal entry count how many of its
singular, dual and plural variants the bank accepts. **Multiply these
counts** to get the [exact number of returned readings](../Panini/Whole/Pool.lean)
in this class. When every choice is supported the count is
**3ⁿ⁻¹** for *n* entries. The [proof](../Panini/Whole/HiddenNumber.lean)
uses the fact that these dependent numbers are absent from the lexical
and connection facts in this interpretation. A richer representation
of meaning could distinguish them.

For *devalokagajābhyām*, [three test vocabularies](../Panini/Whole/DemoBank.lean)
give the following results. Each also has the supporting meanings.

| Supplied analyses | Number of readings | Calculation |
| --- | ---: | --- |
| Two internal entries fixed as singular | 6 | 3 cases × 2 trees |
| Allow all numbers on both entries | 54 | 3 cases × 2 trees × 9 assignments |
| Also allow *devaloka* and *lokagaja* as single entries | 72 | 54 plus 3 cases × 2 further trees × 3 assignments |

These are annotated derivations of a test spelling. They need not
represent distinct real-world meanings. Lean checks all three complete
answer lists for this spelling. The executable also compares the 968
rows returned across the three vocabularies on the 17 test spellings
against separately specified combinations, with five rejection tests
per vocabulary. The multiplier displayed below counts hidden choices.

```sh
lake env lean --run tools/Grouping.lean -- --analyze devalokagajābhyām devalokagajaḥ
```

## Three tests for four case rules

Consider the object of *div* in a transaction. The [reference
interpretation](../Panini/Whole/Stake.lean) assumes the analysis of
the verb, the role, the prefix list, the text register and records of
prior expression. The default accusative is 2.3.2. For an unexpressed
object in the indicated senses of *div*, 2.3.58 prescribes the genitive.
A preverb opens both cases under 2.3.59. Without a preverb, the
Brāhmaṇa condition in 2.3.60 requires the accusative. The example
uses *dhana* in the singular. Spelling follows the ordinary unaccented
noun models throughout. This experiment concerns case selection.
The test phrases have no claim to attestation or Vedic phonology.

| Verb analysis | Expected noun forms | One test |
| --- | --- | --- |
| Ordinary, unprefixed | *dhanasya* | Reject *dhanam* |
| With *prati* | *dhanam*, *dhanasya* | Accept *dhanam* |
| Brāhmaṇa, unprefixed | *dhanam* | Reject *dhanasya* |

Now give the four rules arbitrary nonnegative integer scores.
[Score each applicable rule](../Panini/Whole/CaseContest.lean) across
its whole set of case choices. Keep every case proposed by a rule
tied for highest score. No other rules enter this competition.

* [All three tests pass](../Panini/Whole/ThreeTests.lean) exactly when
  the two systems agree on **every final spelling** in the model.
  Under these conditions even the complete noun histories agree.
  Any supported noun at any fixed positive count works in place of
  this example. Use a form from each of its two cases.
* [No two fixed verbal contexts suffice](../Panini/Whole/TooFew.lean).
  For any two, Lean constructs a wrong scoring that agrees throughout
  both, even if one can inspect all noun histories at all counts.
  The observer has no access to the scores or the internal ties.
* [The exact requirements](../Panini/Whole/StakeContest.lean) are
  **2.3.2 < 2.3.58 < 2.3.60** and **2.3.58 ≤ 2.3.59**, comparing
  scores. The order of 2.3.59 and 2.3.60 is unconstrained.
  [Checking only expected forms](../Panini/Whole/ScoreErrors.lean)
  lets an all-tied system pass even though it produces extra forms.
  Scores 0, 1, 0, 2 in numerical rule order admit no extra forms but
  lose the prefixed accusative.
* The proof uses [separation at a fixed count](../Panini/Whole/StakeWord.lean).
  If counts may vary, genitive and accusative coincide precisely on
  the six alternating entries at their common singular genitive and
  plural accusative spellings. This matters when the data omit number.

Run the examples or enter four scores in numerical rule order.
The automated check compares 256 assignments with the proved conditions.
The theorem has no upper bound on scores.

```sh
lake env lean --run tools/Div.lean
lake env lean --run tools/Div.lean -- 0 2 4 3
```

## When can a citation change the result?

For 2.3.62 and 2.3.63 the [local interpretation](../Panini/Certified/UsageConditions.lean)
compares forms actually supplied for a construction. For example,
its test data give both *ghṛtena yajate* and *ghṛtasya yajate*.
With only the second witness left in this collection, only *ghṛtasya*
survives. An empty result indicates a lack of matching evidence in
the supplied collection.

The [new derivation](../Panini/Whole/CitedRun.lean) uses the same
argument and its previous means of expression for the ordinary
recipient or instrument test and for the genitive comparison.
The [three candidate rows](../Panini/Whole/Citation.lean) are computed
from one ordinary masculine or neuter short-*a* noun, at the same
number. A check relates the SLP1 citation strings to the complete
IAST derivations, including retroflexion and final visarga.

* [Adding one witness](../Panini/Whole/NewCitation.lean) adds a spelling
  exactly when its key, surrounding text and case form all match an
  eligible, previously unwitnessed reading. Repeating an existing record
  preserves the full list of histories. At most two forms are returned
  for one input, with no repeats.
* For this fixed entry and argument analysis, a [recognized spelling](../Panini/Whole/CitedRead.lean)
  identifies a single case and grammatical number even without a raw
  count. In a [synthetic control](../Panini/Whole/CitationControls.lean)
  *devābhyām* is dative dual with the recipient role and instrumental
  dual with the instrument role. The word alone cannot decide the role.

The record includes the lexical and textual key, normalized SLP1 context
and independent witnesses. The comparison assumes isolated spellings
with external junctions undone. These proofs do not establish the
authenticity of a witness, completeness of a recension, accent or
a general Vedic inflection system.

## A command and its object

[Directive](../Panini/Whole/Directive.lean) takes one addressee, linked
to a spoken or understood second-person pronoun. The command branch
of 3.3.162 coexists with the liṅ choice of 3.3.161. The substitution
of hi for sip can change the effective markers before the ending
changes again. [MarkerEffect](../Panini/Whole/MarkerEffect.lean) proves
exactly when the metrical option affects the available slots.
For the supplied śṛṇu stage in the metrical setting, testing substitution
first gives dhi. Testing loss first gives deletion or retention.
The comparison concerns this slot, before any later stem operations.

[Oblation](../Panini/Whole/Oblation.lean) links the principal actor and
a foremost object to a single event. In this interpretation of 2.3.61,
the edible object takes the genitive if a deity receives it in this event
and *prasthita* does not modify the object. Otherwise the ordinary
accusative applies. Prior expression of this object excludes both rows.
The [isolated words](../Panini/Whole/CommandPair.lean) allow the full
noun inventory. The [continuous command](../Panini/Whole/Command.lean)
uses the neuter short-a paradigm with brūhi, anubrūhi or preṣya.
For example the same example stem gives ghṛtasyapreṣya for the offering
and ghṛtaṃpreṣya or ghṛtampreṣya on the ordinary reading. The tests
also distinguish protected dual e before a from plural i, where both
the glide and the optional hiatus are present.

The [reader](../Panini/Whole/CommandRead.lean) can start from an unbroken
spelling. Across two cases, three numbers and three verbs there are 18
analyses for a given stem and 24 distinct ending strings after the stem
scan. Pooling both scan results gives 33 possible endings with the verb
attached. Lean proves that none is a proper suffix of another and no
ending names two analyses. The reader therefore recovers a unique stem,
case, number and verb on accepted text. [Witnesses](../Panini/Whole/CommandSamples.lean)
build a generating context for every accepted reading. Plural counts,
participant identities and the actual ritual setting remain unknown.

These are unaccented model forms. The lexical and event facts, preverbs,
active series and current stems brū and iṣya are supplied. The proofs
do not derive those stems, decide every possible imperative replacement,
or establish that the constructed utterances occur in a text. The
[replay check](../Panini/Whole/CommandReplay.lean) compares the same
noun history and the same command before and after the boundary.

## Relations, repetitions and two different counts

The [eight relational rules](../Panini/Whole/Relational.lean) take
the underlying participant and the intended relation separately.
They apply only to open, unincorporated occurrences. Direct construal
uses the role case, subject to the transactional div rules. Failure
of a specific relational rule leaves any separate dependency under
2.3.50 undecided. [ReasonPair](../Panini/Whole/ReasonPair.lean)
classifies the only possible double trigger in the input type. It
requires a day or īś root with the pain sense and a state or event
as agent. The two reasons still produce just one case row. Lexical
evidence for such a combination has not been established.

[RoleReading](../Panini/Whole/RoleReading.lean) checks which of these
differences survive inflection, even with unknown noun entries.
A genitive and instrumental cannot coincide in this vocabulary.
A genitive and accusative coincide only at the six earlier crossings
of a singular and a plural. A genitive and locative can coincide
exactly in the dual, with the same stem. The converse includes both
ordinary genders and all six alternating entries.

[Repetition](../Panini/Whole/Repetition.lean) counts occurrence tokens.
A repeated agent and action with equal timestamps still gives two
tokens. For bahu, two linear scans of the times suffice to decide
the same proximity condition as the pairwise check. The [affix
history](../Panini/Whole/CountAdverb.lean) identifies the outer
issuer before deletion of a following sup. The [time case](../Panini/Whole/TimeCase.lean)
requires an overt modifier linked to the predicate when licensing
the special genitive. Two policies for sakṛt give different outputs
only for a linked, spoken singleton on a relational time reading,
provided the other checks pass. The proof leaves that choice open.

[TimeReader](../Panini/Whole/TimeReader.lean) handles an ordinary
masculine short-a time noun followed by dviḥ, triḥ or pañcakṛtvaḥ.
It tests the marked affix, the noun before pause, the contact between
them and the final spelling. The experiment fixes this word order and
uses unaccented forms. A recognized spelling determines the stem,
the number of occurrences and the grammatical number of time units.
The only ambiguity is between genitive and locative for a dual noun.
For example māsayordviḥ has both readings. A plural need not disclose
the exact count. The actor and the times are input data.

Run the two readers with precomposed IAST, for example

```sh
lake env lean --run tools/Expressions.lean -- māsayordviḥ ghṛtasyapreṣya
```

The four-stem regression test compares 94 readings across 86 spellings
and six rejected controls. Its examples are constructed checks on the
stated interpretations. They are not a corpus evaluation.

## Extent and interval between participants

The [extent scan](../Panini/Whole/ExtentScan.lean) accepts evidence
in half-open segments of discrete time or distance. Evidence must
cover every unit of a nonempty range for the same subject. Sorting
the segments and scanning for the first uncovered unit gives the
[same ordered histories](../Panini/Whole/ExtentWords.lean) as listing
every unit, even with overlaps and gaps. Attainment requires evidence
both of ending and of success for that action. A [test](../Panini/Whole/IntervalSamples.lean)
spans a trillion units and leaves a gap at unit 20 for one subject
despite coverage there by another.

For 2.3.7 the [interval](../Panini/Whole/Interval.lean) instead needs
two distinct role occurrences. A role occurrence identifies the event,
the participant and the role. Different roles of one participant at one
event require explicit evidence that both hold together. Event and
participant identity and the measuring relation are supplied. No
chronology or length is inferred. The output is three separately
inflected words arranged as endpoint, measure, endpoint.

For the same available noun, count and axis, an admitted interval
and an admitted extent [share a spelling](../Panini/Whole/IntervalContrast.lean)
exactly when the count is two, the action attained its result and
the interval uses the ablative. The extent then takes the instrumental.
For example, both can give *māsābhyām*. When the two events are
distinct, both causees allow either role under 1.4.53 and neither
role is already expressed, [eight combinations](../Panini/Whole/CauseInterval.lean)
of the two roles and the intervening case can be recovered from the
three forms. The example with two months gives eight distinct triples.
With a singular measure it gives twelve spellings for the same eight
combinations.

## Particle meanings and the case of a dependent

[Individual prescriptions](../Panini/Whole/Particles.lean) 1.4.84–98
are checked against the heading 1.4.83. The input gives a particle,
a sense analysis and the orientation of its link to a noun. The
[case procedure](../Panini/Whole/ParticleCase.lean) first checks this
designation and the presence of an external nominal. It applies the
exceptions 2.3.9–11 before the accusative in 2.3.8. The case on the
base side agrees with the earlier predictions in B017. When the other
side is also supplied as a dependent, it gets the locative in
independent lordship, the default accusative in excess and exchange.
This treatment of the two sides needs independent review. No later
replacement of the ablative by *tasi* is included.

Each edge in the [graph of possibilities](../Panini/Whole/ParticlePriority.lean)
is an alternative analysis. Consider one *pari* interpreted either
as exclusion or as marking a landmark. At an input *vṛkṣa* in the
singular, exclusion gives *vṛkṣāt* or *vṛkṣād*. The landmark reading
adds *vṛkṣam*. Merging the two analyses before resolving priority
would lose that last word. For any available entry and positive
count, [a spelling is lost](../Panini/Whole/ParticleWords.lean) exactly
when the target has both a default and an exceptional reading. An edge
to another noun cannot create that conflict.

The [comparison lemma](../Panini/Whole/Observation.lean) works across
any two case procedures at the same entry and grammatical number.
One language of isolated forms is included in the other exactly
when each allowed case has a counterpart with the same inflected
forms. This compares sets of spellings. Multiple histories for one
spelling can still differ.

## From words around a verb to the preverb test

[PrefixStack](../Panini/Whole/PrefixStack.lean) takes normalized
lexical keys, references, disambiguated senses and lists of linked
action IDs. The scope here is one verb with prādi expressions.
Other sources of gati are excluded. The words outside that inventory
act as interruptions. The model reads the kṛñ condition on authority
*adhi* as requiring a position before kṛñ and a link to that very
action. The root identity and direction override the contextual flag
inside the supplied authority sense. This interpretation needs review.

[StackOrder](../Panini/Whole/StackOrder.lean) checks 1.4.80–82 from
each verbal particle to its own root, using the actual order of all
intervening designations. For the placement test only, each word is
represented by a bit indicating a verbal designation. Reading out from
the verb, the ordinary register permits a single initial run of verbal
particles on the left and none on the right. Vedic placement permits
either direction and arbitrary interveners.

On a side with *n* tokens and *k* optional designations, the
[verified count](../Panini/Whole/StackCount.lean) in the Vedic register
is 2^k. For ordinary placement the maximum on the left is *n* + 1,
attained exactly when every position is optional. A bound on the right
is one. The [index](../Panini/Whole/StackIndex.lean) retrieves any
classification by its zero-based position without enumerating the
other readings. The following command uses a synthetic string of
optional occurrences as a stress test. It measures permitted patterns
of designations, without claiming that the sentence is meaningful.

```sh
lake env lean --run tools/Orders.lean -- 80 1208925819614629174706174
```

In [DivSpan](../Panini/Whole/DivSpan.lean), the words surrounding
*div* arrive in reading order. The program derives its preverbs and
checks the position of every one. It treats both mantra and Brāhmaṇa
as Vedic for placement. It then computes the ordinary unaccented
noun in isolation. The [priority tests](../Panini/Whole/DivTests.lean)
use the same word *prati* in all three contexts. With the ordinary
trade reading, *prati* as a landmark marker gives only *dhanasya*.
As a verbal prefix it allows both *dhanam* and *dhanasya*. In the
Brāhmaṇa test with the landmark marker only *dhanam* remains.
The same three spelling questions suffice to certify the score
inequalities for every scene. No two fixed scenes suffice, even
with all noun histories. This is specific to the four-rule contest.
The [examples](../Panini/Whole/ParticleSamples.lean) also check
interruption, following a verb and a mismatched action ID.

## Gati without prefix status

The [larger placement model](../Panini/Whole/GatiSpan.lean) handles
the two sides of one root. A verbal prefix is also a *gati* here.
A *gati* can keep a stack of verbal particles together without being
a prefix itself. Each position gets one of five sets of labels. The
model distinguishes no label, nipāta alone, nipāta with gati, both
with upasarga, and nipāta with karmapravacanīya.

Inputs give the analyzed occurrence, dependencies, semantic readings,
membership evidence for open lexical classes, inflectional status,
affix history and change of state. The following words are computed
in the actual input order. An imitation followed by *iti* illustrates
why checking order after reversing the left side would be wrong.
One [input record](../Panini/Whole/GatiSite.lean) supplies all
applicable tests. An actual cvi in the history excludes 1.4.74.
The special preservation of *m* on the gati branch is a decision
about the cited form. It does not generate an entire inflection.
The rule for withholding *tiras* replaces its ordinary prescription.
Declining one optional rule cannot remove an independent requirement.
Every positive result carries evidence for [1.4.56](../Panini/Whole/GatiNames.lean)
on the same token. This treatment of competing sources is an explicit
interpretation. Expert checking of these interactions remains open.

The admissible lengths before the root in ordinary usage form an
[integer interval](../Panini/Whole/GatiBounds.lean). Its endpoints
come from the farthest required verbal particle and the nearest
required interruption. Every length corresponds to exactly one
sequence of labels for the given input. A rejected side always has
a [witness](../Panini/Whole/GatiErrors.lean), either a required
particle after the verb or a pair of positions with a compulsory
interruption nearer the verb. Positions count from zero outwards.
In the [Vedic placement test](../Panini/Whole/GatiVedic.lean), *k*
locally ambiguous positions give exactly 2^k label sequences.
Ambiguity requires kṛñ in this fragment.

The [extended div derivation](../Panini/Whole/GatiDiv.lean) separates
the placement role of gati from the preverb test for the case of the
object. In a [constructed trade example](../Panini/Whole/GatiSamples.lean)
*puras* alone gives only *dhanasya*. With preverb *prati* before it,
both *dhanam* and *dhanasya* are possible. Changing *puras* to its
inflected homonym or linking it to another event blocks that ordinary
placement. These are controlled tests of an object form. The verb
itself, lexical plausibility of the combination, accent and phonological
contact across the full utterance have not been verified.

## Calling someone by name

Compare *rāma*, *rāmau* and *rāmāḥ* at pause. These are addresses
to one, two and at least three people. The [word derivation](../Panini/Whole/AddressWord.lean)
starts from an act of calling the same referent, a positive count and
a masculine short-*a* stem with a matching SLP1 base. The singular
loses the marker of *su* and then the remaining *s*. In each number
the [initial high pitch](../Panini/Whole/AddressAccent.lean) belongs
to the first vowel. The dual *au* contributes one vowel.

The [inverse proof](../Panini/Whole/AddressReader.lean) recovers the
stem spelling and grammatical number from any generated spelling. Run
`lake env lean --run tools/Address.lean -- rāma rāmau rāmāḥ maitra`
to see every formal SLP1 reading with sentence-initial pitch. The
transliteration relation also allows *ai* to split into *a* and *i*.
The two scans of *maitra* differ in length. This is a limitation of
reading a spelling without a lexicon, morphological segmentation or
phonotactic constraints. It says nothing about which scans are attested.

For [sentence accent](../Panini/Whole/AddressSentence.lean) the input
supplies earlier words in the same sentence, metrical boundaries,
referents, descriptive restrictions and near or intermediate distance.
Read from nearest to farthest. Under 8.1.72 an internal vocative usually
does not count for the later word. Under 8.1.73 a general address to
the same referent counts just before a more specific one. Under 8.1.74
a plural general address can do either. We test adjacency after ignoring
transparent words. The earlier words remain in the utterance. This
order of evaluation for longer sequences needs independent review.

There are [at most n + 1 histories](../Panini/Whole/AddressPaths.lean)
for n earlier words. Equality holds exactly when each earlier word is
an internal plural address with the required general description and
referent. Once a word counts, a farther internal address can no longer
be adjacent. The effective list therefore consists of all the fixed
words, possibly preceded by one restored address. Its identity cannot
affect these two pitch tests. Lean proves that checking just these
[two shapes](../Panini/Whole/AddressQuick.lean) gives every attainable
spelling and pitch, ignoring order and multiplicity.

[Two different pitches](../Panini/Whole/AddressDifference.lean) require
both shapes, an internal target and either of the following conditions.

* The fixed list is empty. Restoring an address makes the target
  noninitial and lowers it under 8.1.19.
* The call is at intermediate distance and exactly one of the first
  two fixed positions holds the particle *ām*. Restoring an address
  changes which word has one intervening word before the target.
  The exception under 8.1.55 applies on exactly one reading.

[Constructed controls](../Panini/Whole/AddressSamples.lean) include
a change of referent, equally specific addresses, a metrical opening
and two histories with the same pitch. The command with `--check-all`
compares the two methods on 2,400 contexts and checks a synthetic
200-word case. These checks exclude distant calls with pluta, the
independent derivations of the prior words, connected phonetics and
any other competing accent grounds.

## Calling from a distance

A [second derivation](../Panini/Whole/PlutaCall.lean) continues every
earlier accent history of an ordinary sentence-final address that needs
extra effort to be heard. The intermediate-distance exception is
[inactive](../Panini/Whole/PlutaHail.lean) here. The request supplies
zero or one separate address particle *he* or *hai*, its pitch and its
location among the earlier words. A second particle or unmarked
occurrence of either reserved key is outside the domain.

* With a particle the pluta (a vowel held for three morae) goes there.
  The name keeps its sentence accent.
* With no particle the default is a high pluta on the last vowel of
  the name. The eastern reading permits that position, any eligible
  earlier heavy vowel, or the unchanged word. It excludes nonfinal
  short vocalic *ṛ* and *ḷ*, even before a consonant cluster.

The [scan](../Panini/Whole/PlutaReading.lean) takes a pitch for each
vowel and records the remaining phones after that vowel. It reads
the number of consonants before the next vowel from those phones.
The [weight proof](../Panini/Whole/PlutaWeight.lean) checks the
quantity, whether there is a cluster and whether the vowel counts as
heavy. For example *devadatta* has eligible *e*, the *a* before *tt*
and the last *a*. Counting IAST letters would mistake *kh* for two
consonants even when it represents an aspirated stop.

Lean checks [every alternative](../Panini/Whole/PlutaChoices.lean).
With k eligible positions the eastern rule at an eligible name gives
exactly k + 1 distinct vowel sequences for one input contour. At most
one vowel is prolonged across both words. The [timing proof](../Panini/Whole/PlutaDuration.lean)
checks three morae, including the 1+2 internal timing for *ai* and *au*.
The separate split under 8.2.107 is blocked in distant address, so its
dependent glide cannot arise under 8.2.108.

**When do different histories sound alike?** Compare two results of
one fixed request. They have the same spelling, vowel lengths and
pitches [if and only if](../Panini/Whole/PlutaAudible.lean) their
prolonged positions match and either their prior pitches agree or the
first vowel of the name is prolonged. Only the first pitch can differ
beforehand, and prolonging that vowel gives it high pitch on both paths.

Run `lake env lean --run tools/Address.lean -- --far`. The constructed
example of *brāhmaṇāḥ* before the more specific *vaiyākaraṇāḥ*
gives two possible incoming contours. Each admits four choices.
Lengthening *ai* first gives the same result on both paths. The
[eight histories have seven distinct outputs](../Panini/Whole/PlutaSamples.lean).
An additional 342 checks compare the input and output histories.
This model compares the ordered vowels and the unaccented spelling.
It does not model detailed acoustic realization, Vedic recitation,
other reasons to prolong a vowel or arbitrary interactions across
sentence boundaries. The choice of readings and the constructed
examples still require independent linguistic review.

## What carries over from the three headings in 8.1?

The [scope interpreter](../Panini/Whole/Headings.lean) applies 8.1.16,
17 and 18 in order, preserving the received list of requirements.
Rules 19–68 inherit the preceding-word condition, whole-expression
low pitch and the two metrical exclusions. Rules 69–74 retain the
pitch instructions and exclusions without the preceding-word condition.
The condition on a pada continues through 8.3.54. Individual recipients
determine how these requirements are used. We check the position and
pitch tests at 19 and 28 against the local rules. Before a nonvocative
the [earlier address analysis](../Panini/Whole/AddressShape.lean) has
one effective context, obtained by ignoring internal vocatives.

## Two analyses of the personal pronouns

The [local reading of 7.2.90](../Panini/Certified/PronounChanges.lean)
deletes *d* from *ad*. The [earlier paradigm](../Panini/Batch/B169.lean)
deletes the whole *ad*. Compare the dative plural of *asmad*. One
derivation joins *asma* with *bhyam*. The other joins *asm* with
*abhyam*. Both give *asmabhyam*. That agreement depends on how each
analysis treats the ending.

[Lean checks the comparison](../Panini/Whole/PersonalComparison.lean)
for *asmad* and *yuṣmad*, seven cases and three numbers. The two
register settings differ only in the use of 7.2.88 for nominative
duals. For each of the 42 cells in each setting we retain the original
case and number, verify the [suffix edit](../Panini/Whole/PersonalEnding.lean)
and independently check the changes [through m](../Panini/Whole/PersonalFront.lean)
and [at final d](../Panini/Whole/PersonalBack.lean) on the original
pronoun. Writing those two disjoint edits back in either order gives
the same pieces.

| Comparison | Ordinary | Vedic setting |
|---|---:|---:|
| Cells where the residual deletion applies | 16 | 18 |
| Different stems before attaching the ending | 6 | 6 |
| Different suffix strings | 4 | 4 |
| Different joined strings before final cluster reduction | 2 | 2 |
| Different final spellings | 0 | 0 |

The stems differ only in the dative, ablative and genitive plurals.
For those stems Lean characterizes **any** pair of suffix strings
giving the same joined letters. The suffix on the *ad* deletion
side must equal the one on the *d* deletion side if the latter
begins with *a* or *ā*. Otherwise it must have an extra initial *a*.
At most two strings on the *d* side fit a given string on the other
side. This is an equality test under the restricted joining function.
It confers no grammatical license on an arbitrary string.

The accusative plural has a separate difference. Replacing only the
first sound of the remaining *as* produces *ns*. The [final cluster
rule](../Panini/Whole/PersonalReplay.lean) removes *s* in those two
forms. The earlier paradigm already uses *n*. We use its limited
boundary contractions and final *s* to *ḥ* convention in both routes.
Agreement across the grid cannot settle the historical interpretation
of 7.2.90. Lexical insertions, compounds, special number readings,
general sandhi and independent validation of the contact rules remain
outside this comparison.

The [full-form reader](../Panini/Whole/PersonalReader.lean) recovers
person and number uniquely at pause. Only duals can have several cases.
Instrumental, dative and ablative coincide, as do genitive and locative.
In the ordinary setting nominative and accusative duals also coincide.
The resulting grids have 34 and 36 spellings respectively.

Run `lake env lean --run tools/Personal.lean` to see the differing
stems and endings. Add `-- --vedic` to change the nominative dual or
`-- yuvābhyām tava` to read spellings. The `--check-all` test compares
3,528 ordered pairs within the two grids.

## Which pronoun can an earlier word change?

A [sentence derivation](../Panini/Whole/CliticSentence.lean) starts
with a personal pronoun in ordinary usage. It checks the full form,
then applies 8.1.20–26 to the effective left context. The original
suffix is overt. If the full form survives, final cluster reduction
applies. The outputs precede external sandhi, so *vas*, *nas* and
full forms with final *s* retain that sound.

The short forms are available only in the accusative, dative and
genitive after a word that counts and outside both metrical openings.
The [two prohibitions](../Panini/Whole/CliticContext.lean) distinguish
a direct link to *ca*, *vā*, *ha*, *aha* or *eva* from a direct or
mediated link to an expression of nonvisual cognition. Either block
forces the full form. Otherwise the short form is required, with
the full form also available immediately after a noninitial nominative
outside anaphoric repetition. This follows the first supplement for
8.1.26 used in the local interpretation.

The [word-pitch check](../Panini/Whole/CliticPitch.lean) derives the
initial high of full *tava*, *mama*, *tubhyam* and *mahyam* under
6.1.211–212. For other full forms the input supplies a pitch per vowel.
Each substitute has one low vowel, including *nau*. The spelling reader
quantifies over compatible input pitches. Treating a synthetic contour
as a test input does not establish an independently valid accent.

| Fixed context | Cell and form choices | Spellings | One cell | Two cells | Three cells |
|---|---:|---:|---:|---:|---:|
| Full forms only | 42 | 34 | 28 | 4 | 2 |
| Mandatory shortening where eligible | 42 | 30 | 22 | 4 | 4 |
| Optional shortening where eligible | 60 | 42 | 30 | 6 | 6 |

[Lean checks the counts](../Panini/Whole/CliticCounts.lean). Each of
the last three columns counts spellings with that many analyses within
this 42-cell grid. The reader identifies the speaker or hearer and
number in a short form. A singular distinguishes accusative from
the other two cases. The dual and plural merge all three. Try
`lake env lean --run tools/Clitics.lean -- vām yuvām yuvābhyām te`.

### What can a destination pronoun tell us about case?

Take a bodily motion with the hearers as its object and destination.
Our [constructed dual example](../Panini/Whole/CliticSamples.lean)
allows accusative *yuvām* and dative *yuvābhyām* in initial position.
With mandatory shortening both give *vām*. With optional shortening
there are three spellings. Each history retains its case.

[The comparison theorem](../Panini/Whole/CliticLanguage.lean) considers
two ordinary object analyses with the same person, positive count,
sentence context and compatible input contours for both cases. They
can license the accusative, the dative, or both. The sets of all
spelling and pitch outputs agree exactly when the permissions agree
or shortening is mandatory in the dual or plural. One shared spelling
alone is weaker. This statement concerns the target pronoun only.
The event analysis, identity of the object, path list and purpose links
are inputs. A comparison of whole utterances would require generating
the other words and checking that these analyses can co-occur with them.

## When does the scope of an accent exception matter?

The [finite word procedure](../Panini/Whole/TinSentence.lean) takes a
parsed sentence with one marked verb. It computes the effective earlier
words under 8.1.72–74. Rule 8.1.28 proposes lowering the whole verb
after a nonfinite word outside a metrical opening. The
[decision](../Panini/Whole/TinResolve.lean) combines 35 modifiers in
8.1.29–34, 36–45, 47–54 and 56–66. A mandatory protection keeps the
pitch. In its absence an optional protection allows both decisions.
Without any protection the default stands. We retain both histories
when the incoming contour is already low.

* [The occurrence reading](../Panini/Whole/TinPriority.lean) compares
  8.1.37–38 to 36 at each linked comparison and 54 to 30 at each
  particle. Rule 53 qualifies 52 for the entire command. Lean checks
  that each exception entails the applicability of its parent.
* In Vedic mode following links receive their own decision at 56.
  Earlier protections use the preceding context. The absence test at
  45 still considers every overt link. Rules 57–66 see both sides.
* [The comparison policy](../Panini/Whole/TinVeto.lean) cancels a
  parent rule everywhere if an exception applies at one occurrence.
  The two policies give different sets of contours exactly when a
  parent has both a defeated and an undefeated use, no mandatory
  protection survives the blanket veto, and the input has at least
  one non-low vowel. Only 30 and 36 can split this way. A single
  following word may supply its own independent protection at 56.

In the [constructed tests](../Panini/Whole/TinSamples.lean) a prefixed
imperative with *hanta* alone can keep or lose its pitch. Add a direct
*yat* link. The occurrence reading now requires retention, while a
blanket veto still allows lowering. For an adjacent praising *yathā*
plus a following *yāvat* in ordinary speech the two policies require
opposite decisions. Run `lake env lean --run tools/Tin.lean` or add
`-- --all` for 48 probes. These are tests of the interpretation,
without a claim that the constructed link combinations are attested.

The input supplies word identities, senses, direct links, analyzed
preverbs, unspoken material, agent identities, verb series order,
junction and pitch. The two default agent indices coincide. This
stage concerns one verb before group lowering and phonetic changes.
The correlated Vedic construction of 35 and the paired *manye*
construction of 46 require separate analyses. The interpretation of
conflicts between independent grounds needs expert validation.

## Which tones survive on the verb and its prefixes?

[Check each attached word](../Panini/Whole/AccentSpan.lean) as an
upasarga of one action. A word with only the gati designation cannot
fill that slot. [The finite word](../Panini/Whole/AccentGroup.lean)
has the immediately attached prefixes in its left context. The later
group operation sees the context outside the block. The first member
carries the metrical opening. Other members are internal.

Rules 68 and 69 can lower the whole group after the verb has already
received a pitch. The implementation lets compulsory praise lowering
prevail over an option under plural censure. It then checks each
attached prefix against the next member under 70–71. In an internal
block, every prefix except the last is lowered. The last is lowered
if the finite form still has a high tone anywhere, including the
ending. The decision distinguishes a high tone from a falling one.

[Lean proves a sharp bound](../Panini/Whole/GroupContrast.lean) for
one fixed analysis with its incoming contours. Four histories yield
at most three group patterns. Three occur exactly when both stages
are optional, the verb has a non-low tone and so does its last prefix.
The group option requires criticism of a plural action and no
compulsory lowering under 68. The two lowering histories of the
whole group coincide.

| Decision on the verb | Decision on the group | Prefix and verb in a constructed test |
|---|---|---|
| Keep | Lower | L + LLL |
| Keep | Keep | L + LLH |
| Lower | Lower | L + LLL |
| Lower | Keep | H + LLL |

Here H is high and L is low. In [another test](../Panini/Whole/GroupProbes.lean)
the occurrence and blanket policies disagree at the verb. With a high
starting tone on the prefix this is audible. With a low prefix the
plural option masks the difference. [The general criterion](../Panini/Whole/GroupShift.lean)
compares sets of complete group contours, before sandhi.

The [command branch](../Panini/Whole/AccentVerb.lean) carries the
addressee and prefix history of *brūhi*, *anubrūhi* and *preṣya*
into this check. It pairs the joined spelling with separate pitch
tracks from before the junction. In particular it does not predict
the fused pitch of *e* in *preṣya*. Run
`lake env lean --run tools/Groups.lean` to inspect the patterns.
The examples supply tones, relations and discourse senses. The
singular commands check input tone counts. The general block takes
contours of arbitrary lengths. This branch excludes detached gatis
and does not cover accent in a nominal compound under 67.

## How many pitches are possible in a Vedic correlation?

Take causal *hi* before a series of finite forms. In this reading
of 8.1.35 the series must contain a reason and a consequence. Every
verb must be eligible for lowering under 28 and at least one must
keep its pitch. The input [lists the sentence once](../Panini/Whole/HiSpan.lean).
Each verb recovers the same words, including the same occurrence of
*hi* after the removal of hidden vocatives from its effective context.
Other supplied links to the series are shared. The later verbs need
an effective nonfinite predecessor. A hidden vocative alone cannot
separate a verb from the previous one for this purpose.

[The joint proof](../Panini/Whole/HiReading.lean) permits lowering
only when the individual sentence rules also permit it. Independent
mandatory protections remain in force. A verb already low can serve
as the retained member. We count distinguishable lists of whole-word
pitches before group accent. Multiple histories can agree in sound.

For an eligible series of *n* verbs, call a member flexible if it has
a non-low vowel and no mandatory independent protection. With *j*
flexible members the [count](../Panini/Whole/HiBounds.lean) is

* **2ⁿ − 1** when every member is flexible. Only the all-lowered
  choice is excluded.
* **2ʲ** when at least one member is fixed. That member can supply
  the required retention. In particular this leaves at most 2ⁿ⁻¹
  different patterns.

The [converse](../Panini/Whole/HiSpectrum.lean) starts with any fully
flexible series and changes only the input pitches after a chosen
position. Word order, links and tone counts stay fixed. In the
[four-member test](../Panini/Whole/HiFour.lean) this gives exactly
1, 2, 4, 8 or 15 patterns. The counts concern possible inputs to this
model. An independently established Vedic recitation can fix a
particular pitch or choice.

The [index](../Panini/Whole/HiFast.lean) selects one pattern without
enumerating the others. Try `lake env lean --run tools/Hi.lean` for
the two-word contour lists, or append `-- 80 1000` for a numbered
pattern from a constructed stress test. The test suite compares
1,044 lookups with enumeration and checks the last index and first
out-of-range index on 80 members.

## Does the future ending explain the accent in *ehi manye*?

Compare the two singular middle constructions in the local readings
of 1.4.106 and 8.1.46. [The input](../Panini/Whole/ManyePair.lean)
associates the original speaker with the action and the hearer with
*man* of the divādi class. The associations must match the roles
expressed by the endings. The present and future bases *manya* and
*bhokṣya*, the invitation *ehi* and the discourse force are inputs.

| Reading | Verb of thinking | Future | Treatment under 46 |
|---|---|---|---|
| Teasing | manye | bhokṣyase | Retain |
| Serious | manyase | bhokṣye | Lower on this ground |

The [ending calculation](../Panini/Whole/ManyeWords.lean) applies
3.4.79–80 and checks internal *a + e* under 6.1.97. The
[utterance](../Panini/Whole/ManyeRun.lean) has adjacent *ehi* and the
form of *man*, followed by intervening material and the future.
After visibility the immediate predecessor of the future must be
nonfinite. The input supplies the intrinsic pitch of the future.
This ordinary branch leaves the accent of the other words open.

[Compare two experiments](../Panini/Whole/ManyeCompare.lean) that
both keep the person exchange and omit the special accent operation.

* If we infer the expressed participant from the new ending, the
  future in the teasing reading shares the hearer with *ehi*. The
  motion-command rule 8.1.51 then protects it. Lean proves equality
  of the full output lists for every input to this branch.
* If we retain the original speaker as the expressed participant,
  the *ehi* link supplies no such protection. The sets of pitches
  differ exactly for a valid teasing reading with a non-low vowel
  and no other mandatory protection. With independent *yat* they
  agree. Optional *aho* can leave one shared pitch and one difference.

These alternatives test the sensitivity to how the two rules share
participant information. The spelling pair alone identifies which
reading produced it here. The comparison does not settle the intended
participant analysis or make a general claim about the necessity of
8.1.46. Try `lake env lean --run tools/Manye.lean`, or add
`-- manye bhokṣyase` to inspect just that pair.

## Which word receives the low pitch?

[AfterVerb](../Panini/Whole/GotraPair.lean) places one noun immediately after
a finite group. The noun's identity and sense feed both sides of the junction.
Rule 8.1.27 can lower the noun after a finite verb. Membership in the same
class can protect the verb under 8.1.57 and excludes the censure operation
of 8.1.69. The noun has its own opening position. The finite group still
checks the attachment and status of every preceding particle. The
`outputs` theorem gives both directions for the pair of resulting contours.

[GotraCensure](../Panini/Whole/GotraCensure.lean) compares two analyses of
direct criticism of a nonplural action inside a verse unit, without another
lowering from praise. The verb must be eligible for 8.1.28 and have the
non-preverb predecessor required for protection. This excludes an attached
prefix. A listed noun leaves the verb unchanged and takes low pitch itself,
with retention also allowed for *nāma*. Outside that class the verb takes low
pitch and the noun keeps its pitch.

Compare just the pitches, starting with the same incoming tones on each
side. A shared output requires the verb to be entirely low already and
either a low noun or the *nāma* option. The two sets of outputs coincide
exactly when **both** words are already entirely low. The distinction
between a single observation and the whole set matters here.

[Five constructed probes](../Panini/Whole/GotraExamples.lean) use H for high and
L for low. With *pacati* HLL and a noun HL, *gotra* gives HLL + LL, *nāma*
also allows HLL + HL, and *pūti* gives LLL + HL. Adding *pra* before *pacati*
in the *gotra* case gives H + LLL + LL. Starting a new verse at the noun
instead gives HLL + HL. These tests supply word identities, senses and
incoming pitches. They make no claim of attestation or of phonetic sandhi.

## Can two rankings detect every effect of changing priority?

For [26 ordinary sources](../Panini/Whole/EndingSources.lean) of compound
endings, yes. Compare a ranking that puts all mandatory sources first
with one that puts all optional sources first. **Can the bare compound
occur only in the second run?** Lean proves that the answer is yes exactly
when some choice of priority can change the set of morphological outputs.
The proof covers arbitrary natural-number ranks, including ties. It also
covers inputs that produce no analysis in this fragment.

The input is an analysed tatpuruṣa, including dvigu. The lookup considers
5.4.74–76, 78–82, 85–87 and 91–105. The scheduler keeps every applicable
source tied at the highest rank. The [veto stage](../Panini/Whole/EndingVeto.lean)
applies 5.4.68–72 to each proposed extension. An optional omission and
a blocked insertion have different histories. The *nañ + pathin* exception
can restore an insertion. [The day rule](../Panini/Whole/EndingDay.lean)
requires actual *ṭac* after these decisions before changing *ahan* to
*ahna*, with both inhibitions of 5.4.89–90 checked on that same state.
[The pitch step](../Panini/Whole/EndingAccent.lean) checks the 11 lexical
identities for 8.1.67 before transliteration to avoid ambiguous spelling.
It takes the incoming tone of the whole right-hand nominal for each
morphological result as an input.

Why do two runs suffice? [EndingOverlap](../Panini/Whole/EndingOverlap.lean)
proves the mandatory sources cannot disagree on the ending. Every optional
one supplies *ṭac*. A veto renders the choice of source immaterial, since
the *pathin* restoration has no competitor here. Thus priority matters
exactly when an optional and a mandatory source both apply and no veto
intervenes. [EndingJoint](../Panini/Whole/EndingJoint.lean) proves that
the later stem and pitch stages preserve every difference between sets
of morphological outputs. Observing the pitch alone with a constant
incoming contour erases all such differences.

[Constructed examples](../Panini/Whole/EndingExamples.lean) use the Vedic
neuter flags for *sarva + ahan*. 5.4.91 requires *ṭac* and gives *ahna*
before it. 5.4.103 also permits bare *ahan*. For locative *prati + uras*
with these flags, 5.4.82 gives *ac*, while 5.4.103 allows *ṭac* or no
ending. With directly laudatory *su* or *ati* before *rājan* internally,
the ending is blocked and the pitch lowered. *Parama* lowers the pitch
while leaving *ṭac* in place.

Run `lake env lean --run tools/Endings.lean` for the examples. The
`--check-all` grid uses 1,224 synthetic feature combinations. It exercises
all 26 sources, finds 244 whose result sets change and 468 with no analysis
in scope. These counts describe a regression test. Some combinations are
deliberate controls. The model presupposes the compound, lexical and
semantic analysis, and treats priority as a parameter. It omits fixed
lexical prescriptions, later realization of the affixes and independent
validation of the readings and precedence.

## What does repeating a call tell us about the speaker?

[Echo](../Panini/Whole/EchoCalls.lean) starts with a direct address to
a masculine short-*a* noun at the beginning of a sentence. It checks
the speech act and number, derives the citation form and initial high
accent, copies the whole result once (8.1.1 and 8.1.8), designates
only the second copy (8.1.2), and lowers all its vowels (8.1.3).
The two copies cannot select different variants. The first identical
call is invisible to the ordinary sentence accent rule of 8.1.19 in
this context, even in the plural. [Echo.cause](../Panini/Whole/EchoAddress.lean)
checks that this rule by itself cannot supply the second low contour.

For each accepted input there are exactly two distinct pronunciations.
We interpret reproach at 8.1.8 as disparagement at 8.2.103. We apply
only the stated options for lengthening. The following constructed
example uses *caura caura*. H means high, L low, S svarita and 3 indicates
a vowel of three mātrās.

| Use | One option | Other option |
| --- | --- | --- |
| Threat (8.2.95) | HH3 / LL | HL / LH3 |
| Envy, approval, anger or reproach (8.2.103) | HS3 / LL | HL / LL |

If the pair is the entire sentence, only the second threat option
matches the inherited sentence-final high protraction of 8.2.82.
[Echo.compare](../Panini/Whole/EchoPitch.lean) proves three results for
the same underlying noun. Observing which copy was prolonged leaves
both readings possible exactly when it was the first. Ignoring duration,
the pitch patterns can overlap exactly when the word has one vowel.
Keeping pitch and duration always separates a threat from the other
four uses. Those four have identical possibilities here.

[The reader](../Panini/Whole/EchoAmbiguity.lean) takes two citation
spellings and two tracks of vowels, pitches and protraction flags.
It rejects unequal spellings. It filters the possible SLP1 parses
by the vowel sequence and the compatible attitudes, then replays
at most one candidate in full. Lean proves the result recovers
exactly the allowed combinations of stem, SLP1 code, number category
and attitude under the stated speech-act and position conditions.
For constructed *aika* the vowel track distinguishes *ai* from
*a* plus *i*. For *akha* it cannot tell aspirated *kh* from *k*
followed by *h*. A plural reading accommodates any count of at least
three. Inference operates on structured observations, preserving
citation spellings at pause and omitting cross-word sandhi.

Run `lake env lean --run tools/Echo.lean` for examples. The
`--check-all` comparison against full replay covers 240 generated
calls and 1,440 altered observations. Sixty generated calls in this
deliberately ambiguous grid have more than one SLP1 parse. These
are tests of the interpretation and decoder, with no assertion
that each parse is a lexical entry or an attested utterance.

## Can one tell where a verse was filled?

[Verse](../Panini/Whole/VerseSearch.lean) searches an arbitrary list of
SLP1 chunks for one application of 8.1.6. Candidate particles have supplied
lexical identities, incoming contours and recitation modes. Other chunks,
including unmarked homographs, stay fixed. One repetition must complete
an ṛc quarter. No combination of individually insufficient repetitions
is licensed here.

[The junction checks](../Panini/Whole/VerseContact.lean) distinguish
the two original tokens from the sequence used in counting syllables.
Connected *upa + upa* gives *upopa*. Its *o* belongs to both constituents
and is pronounced once. The ṣatva and tuk views retain the original
*a* and *u*. For *sam + sam*, the first *m* gives anusvāra before *s*
with no corresponding nasal substitute. The *d* of *ud* remains voiced.
The pre-junction copies have their own accent tracks, with the second low.
The model fixes the outer boundaries and omits post-merger pitch and other
independent phonetic operations. Separate scansion retains both tokens.

The earlier one-syllable reading in B181 agrees except for separately
scanned *upa* with a deficit of one or two. It accepts a one-syllable
deficit, while [the recitation-sensitive test](../Panini/Whole/VerseTally.lean)
requires two. [Counting the original line once](../Panini/Whole/VersePositions.lean)
recovers all the positions in the same order as full derivation. Each
position occurs at most once. Each successful output reaches the target
and admits no further metrical repetition at that target.

[Verse.ambiguity](../Panini/Whole/VerseSpelling.lean) characterizes two
different valid sites in one input, ignoring accents. With scan-unit
boundaries, the results agree exactly when both readings are separate
and the two particles and all intervening units have the same spelling.
After removing boundaries, the sites must use the same particle and
each must produce two literal copies. The intervening letters must
spell zero or more copies of the same particle, regardless of how
they are divided. In particular *prapra pra pra* and *pra pra prapra*
are distinguishable only while the boundaries are visible.

Run `lake env lean --run tools/Verse.lean` for examples. The
`--check-all` test checks 2,304 synthetic inputs and the position
search on a 1,000-token line. Among 450 two-site cases, 8 give the same
sequence of scan units and 35 the same continuous spelling. These are
controlled tests of the stated model.

## How much does a second *pari* tell us?

[Pari](../Panini/Whole/PariGrammar.lean) takes a graph of alternative
dependencies for one nominal target, a two-vowel pitch contour, a noun
entry and a count. The same edge must license both decisions.

| Free *pari* | Number of copies | Case of the dependent |
| --- | --- | --- |
| Exclusion (1.4.88, 2.3.10, 8.1.5) | One or two | Ablative |
| A reference sense of 1.4.90 (2.3.8) | One | Accusative |

The second occurrence has two low vowels under 8.1.1–3. Each licensed
branch reaches a completed inflection. Independent recombination
of possible copy counts and possible nouns [adds exactly the doubled
accusatives](../Panini/Whole/PariProduct.lean) when both readings are
available at the target. The existing merged case procedure can instead
lose the single accusative. In the example graph with *vṛkṣa*, one
*pari* allows *vṛkṣam*, *vṛkṣāt* and *vṛkṣād*. Two allow only the latter two.

[The inverse](../Panini/Whole/PariInverse.lean) requires no noun entry,
gender, count or case. The number of copies and the noun spelling suffice
to recover all compatible edge and noun analyses in the supplied graph.
With both senses, exactly six spellings can have both cases after one
*pari* — *rājñaḥ, śunaḥ, yūnaḥ, ātmanaḥ, pathaḥ, mathaḥ*. Each pairs
ablative singular with accusative plural of the same alternating entry.
Doubling selects the ablative. Knowing the number also fixes the case.

Counting distinct edges (including direction), entries, cases and numbers
gives [sharp bounds](../Panini/Whole/PariSharp.lean) of 24 with one *pari*
and 4 with two, regardless of graph size. The six spellings attaining
24 include *rājānam*. The open stem model also proposes masculine and
neuter *rājāna* alongside *rājan*. All four reference senses in both
directions are needed. Four requires both exclusion directions and an
ordinary ablative spelling compatible with both genders.

[Removing spaces](../Panini/Whole/PariReadback.lean) from the particle-first
citation forms introduces a different ambiguity. *pariparivṛkṣāt* can
split as *pari pari | vṛkṣāt* or *pari | parivṛkṣāt*. An alternative cut
exists exactly when the shorter noun admits an ordinary ablative reading
and the graph allows exclusion. Both analyses have the same grammatical
number, and the longer stem adds *pari*. Case ambiguity and ambiguity of
the cut cannot coexist. The decoder tries at most two cuts.

Run `lake env lean --run tools/Pari.lean` for examples. The `--check-all`
test covers 300 inputs with 420 outputs counted separately per input,
80 with two cuts. The construction excludes compounds, other grounds for
doubling, external sandhi and dictionary validation. It assumes the graph
and the order used for display. The parser does not infer the graph from
natural prose.

## When can an earlier operation see the result of a later one?

[Ru](../Panini/Whole/RuView.lean) starts from underlying short *-as* at
a pada boundary. The ordinary visibility rule 8.2.1 hides the change of
*s* to tagged *r* (8.2.66) from the earlier 6.1.113 and 6.1.114. The
[Kāśikā and Nyāsa on 6.1.113](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm)
explain why expressly referring to *ru* makes this change visible.
The model gives the [continuation at 6.1.114](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.114.htm)
the same access. These two exceptions are separate from giving the more
specific *u* precedence over *y* from 8.3.17.

| Next input | Count | Result under the selected reading |
| --- | ---: | --- |
| Short *a* | 1 | *u*, then *a + u → o*, then test whether *o* absorbs *a* |
| *haś* consonant | 20 | *u*, then *o* |
| Other vowel | 12 | *y*, subject to light articulation and loss |
| Hard onset or pause | 14 | Visarga at this stage |

[The procedure](../Panini/Whole/RuFinish.lean) uses the first two phones
of the right word. It checks the constituent and visibility effects of
each merger (6.1.84–87, 109). The seven conditions of 6.1.115–121 can
block the second merger. All applicable reasons are recorded. For instance
the key *uras* remains available in Yajus even though *o* has formed.
The *y* path distinguishes light pronunciation, full pronunciation and
deletion (8.3.18–19), with mandatory loss before the particle *uñ* or a
*haś* consonant (8.3.21–22). The last case matters for the counterfactuals.

[The experiment](../Panini/Whole/RuData.lean) varies both access decisions
and the priority of *u* over *y*. The eight settings yield four behaviors.
At any fixed input their written results coincide completely or have no
spelling in common. For observations consistent with one setting, the
behavior can be recovered exactly when the data include a short *a* onset
and a *haś* onset. One example of each suffices. The pair *vṛkṣotra*
and *yaśobhaga*, given *vṛkṣas + atra* and *yaśas + bhaga*, uniquely selects
the stated reading in this family. Some other behaviors have several
indistinguishable settings. These are predictions of an explicit comparison,
not a test of all analyses of 8.2.1.

[The decoder](../Panini/Whole/RuExtract.lean) takes the joined spelling
and the known right phones. It recovers the unchanged body preceding *-as*
even with unknown pronunciation, priority, access and register.
[The connection to declension](../Panini/Whole/RuNoun.lean) uses the actual
underlying ending before pause. Across the 42 ordinary cells it admits
masculine nominative singular and the dative and ablative plurals of
either gender. Open spelling analysis has exactly zero, one or five answers.
Every plural candidate brings along both genders of both plural cases
and a possible longer nominative stem.

For *devebhyotra* given *atra*, an unexpressed source selects the two
ablative plural readings of *deva*. A source already conveyed by the finite
verb leaves only the hypothetical nominative *devebhya*. The [checked
histories](../Panini/Whole/RuTests.lean) cover arbitrary counts. The test
of prior expression in this simple argument construction leaves at most
two candidates for any input. The spelling tests impose no dictionary.

Run `lake env lean --run tools/Ru.lean`. With `--check-all` it checks
752 contacts (47 onsets including pause, eight settings, two annotation
sets), 126 noun inputs across three contacts and separate recitation
controls. Removing both access exceptions changes 21 of 47 ordinary
contacts. Citation keys, right-side analysis, accent and recitation context
are supplied. Joined strings omit spaces and avagraha. They do not merge
new hiatus created by glide deletion. Pluta, other final vowels, other
word-specific exceptions, further visarga changes and accent realization
remain outside this stage.

## Two contacts in expressions of proximity

The [Kāśikā and Nyāsa on 8.1.7](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.7.htm)
distinguish nearness in time or space from a mere vertical relation.
The Nyāsa cites a supplementary rule for the accusative dependent of
these three repeated words. `Near` keeps it as a switch. Without it,
doubling can still succeed but this construction cannot license a noun.

* Start with a request for a directional adverb (5.3.27, 31, 39, 40)
  or lexical *adhi*. The selected word must be *upari*, *adhi* or
  *adhas* with a contour of the right length. Longer alternatives
  such as *upariṣṭāt* do not pass. The repeated word has a low second
  copy (8.1.1–3, 7). The initial contour is supplied.
* For free, unprotected words the model permits hiatus or a glide
  between the copies ending in *i*. The joined *uparyupari grāmam*
  and *adhyadhi grāmam* match the commentary. The hiatus readings
  from 6.1.127 need separate review. Repeated *adhas* instead feeds
  two final-s contacts. The first gives *adho ’dhas* unless the second
  *a* survives in one ṛc quarter or under the modeled Yajus conditions
  (the derived low pitch and following *dh* matter). Before the noun,
  the second *adhas* gives *adho* on a haś onset, as in *adho ’dho nagaram*.
  Other noun onsets are outside this pass.
* `Near.productive` characterizes success for arbitrary counts and all
  supported noun entries. `Near.inverse` recovers the adverb spelling
  and every noun and number reading given the particle request, recitation
  and supplement. The display drops accents, spaces and avagraha.
  With a fixed noun and count, two productive readings share a spelling
  exactly when their adverbs agree and, for *adhas*, their decisions
  about retaining the second *a* agree. Then their output sets coincide.
  The spelling alone cannot distinguish temporal from spatial intent.
* The commentary's *uparyupari duḥkham* exercises both contacts with
  an already inflected word. The ordinary noun alphabet rejects internal
  ḥ. This test explicitly records the limit of that noun pass.

Run `lake env lean --run tools/Near.lean` for examples. The automated
check tries 1,344 contexts with and without the supplement. 360 produce
outputs with it. Of 600 output checks, 280 have several noun analyses.
These counts describe the grid, including repeated spellings.

## From the stem duḥkha to a complete proximity phrase

The temporal example [*uparyupari duḥkham* on 8.1.7](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.7.htm)
now runs from the supplied noun *duḥkha*. `VisargaStem.Proximity` joins
the original adverb and boundary procedures to the wider noun pass.
It returns the joined example and the separate-vowel prediction
described above. The latter still needs linguistic review.

`VisargaStem` accepts the old ordinary stems and also checks every
occurrence of lexical ḥ after a vowel letter before k or p (including
kh and ph). This is a convention for an already formed stem. It says
nothing about a derivation from *dus* or the correctness of its
internal sandhi. In the existing nasal scan, ḥ blocks earlier triggers.
A later trigger can still affect the added n. All 42 cells retain the
whole base in the history. Every unmarked stem keeps its original
histories, and every previously recognized word or proximity phrase
keeps its exact list of analyses. This includes final ḥ at pause.

* On its own *duḥkham* permits a neuter nominative, a neuter accusative
  and a masculine accusative in the open spelling model. The repeated
  adverb plus the supplement eliminates the nominative. A dictionary
  is needed to discard the masculine candidate.
* For any recognized phrase with lexical ḥ in the noun, the adverb
  spelling, stem and number are determined. Both modeled genders occur
  exactly in the singular. The dual and plural determine the gender.
* The updated [noun reader](../tools/Noun.lean) recovers one replayable
  history per reading. Six is still the maximum at pause, attained
  exactly on supported bases followed by *ābhyām*. Case tests check the
  ending actually issued. Replay covers all counts of the reported number.
  Existing passes using the older alphabet remain separately scoped.

```sh
lake env lean --run tools/VisargaStem.lean
lake env lean --run tools/Noun.lean -- --trace duḥkham duḥkhābhyām
lake env lean --run tools/Noun.lean -- --participles duḥkhasya duḥkham
```

The automated grid covers 168 cells, 176 histories with altered-output
controls, and 20 phrases. It includes synthetic strings for the writing
convention. These counts describe test coverage.

## Reading a repeated subject without word breaks

In *grāmo grāmo ramaṇīyaḥ* the same quality applies to every village.
The [Kāśikā on 8.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm)
also gives the example with *janapada*. The
[reader](../tools/Vipsa.lean) finds one cut in each joined example.
The grammar takes one referent at a time, so the noun and predicate
are both singular even when the intended set is large.

* Each fact identifies one predication and one referent. The intended
  set must contain at least two distinct individuals. A single action
  or quality must cover every one of them. Reordering or duplicating
  evidence changes no judgment. Two different predications cannot pool
  partial evidence. `Vipsa.essential` and `Vipsa.repair` characterize
  exactly when removing or adding records changes a reading.
* The connected quality branch takes ordinary masculine short-*a*
  words with intrinsic content, no degree suffix and haś onsets.
  Rule 2.3.46 supplies the nominatives. The subject retains *su* in
  its history, reaching *-as* before pause. The first pitch contour
  is supplied and must fit a segmentation. The second is lowered.
  After copying, both final-s contacts give *o* and the adjective
  ends in *aḥ* at pause. Spaces and pitch disappear from the display.
* With the predicate supplied, only one subject stem is possible.
  `Vipsa.inverse` recovers all supported predications, including ones
  with the same spoken words. `Vipsa.whole` proves the text-only
  reader returns a pair of stems exactly when some context and pitch
  contour support a complete history. To try a cut, the reader checks
  both copies and the predicate against their actual letters.

**A sharp bound for this spelling model.** A string of *L* precomposed
characters can have at most ⌊(*L* − 3) / 4⌋ distinct stem pairs, or
zero if *L* is below three. The adjective needs at least three letters
and each subject copy needs at least two. Two candidate cuts cannot
be one letter apart. A position would have to be both *o* and the
haś onset of the next copy. This leaves one candidate per pair of
lengths. The bound counts cuts, without bounding the number of possible
meanings or the cost of checking a candidate.

For every *n*, [the proof](../Panini/Whole/VipsaText.lean) constructs
a string of length 4*n* + 3 with exactly *n* subject stems. Take 2*n*
copies of *go* followed by *gaḥ*. One, two or more *go* units can
form the first word so long as its copy also fits. These are synthetic
inputs to the open spelling model. Lexical attestation, other agreements,
other onsets, degree and the recurring-action branch require separate
treatment.

```sh
lake env lean --run tools/Vipsa.lean
lake env lean --run tools/Vipsa.lean grāmogrāmoramaṇīyaḥ
```

The automated check tries 128 requests over all subsets of six
observations, as well as the synthetic family for *n* from 0 to 32.

## What can positive examples establish about priority?

Suppose we hear *vṛkṣaḥ śete*. That alone cannot tell us whether
*vṛkṣaś śete* is also allowed. [The Kāśikā on 8.3.36](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm)
gives both. The difference between observing a form and knowing the
whole set of options can be measured in the connected final-*as* model.

[The new stage](../Panini/Whole/KharEdge.lean) retains the intermediate
visarga of `Ru` on a hard onset, considers 8.3.34–37 and carries
any resulting *s* into the palatal and retroflex rules 8.4.40–41.
[Rule 35](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.35.htm)
protects visarga before a hard consonant followed by a sibilant.
In [the reading of rule 37](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm)
used here, the special breath sounds ẖ and ḫ are already unavailable
there. The two rules cannot compete at such a site. We keep the breath
sounds distinct in the display. Every history from the earlier stage
has a continuation. Non-hard contacts and pause retain their earlier
outputs exactly.

We rank applicable instructions by a natural number, lowest first.
Equal ranks prefer 35, 36, 37, 34 in that order. A winning rule retains
**all** its permitted alternatives. The independent specification
requires that it outrank every applicable proposal. The experiment
includes deliberately counterfactual rankings. A behavior is defined
by agreement of complete output lists in a fixed presentation order
on every analyzed input. Here the displayed edge marks are distinct
and kept in a common order, so comparing the late lists also compares
their sets. Earlier final-*as* behaviors disagree on disjoint sets.

| What is observed | Visarga stage | Both stages |
| --- | --- | --- |
| Distinct behaviors | 10 | 40 |
| Fewest contacts if all alternatives are known | 4 | 6 |
| Behaviors identifiable from positive examples alone | 4 | 16 |
| Fewest positive examples for each identifiable behavior | 3 | 5 |

* [Four tests](../Panini/Whole/KharIdentify.lean) separate the visarga
  behaviors. Test a cluster such as *kṣ*, an isolated sibilant, two
  successive sibilants and a velar or labial stop before a nonsibilant.
  The combined experiment also needs a short *a* and a haś onset.
* [Positive evidence](../Panini/Whole/KharFive.lean) gives the exact
  counts in the lower rows. For each remaining behavior, a different
  one licenses every outcome of the former on every input. No amount
  of positive evidence generated by that narrower choice singles it out.
* [One concrete contrast](../Panini/Whole/KharExamples.lean) puts 35
  ahead of 36, then tries the opposite. The second admits every result
  of the first. The lists differ precisely at two successive sibilants.
  This is an explicit interpretive choice. The formal test windows
  include sequences whose lexical or phonotactic status is unverified.
  We omit later lexical exceptions, compounds, the supplementary
  deletion mentioned under 36 and other optional recitation changes.

Run `lake env lean --run tools/Khar.lean` for examples. The automated
test covers all 2,162 nonempty onset windows of one or two phones.
611 have a hard onset and nine distinguish the two readings above.
It also checks 256 numerical rank vectors and the six tests on all 40
representatives. The Lean theorems quantify over arbitrary ranks, left
bodies and remaining right material.

## The verb in the distributive action example

The [Kāśikā on 8.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm)
ends its example about each person with *upaiti*. Start with the motion
entry [iṇ in adādi](https://ashtadhyayi.github.io/suutra/6.4/6.4.81/).
The input supplies a dictionary row, action occurrence, dependencies,
time intervals, prior middle-voice grounds and controller. We test
3.2.123 directly on those intervals. An ongoing reading is a modeling
choice here. No analysis of the generic present is assumed to follow.

* `Eti.eligible` checks the entry, time, residual active grant and
  third singular agreement. A qualifying middle ground blocks this
  route until withdrawn. Selecting the adādi row and supplying all
  prior grounds remain external responsibilities.
* `Eti.grade` checks both final markers in *iṇ + tip*, the assignment
  of *tip*, its classification, introduction and [luk of śap](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm),
  and [guṇa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm)
  before the surviving ending. The only permitted grade is *e*.
* At the same *a + e* contact, [6.1.89](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.89.htm)
  gives *ai* for iṇ, while [6.1.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.94.htm)
  gives *e* for an ordinary governed e-initial root. `Eti.unique` and
  `Eti.exclusive` quantify over every proposed joint span.
* `Eti.grammar` proves exactness and progress of this finite chain.
  `Eti.inverse` compares the four independent spellings *praiti*,
  *apaiti*, *avaiti*, *upaiti* with the full paths. Inside this family
  each output fixes the preverb even across different admissible inputs.
  Other persons, tenses, prefixes and meanings are outside this claim.

Run `lake env lean --run tools/Eti.lean` for the four derivations.
The check mode tests 1,248 input combinations, including a wrong
homonym, expired event, wrong target, live and withdrawn blockers,
and a controller supplied by an understood pronoun.

## Each person and the same action

The [Kāśikā on 8.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm)
gives *puruṣaḥ puruṣo nidhanam upaiti*. In the joined text the first
copy is followed by *p*, the second by *n*. The object ends in *m*
before *u*. With the ordinary hard-contact policy we get two texts,
*puruṣaḥpuruṣonidhanamupaiti* and *puruṣaḫpuruṣonidhanamupaiti*. The second displays the
optional labial breath before *p* permitted by
[8.3.37](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm).
The cited passage supplies the first reading.

* `Approach.agreement` checks that **each** target can control the
  same third singular verb. A first-person pronoun associated with a
  different member of the group blocks this analysis even when the
  representative member alone would give *upaiti*.
* `Approach.goal_form` proves that prior expression of the object
  switches the neuter singular from accusative to nominative without
  changing *am*. `Approach.audit` checks the actual case of the
  object and the agent expressed by the personal ending. It checks
  that the two subjects repeat one whole inflected form with a low
  contour on the second copy.
* `Approach.sameContact` proves that changing the following noun's
  ending leaves the preceding contact unchanged when the new ending
  begins with a non-sibilant. `Approach.mRule` passes the actual
  verb onset through 8.3.23 and the optional nasal step before *p*.
* `Approach.exact` and `Approach.grammar` give both directions and
  progress for finite inputs. `Approach.count` proves the admitted
  language has 1, 2, 4 or 8 distinct continuous spellings. Both noun
  bodies must start with a sibilant or one of *k kh p ph*, without a
  sibilant immediately following, and the verb must start with *pra*
  to attain eight. These conditions also suffice for an admitted input.
  Fixed widths at each boundary prevent different choices from merging.

This family takes ordinary masculine and neuter short-a stems with
specified consonant-initial phone sequences. The role assignments,
common object, lexical uses, event identity, first contour, temporal
reading and prior grounds are supplied. Accents are erased in printed
text. The proof does not settle generic tense, optional omission of
repetition, internal validity of arbitrary stems, or unrelated readings
of those strings. The timeline and example contour are test inputs.

`lake env lean --run tools/Approach.lean` prints the two forms,
two rejections and a separate constructed eight-output example.
Check mode crosses all 46 first phones in both positions with four
preverbs. Of 8,464 synthetic inputs, 4,356 are admitted, giving 8,000
outputs counted across inputs and 49 eight-output cases. A further
1,518 tests vary the first two phones and the later ending.

## Resolving word endings in any order

Suppose a program stops when one more edit leaves the spelling
unchanged. Before *t*, the underlying *as* may go through visarga
and return to *as*. The site is settled, although the printed letters
are unchanged. A second site can still need work.

`Line.silent` characterizes exactly where such a move is possible under
the preceding contact rules. The site must be pending, with *s*, *t*
or *th* next and no sibilant immediately after that. In a nonempty
line of **n** words up to **n − 1** successive initial edits can be
invisible. `Line.limit` proves the upper bound. `Line.invisible_run`
constructs complete runs attaining it at every positive length. A
line of 100 t-initial test words exhibits 99 edits before the first
visible change.

The inputs are ordinary consonant-initial masculine short-a stems,
singular and nominative on intrinsic content, in continuous contact
with pause at the last word. The program runs nominal selection
before scheduling. One move resolves a whole word ending using
`Ru` and `Khar` with the standard ranking. The schedule can choose
any unresolved position. It cannot reorder the internal rules of a
move. This is a pronunciation experiment on supplied analyses, with
no claim that arbitrary lists make meaningful Sanskrit utterances.

* `Line.moves` proves that a move removes just its own position.
  `Line.no_loop` excludes infinite executions. The rank is the number
  of pending positions. This argument survives invisible moves.
* `Line.all_orders` and `Line.unique` show that any permutation of the
  positions can be paired with any attainable spelling, in exactly
  one labelled boundary history. The first two phones determining
  each contact remain equivalent even when a neighboring ending has
  already changed. Inputs can have any finite length.
* For **k** optional sites there are exactly **2ᵏ** distinct continuous
  texts. Count the stems after the first that begin with a sibilant
  or *k kh p ph* without a following sibilant. At the right edge
  pause leaves no choice. `Line.per_word` proves **n!** histories for
  every admitted spelling. `Line.line_counts` proves the total
  **2ᵏ × n!** for exhaustive search. `Line.sharp` realizes the maximum
  of **2ⁿ⁻¹** texts for positive n.
* `Line.exact` relates the executable checker to an independent
  spelling table. `Line.check` compares every reconstructed trace
  with the exhaustive engine. `Line.arbitrary` proves direct access
  by zero-based spelling index and position order. Neither lookup
  nor replay builds the complete list of texts or histories.

`lake env lean --run tools/Line.lean` displays two orders as
successive traces. Check mode replays 965 exhaustive histories over
86 lines, checks failed requests and addresses three readings of a
100-position example with 2⁹⁹ possible outputs.

## A repeated action and its degree

[The Kāśikā on 8.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm)
gives *pacati pacati*, *jalpati jalpati* and *pacati pacatitarām*.
The last example puts the comparison after both copies. The noun
example in the same passage places comparison inside each copy.

* [NityaGrammar](../Panini/Whole/NityaGrammar.lean) covers the
  ordinary present third singular agent of two unprefixed bhvādi
  entries. The supplied [lexicon](https://thevyasa.in/dhatupatha/)
  and [accented root list](https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha_svara.pdf#page=18)
  motivate the citation phones. Check the actor, pronoun, number,
  teaching markers, principal beneficiary, personal ending and śap.
  No unrelated earlier grounds for the middle are assumed.
  [1.3.72](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm)
  and [1.3.77](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm)
  allow both cooking forms when a separate word specifies the same
  principal benefit to the agent. An incidental payment fails this test.
  The cue is discourse evidence outside the printed fragment.
* Select the ending once, then copy the complete verb. The second
  occurrence is āmreḍita and low. The default under
  [8.1.28](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.28.htm)
  cannot license this lowering after a finite word. The original
  three-vowel contour is supplied. We check the copy stage only.
* On a degree request the rank must exceed the standard. Select
  [tamap](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.56.htm)
  or [tarap](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.57.htm)
  by the frame. The gha suffix loses its final marker. Before
  [āmu](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.11.htm)
  the bha edge loses short *a* under
  [6.4.148](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm).
  We take *ām* as the audible input at that step. The output is
  unaccented, with the two vowel changes of 6.1.77–78 excluded at
  the consonant contacts. The nine spellings in the resulting
  vocabulary include predictions beyond the three cited examples.
* [NityaDuration](../Panini/Whole/NityaDuration.lean) makes one
  interpretation of continuity explicit. Require at least two
  consecutive primary episodes with the same actor and action.
  A clock scan agrees with a specification over all positions.
  The present tick must lie inside exactly one episode. For a fixed
  interval of D ticks containing that tick, each of the nine spellings
  allows **every episode count from 2 to D**, and no other count.
  This follows from positive discrete lengths in this model.
  [The reader](../Panini/Whole/NityaReader.lean) recovers the root,
  ending series and degree level. It cannot distinguish the two
  comparative frames. With a fixed request the stored trace is unique.
  Structural recursion over the inputs and finite choices terminates
  without a cutoff. Interrupted or secondary actions, other tenses,
  ordinary nonrepeated readings, and full accent derivation remain open.

`lake env lean --run tools/Nitya.lean` displays the nine spellings.
Check mode compares 3,780 requests with independent expected forms,
including 336 admitted and 24 with two choices. It also checks
thousand-episode histories, malformed inputs and mixed copies.

## A command, its preverb and the reasons for its ending

Start with [ṇīñ](https://sanskritvidya.com/read/dhatupatha/1/1049)
in a supplied bhvādi list. [NayaGrammar](../Panini/Whole/NayaGrammar.lean)
checks the ordinary second singular agent in the loṭ branch of
[3.3.162](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.162.htm).
The input gives the event, addressee, speech act, meaning and
preverb dependencies. It excludes other independent grounds, moods,
special command substitutions and metrical usage.

1. Keep the ñ marker after deletion for 1.3.72 and 77. A separate
   demand under [1.3.36](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.36.htm)
   or [1.3.37](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.37.htm)
   survives the option concerning a spoken beneficiary. This is the
   chosen interpretation of overlapping grants. If no mandatory
   ground survives, use the residue test before offering either the
   active alone or both series.
2. Preserve the initial ṇ in the citation alongside the dental n
   of [6.1.65](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.65.htm).
   The command endings lack p, but śap has it. Applying the marker test
   to the wrong suffix would lose [guṇa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm).
   [6.1.78](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm)
   gives *naya* from *ne* and *a*. Active *sip* yields
   [hi](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm)
   which [disappears after short a](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.105.htm).
   Middle *thās* yields *se*, then
   [sva](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.91.htm).
3. [8.4.14](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.14.htm)
   uses the original ṇ and the dependency. Across *ā, upa, pra, pari*
   the active list is *ānaya, upanaya, praṇaya, pariṇaya*. Each has
   a corresponding middle in *-sva*. These are morphological
   predictions. The model assumes that the supplied prefix, senses
   and arguments can occur together. The command projection ends
   before sentence accent and external contact.

[NayaReader](../Panini/Whole/NayaReader.lean) inverts the eight
spellings. The four answers to 1.3.36, 37, 72 and 77 have 12 possible
combinations in the input model. A single active form fits two and a
single middle form fits eleven. Even when the entire output list
contains just the middle, **ten combinations remain**. This counts
rule answers. Different records can describe one interpretation and
the model permits combinations without corpus evidence.

[NayaAdaptive](../Panini/Whole/NayaAdaptive.lean) studies a controlled
experiment on this program. Keep any subset of the three lists of
senses, object information and result facts, including any spoken
cue in the result list. Observe the entire output list. Testing each
list alone recovers all four answers. All three isolated tests are
indispensable in the worst case, even for a well-founded decision tree
that chooses later tests from earlier answers. When three independent
grounds each demand the middle, retaining a second one hides whether
the first one was present. This bound depends on the stated operations
and the independent inputs. It makes no claim about experimental
access to a speaker’s intentions.

Run `lake env lean --run tools/Naya.lean` for a sample intervention.
Check mode compares 384 selections producing 420 forms, 36 selections
with both endings. It also tests event identity, initiation, object
location, missing dependencies, agreement and altered spellings.

## Comparison inside both copies

[8.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm)
contrasts *pacati pacatitarām* with *āḍhyataram āḍhyataram ānaya*,
roughly “bring each of the wealthier ones.” The latter is the sole
output of `Adhya.cited`. Two different comparison frames yield the
same *tarap*. The noun takes it before the case ending in **each**
copy. The finite comparison adds its degree **once**, outside the pair.

[AdhyaDerive](../Panini/Whole/AdhyaDerive.lean) connects the preceding
command fragment with a set of distinct target people. Supply
*āḍhya* or *sukumāra* as a lexical quality, both illustrated in
[5.3.57](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.57.htm).
Check the lexicon for denotation and exclusion of a root, then the
additional stem status of a taddhita formation. The study takes the
masculine singular for each person, and the bare, *tarap* and *tamap*
readings. Other affixes such as *īyasun* are outside it. A target can
have several alternative descriptions. Ranks, comparison frames and
the interpretation of each person as patient are supplied. Every
patient must belong to the same action and still need case marking.

* [6.1.107](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm)
  keeps the vowel short before accusative *am* where 6.1.101 alone
  would give *ā*. The one pronounced vowel belongs to both constituents.
  The two ordinary visibility tests under 6.1.86 see the earlier pair.
  The copied material includes the case and degree. Its supplied contour
  must match the number of vowel nuclei. We check the second copy’s
  lowering before the contacts. Sentence accent of the command is open.
* The first *m* stays before *ā* or becomes *ṃ* before *s*. The second
  stays before *ā* or *u*, and can be *ṃ* or *m* before *p*.
  [AdhyaCount](../Panini/Whole/AdhyaCount.lean) proves that one request
  yields 0, 1, 2, 4 or 8 distinct strings. Eight requires both degrees,
  both personal series and a *p*-initial preverb. Some of these are
  alternative input readings. Only the last choice concerns the nasal.
  [AdhyaVocabulary](../Panini/Whole/AdhyaVocabulary.lean) gives an
  input for each of 72 distinct unspaced texts and proves exact inversion.
  The eight-choice witness is synthetic. Only the cited case is taken
  from the 8.1.4 example.
* With the background conditions met, a common degree exists exactly
  when every pair of people has a permitted degree in common **at the
  supplied contour length**. At most two levels fit that length. If
  one can choose a common contour, triples suffice. Pairs then fail
  on three people allowing respectively {comparative, superlative},
  {bare, superlative} and {bare, comparative}. Each pair shares a
  level. All three together share none.
  [AdhyaReport](../Panini/Whole/AdhyaReport.lean) finds a blocking
  target for each failed level by scanning a finite list, without
  enumerating pairs or triples. The size bounds concern the three
  readings in this fragment.

`lake env lean --run tools/Adhya.lean` shows the cited expression,
the eight-choice input and the three blocking targets. Check mode
compares both conflict procedures on 72 requests and 240 traces,
recovers all 72 texts and rejects 504 modified inputs.

## Earlier actions before *vrajati*

*Bhuktvā vrajati* describes one person eating before going. In the
recurrent reading the two copies can be *bhuktvā bhuktvā* or
*bhojaṃ bhojaṃ*. The corresponding choices for drinking are
*pītvā pītvā* and *pāyaṃ pāyaṃ*. See the Kāśikā on
[3.4.21](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm),
[3.4.22](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.22.htm),
[3.4.23](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.23.htm)
and [8.1.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm).
The [accented root list](https://thevyasa.in/dhatupatha/) supplies
7.17, 1.1074 and 1.286. `BhujExamples` checks both ordinary examples
and the two sets of doubled forms.

* A modifier is a nonempty block of dated episodes. Endpoints count as
  occupied. One episode is ordinary. Two or more must be contiguous,
  primary, and agree in root and actor. This is a choice of granularity
  for the reading of recurrence. Every episode must end before motion
  starts and share its agent. `Bhuj.compressed` justifies checking only
  the last time and the first agent after validation. Every modifier
  relates to the finite verb independently. No ordering constraint is
  inferred between modifiers from their order in the sentence.
* Resolve both positive proposals against the same clause. A word already
  expressing the temporal order excludes this reading. With *yad*, 3.4.23
  blocks both alternatives when no further dependency remains. Context
  words and the dependencies are supplied annotations outside the printed
  span. No general analysis of clauses or other uses of the affixes is
  assumed.
* Removing the k of *ktvā* leaves *tvā* while retaining the signal that
  blocks guṇa. The two low roots veto iṭ. In *bhuktvā*, j becomes g and
  then k. In *bhojam*, u becomes o. The drinking forms distinguish
  6.4.66 from the y inserted under 7.3.33. The two suffixes give different
  grounds for indeclinability. The proof checks luk for any supplied
  following sup. It does not choose a case. The finite verb uses the
  supplied residual voice facts, present interval, third singular
  agreement, śap and tip.
* Copy the complete form before adjusting any external boundary. Check
  the two-nucleus contour and the lowering of the second occurrence.
  Print without pitch. With *-am*, each final m can surface as ṃ or
  as the nasal corresponding to the following segment. This is m before
  bh or p, and v̐ before v. The latter is printed separately from the
  following v. This inventory omits additional pronunciation variants,
  including optional consonant doubling.

`Bhuj.exact` relates the terminating generator to a derivation checking
the actual initial of each following expression. `Bhuj.grammar` gives
progress. For an accepted, fixed input with k repeated blocks,
`Bhuj.number` proves exactly 5^k distinct joined spellings. Each block
of this kind has one ktvā choice and four ṇamul choices. The prefix
argument in `Bhuj.separate` prevents later material from concealing
a different choice. `Bhuj.sharp` constructs a family for every k.
This count presumes supplied block boundaries and lexical analyses.
It makes no claim that every long formal witness is idiomatic.

`Bhuj.reader` verifies one continuous text without constructing the
product. Run `lake env lean --run tools/Bhuj.lean` for examples.
Check mode compares all 85 sequences of up to three blocks with a
separate spelling table, tests 1,885 readings and rejects their 1,885
extra-letter variants plus 36 controls. It also checks a supplied text
with 100 repeated blocks by direct reading.

## When the grouping is unknown

Suppose we hear *bhuktvā bhuktvā bhuktvā pītvā pītvā vrajati*,
with one printed gerund per underlying episode. Which adjacent
episodes were grouped together? In the preceding fragment the
three eating episodes have three groupings. Leave them separate,
pair the first two, or pair the last two. Drinking has two, for six
combinations. The same joined text occurs in every case.

`Group.bound` counts the letter t in any completed derivation. The
finite word contributes one, each ktvā contributes one per copy and
each ṇamul contributes zero. A block has at most as many copies as
episodes. The maximum, one plus the number of episodes, is attained
exactly when every block uses ktvā and contains one or two episodes.
This argument uses the actual spellings of this vocabulary. It would
need reconsideration for stems containing t.

`Group.Full` asks for some accepted timed scene reaching that maximum
and records only the ordered roots and group sizes. The parser needs
only the text. `Group.index_iff` proves that the possible groupings
are exactly those available by rank, each at one rank. `Group.replays`
constructs a timed input for each answer. The construction allows
two successive ordinary modifiers to refer to independent episodes
of the same root. That is an assumption of this interpretation.
The count measures ambiguity within this family, with no judgment
on how a listener would group a natural utterance. Scenes with more
episodes than printed gerunds can also yield the same text.

The minimum is one grouping, exactly when adjacent actions always
differ. The maximum on n episodes is the sequence 1, 1, 2, 3, 5, 8,
… starting with n = 0, with equality precisely for a constant action.
Counts multiply across changes of action. See `Group.minimum`,
`Group.maximum` and `Group.separate`. The counting procedure retains
two adjacent values. A table of suffix counts supports direct access.

Run `lake env lean --run tools/Gerunds.lean` for the six groupings
or append a joined text and a zero-based rank. Check mode replays
all 517 groupings for the 127 sequences of at most six episodes and
retrieves the last of 573,147,844,013,817,084,101 groupings on 100
identical episodes without enumerating them.

## How many earlier actions could the string describe?

The same words can describe an arbitrarily long series of episodes.
*Bhuktvā pītvā vrajati* requires exactly two earlier episodes in the
present fragment. *Bhuktvā bhuktvā vrajati* and *bhojaṃ bhojaṃ vrajati*
each allow any number from two upward. The second example can be two
single gerunds or a recurrent block. The third requires a recurrent
block, since a single ṇamul is unavailable here.

`Loose.exact` removes the preceding maximum-t assumption. It gives
a finite list of all possible groupings and suffix and sound choices
for an arbitrary joined string. Each double stands for a group of
any size from two upward. Different doubles can expand independently.
We count episodes of the two earlier actions, excluding the motion.
Speaker identity, dates, clause annotations and pitch histories are
existentially quantified. Root choices, suffixes and contacts retain
the restrictions of the *vrajati* fragment above.

The initial b or p gives the visible sequence of actions in this
vocabulary. For an accepted text with alternating actions the visible
length is the only possible episode count. Otherwise there is a pair
of equal neighbors. If some group is already doubled, add episodes
to that group. If all are single, combine a neighboring equal pair
under the doubled ktvā reading, then add episodes. In both cases
every count from the visible length upward has a timed witness.

`Loose.fast_iff` proves a shortcut correct even on malformed strings.
The characters u, ī, o, y suggest one reading. Check that candidate
against the full string with the prior reader. When it fails, no
other grouping can work. A second scan of the initials determines
the entire range. This uses no enumeration of the possible groupings.
`Loose.sound` and `Loose.complete` check construction of a witness
for a requested count. Run, for example,
`lake env lean --run tools/Loose.lean -- bhuktvābhuktvāvrajati 17`.
Check mode compares the two procedures on 157 forward analyses,
tests altered forms and replays two inputs of 1,000 episodes.

## Who ate first?

[3.4.24](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.24.htm)
distinguishes eating before the other diners from explicitly saying
that eating comes before going. The first comparison with *agre*,
*prathama* or *pūrva* on a single action allows ktvā, a single
ṇamul, or deferral to a finite continuation. A spatial use of
*agre* supplies no such choice. A recurrent block retains the
double reading. The contextual expressions are supplied annotations
outside the printed span. Deferral is recorded separately, leaving
construction of the finite alternative open.

`FirstAction.exact` proves the one-block result under two readings of
[3.4.23](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.23.htm).
The first tests only proposals reconstructed by the local certificate
from 21 and 22. The second extends the veto to the temporal section as
suggested by the Nyāsa. `FirstAction.difference` proves where a decision
changes. Only the single ṇamul of a qualified participant comparison
in a self-contained *yad* clause distinguishes the two. Neither reading
decides the historical question by itself. These expanded alternatives
are outside the preceding inverse reader.

## From the earlier action to a compound and a finite word

For *prakṛtya vrajati*, the program starts with two occurrences, the
particle and the verb. It checks their link, their positions, the actor
and when the earlier action finished. The resulting compound carries its
actual final constituent and suffix to 7.1.37. The next step replaces
*ktvā* by *lyap*, removes the markers and realizes the word before
*vrajati*. In the Vedic setting the interpretation of 7.1.38 also
permits *prakṛtvā vrajati*. Changing the reference time in just one
record invalidates the whole request. [Prakrtya](../Panini/Whole/Prakrtya.lean)
proves the exact list and the rejection cases for *pra* with *kṛ*.
Its two components have wider, different domains. Other roots in
[Lyap](../Panini/Whole/Lyap.lean) take the compound type as input.
[GerundStem](../Panini/Whole/GerundStem.lean) begins after the choice of
*lyap*, with the lexical entry and current grade supplied.

### What the other checks decide

* The present of unprefixed *bhuj* gives *bhuṅkte* or *bhunakti*
  according to the eating or protecting reading, with other grounds for
  voice excluded. The infinitive study keeps distinct grants even when
  they yield one *bhoktum* or *paktum*. Both use the same *bhuj* entry.
* The cases for 3.4.25–66 take analysed arguments, event links and
  meanings. The studies for 25–40 include selected actual spellings.
  The *ktvā* alternative under 25 is a prediction of the interpretation.
  Sections 41–64 stop at suffix histories and compound structure or case
  citations. Their separate input types leave competition between families
  open. The checks for 67–76 follow the role already expressed by a head
  into the inflection of an agent or one intended object. The head itself
  is supplied.
* The repetition cases cover selected singulars, qualities, absence of
  hardship and the idioms *yathāyatham* and *dvandvam*. The accent
  calculation in [YadAccent](../Panini/Whole/YadAccent.lean) uses a
  shared left context with earlier *bhuj* or *pā* and one finite
  *vrajati*. It reports pitch separately. [Bath](../Panini/Whole/Bath.lean)
  instead allows an initial *snātvā* before the earlier-action chain.

The [dependency table](../reports/whole-support.md) links each statement
to the corresponding source, including its assumptions and examples.
These are finite programs on the indicated domains. Their composition
outside those domains and a termination argument for unrestricted rule
interaction remain open.

## When several derivations lead to the same case ending

The same technical ending *bhyām* occurs in three dual slots. After
choosing the case and number, the program introduces that ending once per
surviving history. [The preservation proof](../Panini/Whole/StriyaLift.lean)
works for any finite list whose members supply a licensed nominal base.
It does not merge different histories that happen to look alike.

For instance, *bahudhīvan* with the specified compound and suffix history
has three paths in the [4.1.7–13 reading](../Panini/Whole/VanStem.lean).
Two retain the body. The third restores *ṅīp* together with the change
of final *n* to *r*. Each of the 21 case and number slots therefore has
three underlying histories. The
[case assignment theorem](../Panini/Whole/StriyaResolved.lean) also covers
the different treatment of a prohibited form and the two school readings
for age and descent. It uses the last affix of the actual chain, including
*ṅīṣ* after *ṣpha*. These are records before final phonology.

[Scope](../Panini/Whole/StriyaScope.lean) checks membership in the
catalog and the inherited nominal, feminine and principal requirements.
The [initial proposals](../Panini/Whole/StriyaGround.lean) for 4.1.4–6
retain their reasons. They do not decide later exceptions by themselves.

### Limits of the chapter 4 studies

* The first quarter also treats selected numerical compounds, wife and
  colour readings, naming, and descendant terms. In
  [Descendant](../Panini/Whole/Descendant.lean) the actual first result
  supplies the affix history in a second generation. The proof specifies
  when both treatments of *phak* are available. The new genitive relation
  and following context must still be given. The kinship study has four
  terms. Large parts of 4.1.121–167 are outside these tests.
* In 4.2 the calendar, deity and group studies compare proposals within
  each reading. The school and place studies handle selected prior title
  histories and geographical entries. In 4.3, birth, location and textual
  transmission use separate vocabularies. The fruit study follows twenty
  food plants and requires supplied lexical and pitch evidence.
* In 4.4 the work study follows a case expression through suffix choice
  and possible elision. Other studies include occupations and habits,
  fitness and selected Vedic uses. The Vedic comparison with ordinary
  suffixes is limited to *madhu*, *ojas*, *soma* and *vasu*.

See the [individual theorem links](../reports/whole-support.md) for the
exact domains. These programs still use different representations for
meanings and lexical entries. Their separate priority proofs leave the
competition between families open.

## What a deleted sound can still tell us

In [the possession example](../Panini/Whole/GomatiWord.lean), require
an observation about the right bearer, lexical item and sense. The
[5.2.94 interpretation](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm)
supplies *matup* in the specified abundance reading. Its audible part
is *mat*. The [marker record](../Panini/Whole/GomatiMarks.lean)
also retains *u* and *p*. The former licenses the next step under
[4.1.6](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm).

What would go wrong if we kept the spelling and forgot just *u*?
The intermediate word would be unchanged, but this route to the feminine
would fail on **every** request. The theorem compares the two histories
on the same input. It makes no claim about other ways of forming a
feminine. The trace with the marker intact yields *gomatī*,
*vṛkṣavatī* and *yavamatī*. The latter two test the change to *v* and
the exclusion of *yava* under
[8.2.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm).
The model takes the three lexical entries, the case relation and a list
of observations as input. These are predictions in a fixed reading.

### Reading the case ending back

For the short-*a* branch on which *ṭāp* survives, the
[reader](../Panini/Whole/StriyaRead.lean) distinguishes four slots.
For instance *mālā* and *mālayā* identify the nominative and instrumental
singular respectively. *Mālayoḥ* can be either genitive or locative dual.
The proof classifies all collisions **within those four slots** at a
fixed base. It uses the [vowel treatment of āp](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.105.htm)
and the pause rule. A [separate ṛ-final path](../Panini/Whole/StriyaAgent.lean)
produces *kartrī* and *hartrī* and checks the family-term prohibition.
Losing that path does not make the bare nominal invalid.

### Other chapter 5 inputs

The [individual proofs](../reports/whole-support.md) include price and
measure, age and duration, field and road terms, ordinals, possession,
pronouns, degrees, comparisons and final compound members. Their endpoints
vary. Some end at a marked suffix. Others follow the chosen analysis into
a word or an inverse reading. In particular the ordinal specialization
covers ten, selected decades and one hundred. The common possession example
does not handle every possessive formation. Extending those vocabularies,
testing overlapping grounds between programs and obtaining independent
review of the readings remain open.

## Can three good words make a bad sentence?

Consider the constructed test *gomatī prakṛtya vrajati*. In the chosen
reading the woman with cattle is the person who performed the earlier
action and who now goes. Change the identity of the cattle owner in
both the possession claim and its supporting observation. The subject
is still a valid word. The two verbs still form a possible sequence.
Putting the three together now fails. The finite ending no longer
expresses the agent role of **that** nominal, so this construction
cannot select the nominative for it.

* [CarrierRole](../Panini/Whole/CarrierRole.lean) checks the two
  participant descriptions against the same event. The finite ending
  constrains the number. The earlier act has to finish before the
  motion begins. The motion cannot occupy either earlier token.
* [CarrierClause](../Panini/Whole/CarrierClause.lean) specifies the
  permissible subject, earlier suffix, predicate and text independently
  of the list that the program returns. Each admitted input produces a
  result and every recorded result has the right explanation.
* [CarrierCount](../Panini/Whole/CarrierCount.lean) proves one output
  in the ordinary setting and two in the Vedic setting for admitted
  inputs. Repeating evidence cannot duplicate a sentence.
* [CarrierReader](../Panini/Whole/CarrierReader.lean) proves exactly
  six possible spellings over all such inputs. One can read back the
  lexical item and the earlier suffix. The word *prakṛtya* alone cannot
  tell which register was used. Even a successful reading does not tell
  us who the participant was.

Run `lake env lean --run tools/Carrier.lean` to see the six spellings.
Add `-- gomatī prakṛtya vrajati` to check a spelling. The test suite
varies the owner, both agents, number and time in 576 combinations,
then checks 36 altered inputs separately.

The [dependency audit](../reports/whole-support.md) finds paths to
rules from all eight chapters in this one construction. These include
the number and case of the agent, the compound, the marker needed for
the feminine, the possession relation, and the later sound changes.
A path can include a rule governing a different branch of a shared
lemma. The example assumes technical lexical entries, the interpretation
of possession, one predicate and a fixed word order. It omits pitch,
further case government and other constructions. No textual attestation
of these sentences is assumed.

### Following previously incomplete derivations

Further chapter 4 proofs take earlier results as input. They extend
maternal and family histories, regional place names, title and residence
readings, uses of grain and materials, vehicle terms and Vedic alternatives.
For example, [MiddleRegion](../Panini/Whole/MiddleRegion.lean) proves that
the spatial extension preserves the earlier temporal list and adds exactly
its own alternatives. [HonorClan](../Panini/Whole/HonorClan.lean) checks
which pedigree and social readings can reach both treatments in a later
generation. The examples remain restricted by their input lexicons and
do not imply complete coverage of chapter 4.

## How many actions could one sentence describe?

The first two forms still describe one participant and one earlier
act. Now allow arbitrarily many intervening blocks of eating and
drinking before the motion. Every episode must belong to the same
participant and finish before the motion starts. We count just the
eating and drinking episodes in this table.

| Constructed test | Possible counts in the ordinary reading |
| --- | --- |
| *gomatī prakṛtya vrajati* | 0 |
| *gomatī prakṛtya pītvābhuktvāvrajati* | 2 |
| *gomatī prakṛtya bhuktvābhuktvāvrajati* | Every integer from 2 up |

The difference in the last two rows comes from the interpretation
of repetition. A recurrent action can be pronounced twice even when
there were more than two episodes. Two different actions cannot form
one such block. The list gives the order of the pronounced forms.
The grammar imposes no time order between sibling blocks.

[TripClause](../Panini/Whole/TripClause.lean) proves that the generator
agrees with the admissible histories and recovers exactly the earlier
three-word language at zero blocks. It reuses the same finite input for
both checks and prints the verb once. [TripReader](../Panini/Whole/TripReader.lean)
decodes the two separated forms and then scans the continuous remainder.
[TripCount](../Panini/Whole/TripCount.lean) proves that, for a fixed
admitted input with *r* recurrent blocks, the list contains exactly
5^*r* distinct sentences in the ordinary setting and twice that many
with the Vedic alternative enabled. Invalid inputs give no results.

[TripReplay](../Panini/Whole/TripReplay.lean) starts with only the
spelling, the register and a proposed count. Its range test succeeds
exactly when a matching input exists. The program can build one such
input at any allowed size, even when the range has no upper bound.
Run `lake env lean --run tools/Trip.lean` for examples. The tests
replay 1,413 generated cases, check 252 altered final blocks and
construct a 1,000-episode reading. The argument for arbitrary lengths
is by proof. It depends on the Bhuj and Carrier lexical choices,
two fixed spaces, the assumed repetition analysis and no pitch.
It does not establish that all these strings are idiomatic Sanskrit.

### Where an earlier decision matters in chapter 6

The new derivations treat copying, vowel contacts, lexical and
compound pitch, retained case endings and changes to a stem before
an ending. Examples include the following.

* [GradeContact](../Panini/Whole/GradeContact.lean) distinguishes two
  contexts before *iti* even when the preceding sounds agree.
* [FirstTone](../Panini/Whole/FirstTone.lean) checks compound
  formation and exceptional preservation of a first accent against
  the ordinary final accent. [CityTone](../Panini/Whole/CityTone.lean)
  connects the accent of selected place names with regional derivation.
* [KeptCase](../Panini/Whole/KeptCase.lean) follows the actual
  numbered locative in two readings of *bandha*. A free pair and a
  compound with a retained ending have different histories.
* [PastContext](../Panini/Whole/PastContext.lean) distinguishes
  past stems with and without a prohibition and tests the position
  of *sma*. [WeakStem](../Panini/Whole/WeakStem.lean) follows the
  selected ending into the weak form of a limited set of stems.

Each construction declares which analyses it assumes. They use
different input records. Their union does not yet define a single
procedure for choosing among all possible constructions.

## Can the program change direction halfway through a sentence?

Choose an unfinished block of eating or drinking in the preceding
construction. Its pronunciation can depend on what comes next. If the
neighbor is finished, read its sound. Otherwise predict the sound from
the lexical entry. A mistaken prediction could allow an impossible
pronunciation or rule out one that should have survived.

[AgendaState](../Panini/Whole/AgendaState.lean) proves that the
predicted sound agrees with every admissible completion. In this
lexicon both suffixes preserve the onset of the action. Then the
following holds for every strategy that chooses an unfinished block
whenever one remains.

1. Any licensed decision leaves a valid completion available. Conversely,
   for any desired valid completion, there is a decision at the chosen
   position that preserves it. See [AgendaEdit](../Panini/Whole/AgendaEdit.lean)
   and [AgendaStrategy](../Panini/Whole/AgendaStrategy.lean).
2. Each step fills exactly one position. Every full run from an admitted
   input takes exactly as many steps as there are blocks. Every permitted
   history is reachable. See [AgendaRun](../Panini/Whole/AgendaRun.lean).
3. Each history occurs once. A strategy may inspect preceding decisions
   and may itself be chosen from the initial suffix. Even then the list
   of sentence histories and spellings is a permutation of the original
   list. See [AgendaUnique](../Panini/Whole/AgendaUnique.lean) and
   [AgendaSentence](../Panini/Whole/AgendaSentence.lean).

With three recurrent blocks and both earlier suffixes available, all
the strategies below produce the same 250 sentences. Positions start
at zero. Run `lake env lean --run tools/Agenda.lean`.

| Strategy | Orders it used |
| --- | --- |
| Left first | 0, 1, 2 |
| Right first | 2, 1, 0 |
| Switch to the right after a gerund | 0, 1, 2 and 0, 2, 1 |

This is an evaluation-order theorem. The schedule selects **which
position** to work on. Each position still applies the same eligibility
tests and the same conflict decisions. The result does not settle the
priority of competing sūtras. The step count treats a local derivation
as one move and says nothing about the cost of listing every sentence.

### How later decisions use earlier ones

Additional chapter 7 and 8 constructions now preserve intermediate
information that could have been lost in a spelling-only calculation.
For example [PartNasal](../Panini/Whole/PartNasal.lean) uses the selected
theme and ending to admit a nasal and then checks what happens to the
accent. [SanIt](../Panini/Whole/SanIt.lean) passes its actual augment
decision through the earlier copying rules. [EarlyPitch](../Panini/Whole/EarlyPitch.lean)
compares access to the same later operation under different visibility
conditions. [DentalJoin](../Panini/Whole/DentalJoin.lean) first generates
the neighboring noun and then checks the dental contact. Each of these
proofs specifies a restricted set of roots, meanings or environments.

## Who sees whom?

Hold the two noun entries and the two groups of referents fixed.
Write the words separately with the form each would have at pause.
Keep the noun order, allow either group to be the agent, and let the
verb express the agent. In this small active construction both a
wrong case and a wrong verbal ending can make a reading impossible.

| Constructed test | Which group sees the other? |
| --- | --- |
| *rājā bālam paśyati* | The king |
| *rājānam bālaḥ paśyati* | The boy |
| *rājānau bālau paśyataḥ* | Either the two kings or the two boys |
| *rājānau bālau paśyati* | Neither reading has a matching verb |
| *rājānaḥ bālān paśyanti* | The kings |

The third row allows both readings because the dual forms of both
nouns are the same in the nominative and accusative, and the verb
agrees with either group. This also explains why the fourth row fails.

[The criterion](../Panini/Whole/SightTest.lean) applies to **every
accepted triple** in the model. A second reading exists exactly when
both groups have two members, or both nouns are neuter and the
groups share a grammatical number. Three and five count as the same
number for this purpose. With three kings and five boys the agreement
alone would fit either group, but the noun cases distinguish them.

[Roles](../Panini/Whole/SightRoles.lean) derives the cases from prior
expression of the agent. [The sentence generator](../Panini/Whole/SightSentence.lean)
uses the very same agent for the third-person ending and applies the
pause change to final *s*. [The inverse](../Panini/Whole/SightRead.lean)
tests both assignments. [The noun proof](../Panini/Whole/SightCriterion.lean)
eliminates the spelling test using the two families of paradigms.

The vocabulary permits ordinary masculine and neuter short-a nouns
over the supported alphabet and six alternating stems. Predicates
are the transitive readings of seeing, drinking and crossing in the
active present. Two distinct participants, the time and the lexical
analyses are supplied. The theorem tests grammatical agreement in this
fragment. It does not infer who could plausibly drink or see whom,
or handle connected pronunciation. These examples are constructed.
Run `lake env lean --run tools/Sight.lean` to inspect the readings.

### Earlier inputs that change the result

Chapter 1 and 2 extensions bring designation, voice, compound and
case choices to later stages of a derivation. For example
[InheritLoss](../Panini/Whole/InheritLoss.lean) compares two ways an
ending can disappear on *ahan*. [SanVoice](../Panini/Whole/SanVoice.lean)
checks voice across a source and a derived verb. [SourceJoin](../Panini/Whole/SourceJoin.lean)
follows the source relation through retention or deletion in a compound.
[LineageLoss](../Panini/Whole/LineageLoss.lean) carries plural evidence
to the actual surviving family stem. The examples use separate scopes
and exclude other lexical and contextual alternatives.

## What an earlier proof missed

The [case study on agent nouns](../Panini/Derivation/CraftNouns.lean)
used to give *jīvikā* and *nandikā* for feminine forms expressing a
blessing. Its Lean checks passed. They faithfully implemented the
ordinary change of *a* to *i* before *k* and missed a restriction on
when to apply it.

The [Kāśikā under 7.3.45](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.45.htm)
adds a prohibition in the blessing reading and illustrates *jīvakā*,
*nandakā* and *bhavakā*. See also the [Tattvabodhinī under 3.1.150](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.150.htm).
We now use that interpretation and retain the old computation as a
control. This does not rule out unrelated uses of *jīvikā*. The extra
condition comes from the commentary. The original local certificates
are unchanged.

[WishKrt](../Panini/Whole/WishKrt.lean) checks evidence about the
speaker, actor and act through four inflectional choices.
[WishCompare](../Panini/Whole/WishCompare.lean) compares the two
calculations on the five shared roots in the subject singular.
For example, the model predicts that *pravaka* can describe skill
or express a wish. Its feminine partner distinguishes the two
readings, *pravikā* for skill and *pravakā* for the wish. We have
not independently attested those predictions for every root.

Other chapter 3 cases include the [choice of auxiliary](../Panini/Whole/PerfectAux.lean),
[the case of an actor](../Panini/Whole/StateKrt.lean) and
[an objection to a forecast](../Panini/Whole/NearTime.lean).
Their lexical and contextual limits are given separately in each file.

## Starting from the words alone

The [reader](../Panini/Whole/HearingParse.lean) takes three citation
words with no supplied noun entries, group sizes or role assignment.
It lists candidate entries, grammatical numbers, agent and predicate.
[Replay](../Panini/Whole/HearingReplay.lean) proves that each reading
can generate the input again for **any** two counts in the indicated
number categories. Conversely every admitted input has a reading.
The [dictionary restriction](../Panini/Whole/HearingDictionary.lean)
keeps precisely the readings using its entries.

For *rājānau bālau paśyataḥ*, spelling alone admits four readings.
It treats *rājāna* as a possible regular stem as well as recognizing
the alternating *rājan*. This is a mechanical candidate, with no
lexical claim. A dictionary containing just *rājan* and *bāla*
leaves the two role assignments in the earlier example.

Run `lake env lean --run tools/Hearing.lean` for both results.
The input is still three separate words at pause. Word segmentation,
continuous pronunciation and semantic plausibility remain open here.

## How much can a second sentence tell us?

Read *rājā bālam paśyati* and *rājānam bālaḥ paśyati* as two
observations about the same groups, always mentioned in the same
order. No dictionary is given. Sight's spelling test allows either a
masculine or a neuter *bāla* in the first. In the second, *bālaḥ*
requires the masculine entry but *rājānam* has three candidates.
The two observations together leave just one combination, the
alternating *rājan* and masculine *bāla*. The king sees the boy
and the boy sees the king.

For any nonempty list of these clauses, [SeriesRead](../Panini/Whole/SeriesRead.lean)
finds the shared pairs of noun entries and grammatical numbers.
[SeriesHistory](../Panini/Whole/SeriesHistory.lean) proves both directions
against the forward grammar with the same two participants and counts.
Each verb identifies its own predicate. Within a surviving pair,
[agent assignments](../Panini/Whole/SeriesCount.lean) are forced
throughout or freely reversible throughout. So a pair contributes
one history or two raised to the number of clauses.
[The count](../Panini/Whole/SeriesTotal.lean) distinguishes lexical
candidates but ignores variations in exact plural counts, times and IDs.

A [clue](../Panini/Whole/SeriesClue.lean) consists of the two noun
forms and the grammatical number identified by the verb. For a given
pair, each direction of action fixes one clue. Thus **at most two
representative clauses** give the full list of pairs when the sequence
is consistent. Three different clues rule out every pair. Even on
rejected inputs, [the short test](../Panini/Whole/SeriesShort.lean)
recovers the exact count from the original length and at most three
representatives. It still scans the input to find them. Repeated
observations need their own agent positions.

Run `lake env lean --run tools/Series.lean` to see the readings.
This is a controlled co-reference test. It assumes the noun positions
remain fixed, overt and separately pronounced. It does not infer
co-reference or cover ordinary discourse with omitted nouns.

### A connected verb and adverb

The reader also accepts a restricted kind of continuous pronunciation.
[QuenchRun](../Panini/Whole/QuenchRun.lean) applies the choice of
agent to case, agreement and the contact of *pā* ‘drink’ in the present
with *atra* ‘here’ or *adhunā* ‘now’. For two agents, the underlying
*pibatas* and *atra* give *pibatotra* in this spelling convention.
Simply appending *atra* to the pause form *pibataḥ* fails.
[The inverse](../Panini/Whole/QuenchRead.lean) recovers the adverb
and the number expressed on the verb without a supplied split.
[QuenchSeries](../Panini/Whole/QuenchSeries.lean) preserves the shared
participants and the exact count in any mixture of bare and joined
predicates. The two nouns still appear separately. Lexical and semantic
plausibility of particular pairings is outside the test.

## Comparing earlier results with their sources

The [twenty source comparisons](source-comparisons.md) distinguish
forms given in the commentary from predictions of the extended model.
One issue affected how a part of speech was represented.
[PartNasal](../Panini/Whole/PartNasal.lean) now keeps *sat*, a label
for two verbal affixes, separate from *ṣaṭ*, a numeral designation.
The old input would have lost the feminine suffix if passed to the
veto in 4.1.10. The new calculation checks the veto before proceeding.
It preserves the previous examples, including *tudatī* and *tudantī*.

Another limit emerged when composing models of the desiderative.
[VoicePrefix](../Panini/Whole/VoicePrefix.lean) proves that the two
inventories in SanVoice and KitSan share no root. The derivation for
*śru* instead uses compatible copy and prefix rules to reach a finite
verb. Other links bring [the end of a stem](../Panini/Whole/LastWord.lean)
up to a following word and carry [the number of a plant group](../Panini/Whole/GroupRole.lean)
through case selection and pronunciation.

## Can the reader find the object without word breaks?

Try *gomatījalaṃpibatyatra*. In the controlled example, the owner
of cows drinks water here. The reader recovers *gomatī*, *jalam*,
*pibati* and *atra* from a single string. It does not receive the
stem, the possession label or the adverb.

The [case tests](../Panini/Whole/LiquidRoles.lean) check the possessor
against the person expressed by the verb. The object is accusative
singular. The [two contacts](../Panini/Whole/LiquidContact.lean)
produce four possible spellings for a fixed input.

| Treatment of the object ending | With hiatus | With a glide |
| --- | --- | --- |
| Anusvāra | *gomatījalaṃpibatiatra* | *gomatījalaṃpibatyatra* |
| Labial nasal | *gomatījalampibatiatra* | *gomatījalampibatyatra* |

This uses the [final m rule](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm),
[the choice at a word end](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm)
and the [vowel option](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm)
under the assumptions of DrinkGrade. The four strings are model predictions.

The [generator](../Panini/Whole/LiquidRun.lean) accepts one feminine
possessor from three descriptions and one singular short-*a* object
with a base beginning in *j* or *d*. The predicate is present ‘drink’
followed by *atra* or *adhunā*. The [reader](../Panini/Whole/LiquidSplit.lean)
uses the first and last characters to choose two cuts and checks the
entire spelling. The object can have any length in the supported alphabet.

[Replay](../Panini/Whole/LiquidReplay.lean) proves that every accepted
spelling has a generating input. The possession description, object
base, adverb and both contact choices are determined. The object gender
remains ambiguous because masculine and neuter short-*a* nouns have the
same accusative singular ending. Real lexical entries and meanings are
outside this test. It assumes one clause and stops before additional
optional sound changes.

Run `lake env lean --run tools/Liquid.lean` for the four spellings.
The checks include a synthetic object containing a sequence resembling
the verb and adverb one hundred times.

### Compounds and their pronunciation

[SchoolTone](../Panini/Whole/SchoolTone.lean) asks which accent survives
after a pupil suffix disappears. [ForestTone](../Panini/Whole/ForestTone.lean)
compares two readings of a first member before *vana*.
[HeartWord](../Panini/Whole/HeartWord.lean) carries competing treatments of
*suhṛdaya* to the nominative. [NightWord](../Panini/Whole/NightWord.lean)
compares an optional nasal with an obligatory insertion in a different
compound. Each file identifies its own inputs and restrictions.

## How many divisions remain after erasing the clause breaks?

The input here is a sequence of independently pronounced drinking
clauses from the preceding experiment. Join their spellings literally.
There is no extra sound change at the join. A division records the
positions of clause breaks, so two genders for an object still give
one division if the breaks agree.

In the open vocabulary a pair of clauses can always pass as one.
The first subject and last verb phrase stay in place. Everything
between them can go into a single invented object.
[The converse argument](../Panini/Whole/StreamCutMiddle.lean) is more
delicate. When two different places both divide the spelling into
licensed halves, the interval between those places is itself licensed.
The proof checks that a legal beginning and ending cannot overlap.
Together these results give [an exact count](../Panini/Whole/StreamCutCount.lean).
An accepted string with *k* possible breaks has exactly 2^*k* divisions.
A rejected string has none.

A dictionary of object bases can rule out invented words. Storing
*jal* for *jala* illustrates the convention of dropping the last *a*.
[Uniqueness](../Panini/Whole/StreamCutBook.lean) follows if no stored
base can hide a join. Two separate sufficient conditions are that all
bases have fewer than 20 characters, or that none contains *ī*. A
synthetic two-entry dictionary with a base of length 20 allows two
divisions of the same string. This threshold depends on this spelling
convention and the available subjects and endings.

For **any** dictionary, a [table of suffix counts](../Panini/Whole/StreamCutTable.lean)
and an [indexed reader](../Panini/Whole/StreamCutIndex.lean) count and
retrieve precisely the possible divisions. Both recurse on a shorter
list of potential cuts. Run `lake env lean --run tools/StreamCut.lean -- --check-all`.
For 32 repetitions of *gomatījalaṃpibatyatra*, the unrestricted count
is 2,147,483,648. A synthetic dictionary allowing single clauses and
merged pairs gives 3,524,578. Restricting the objects to *jala* and
*dugdha* leaves just one division.

### Chapter three choices with consequences later in the derivation

[PerfectPast](../Panini/Whole/PerfectPast.lean) follows the Vedic choice
of participle into consonant replacement and object case.
[ChangeKrt](../Panini/Whole/ChangeKrt.lean) compares two readings of an
instrument formation when an earlier suffix has disappeared.
[SleepKrt](../Panini/Whole/SleepKrt.lean) tests how number and the next
sound affect the final consonant. These are separate domains. Passing
the clause division tests makes no claim about those constructions.

## Can another sentence settle the missing breaks?

Take two different kinds of input. One is an unbroken string of the
drinking clauses above. The other is a nonempty list of three-word
observations, each in the form used by the [series reader](../Panini/Whole/SeriesRead.lean).
The first and second groups of people or things retain their positions
across the observations. Assume **one** of these groups has the same
singular noun entry as every object in the unbroken text. Its position,
base, gender and role are unknown. The link concerns vocabulary. It says
nothing about whether the events or individuals are identical.

A direct singular form here ends in *am* or *aḥ*. Removing those last
two characters from a candidate word of the first observation proposes
a base. The [reader](../Panini/Whole/TiedRoot.lean) still checks the
lexical entry, number, gender, permissible roles and the complete
unbroken spelling. There are [at most two candidate divisions](../Panini/Whole/TiedChoices.lean),
one per noun position. Different gender or role histories may survive
with exactly the same breaks. [The counting proof](../Panini/Whole/TiedCount.lean)
retains each distinct combination of noun position, lexical pair,
number categories, roles and breaks. It does not enumerate histories
to compute the answer. If the link fails, the unbroken text and at
most three of the observations already demonstrate the failure.

Why can each position give at most one division? Consider two readings
at their first different break. The longer piece must absorb an ending,
a new subject and at least one more character of object base. Its base
therefore has at least 19 more characters. [The proof](../Panini/Whole/StreamCutWidth.lean)
also gives uniqueness for any dictionary whose longest and shortest
bases differ by at most 18, even if both are long. At 19 a synthetic
two-noun example admits both divisions.

Run `lake env lean --run tools/Tied.lean` to see the examples.
In one test the observations are *jalam rājā paśyati* and *jalam
rājānam paśyati*. The second makes water the seer. This deliberately
tests case alone, with no check for animacy or lexical plausibility.
A forced link between *jala* and *dugdha* fails. The larger replay
checks 1,000 observations against 32 joined clauses.

### Stem changes after an earlier choice

[TeacherNasal](../Panini/Whole/TeacherNasal.lean) tests how the loss of
a class sign affects the commands *śādhi* and *jahi*.
[GhuElide](../Panini/Whole/GhuElide.lean) compares two accounts of the
loss of two *s* sounds in a singular blessing. The singular and dual
endings agree in spelling. The discussion of
[3.4.104](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.104.htm)
matters when assessing the order of the two losses.
[PalatalGrade](../Panini/Whole/PalatalGrade.lean) follows different
roots through a shared intermediate form in the perfect. These
derivations have their own input restrictions.

## Can one earlier state explain everything a rule sees?

An earlier rule may have to consult a word as it was before a later
change. Suppose several changes replace **the same span**. Could we
always implement this by going back to one point in the history?

[SnapshotView](../Panini/Whole/SnapshotView.lean) first checks that
each change starts with the sounds left by the preceding change. It
then asks which side of each edit the observer needs, using the
existing interpretation of 8.2.1–3. One point in the history works
exactly when every visible edit precedes every hidden one. If the
check succeeds, both the number of edits and the sounds at that point
are unique. [SnapshotOrder](../Panini/Whole/SnapshotOrder.lean) proves
that any failure on a valid history has a two-edit witness, an earlier
hidden edit followed by a visible one. Ordinary edits in nondecreasing
rule order pass when the specified exceptions are absent.

* [After *ud*](../Panini/Whole/SnapshotContact.lean), the root onset
  changes from *s* to *th*. The replacement can then disappear.
  The early observer needs the original for the prefix consonant.
  The middle view keeps the replacement. The late view records the
  outcome of the optional deletion. Using these views reproduces
  exactly the previous derivation for the two roots in scope.
* [At final *as* before short *a*](../Panini/Whole/SnapshotRu.lean),
  the selected analysis projects the change as *s → r → u*.
  Under the two named exceptions, 6.1.113 and 6.1.114 see the source
  of the *r*. A different early observer can be required to ignore the
  first edit while seeing the second. No single point in the history
  meets those requirements. This exposes a limitation of using a single
  stored version for that observer. It does not reject the word.

Run `lake env lean --run tools/Snapshot.lean`. It exercises the two
*ud* histories and the *ru* history at every catalog address. These
are hypothetical queries. The test does not establish that the
observer applies there. Partial overlaps and the derivation of
exceptions from an independent account of scope remain open.

### Further choices in chapter eight

[SibilantMotion](../Panini/Whole/SibilantMotion.lean) compares water as
a location with water as another participant. Both the number and
the initial sound of the verb are at issue.
[SibilantVeto](../Panini/Whole/SibilantVeto.lean) separates an
additional reason for an existing form from an additional form.
[RetroContact](../Panini/Whole/RetroContact.lean) follows a change
of a word-final consonant into contact with *l* or *h*.

## What if the next rule needs a larger piece of the word?

One rule may change a single consonant and the next may need to
inspect a pair of consonants. The [offset checker](../Panini/Whole/OverlayChange.lean)
stores where each change starts, the sounds it expects and the sounds
it produces. Offsets count sounds in the **current** word. An insertion
at the end is allowed. An insertion past the end is rejected. When
two edits are disjoint the order does not matter if the offset of
the right edit accounts for any change in the length of the left one.

[Replay](../Panini/Whole/OverlayHistory.lean) verifies each replacement
against the actual word before applying it. It records the full words
on both sides and preserves the original visibility decision of each
edit. This allows arbitrary overlaps and changes of length. A stale
offset and a valid history with no common visible prefix are different
failures. The proofs concern supplied histories and the stated
single-prefix criterion. They do not infer a rule order for all edits.

[The word boundary example](../Panini/Whole/OverlayContact.lean)
starts with the prior derivation of *agnicit* or *somasut* before
*lunāti* or *hasati*. The nominative ending has disappeared. The
final *t* becomes *d* under 8.2.39. The next window contains both
that *d* and the first sound of the verb. With *l* the result is
*ll*. With *h* either *d h* or *ddh* is allowed in this model.
[The checker](../Panini/Whole/OverlayReplay.lean) reads the window
at two different stages and accepts exactly the prior grammar's
histories and words. The result holds for any material surrounding
the tested window.

Run `lake env lean --run tools/Overlay.lean`. Tests reverse the edits,
change the intermediate stop, tamper with the affix history and attempt
to insert past the end of a shortened word.

### Replacing supplied assumptions with earlier derivations

[The nasal in *bhañj*](../Panini/Whole/BasisPlace.lean) is now located
from a whole root and marker evidence before the later deletion.
[The absence of an affix](../Panini/Whole/BasisAbsent.lean) alone cannot
show whether it was due and then deleted. The new test distinguishes
the two histories before copying. [The ordinal](../Panini/Whole/BasisSam.lean)
checks positions in the earlier sound substitution before a later
contraction and feminine inflection. Each proof states which lexical
and contextual facts it still takes as input.

## How much can case context tell us?

Take *pathaḥ* from *pathin* ‘road’. In the noun table it could mean
several roads in the accusative, or one road in the ablative or genitive.
When the road is the reference point for ‘near’ (2.3.34), both singular
readings survive. Linking ‘near’ to a different noun leaves no reading
licensed by this particular source of case evidence.

The [reader](../Panini/Whole/CellEvidenceRead.lean) takes a known headword,
its gender, the observed word and one of [15 kinds of case evidence](../Panini/Whole/CellEvidenceGate.lean).
It asks which case and number combinations have a complete nominal
history for some population size. Lean proves the answer exact for the
supported short-*a* stems and six alternating stems. At most two readings
survive. [Four pairs](../Panini/Whole/CellEvidencePairs.lean) exhaust
the possibilities in this compatibility test.

| Form used in the test | First reading | Second reading |
| --- | --- | --- |
| *śuklatvābhyām* | instrumental dual | ablative dual |
| *devayoḥ* | genitive dual | locative dual |
| *pathaḥ* as a reference point | ablative singular | genitive singular |
| *pathaḥ* with an artificial input | accusative plural | ablative singular |

The [last test](../Panini/Whole/CellEvidenceExamples.lean) gives ‘road’
the role of a bare property of distance such as ‘far’ (2.3.35). It is a
deliberate mismatch. Excluding the combination of that context with an
alternating stem [makes number unique](../Panini/Whole/CellEvidenceNumber.lean)
whenever a reading exists. The caller still supplies the lexical link.
The test neither parses the context nor settles competition with other
grounds for case. A pronominal case condition does not supply a pronoun
declension.

## Which root survives a substitution?

The [perfect of being](../Panini/Whole/BeingRoot.lean) distinguishes
independent *as* from the protected auxiliary *as* and the auxiliary
*bhū*. [Telling](../Panini/Whole/TellRoot.lean) examines the voice
conditions for keeping or replacing *cakṣ*. [Study](../Panini/Whole/StudySan.lean)
and [motion](../Panini/Whole/MotionSan.lean) trace which material is
copied after a change of root. Other tests follow *ad* into a
[gerund](../Panini/Whole/AdChange.lean) or a [past form](../Panini/Whole/AdPerfect.lean),
*han* into a [wish](../Panini/Whole/HanWish.lean) and *aj* into a
[noun](../Panini/Whole/AjRoot.lean). The files separate examples in the
commentaries from predictions such as the first-person forms of the wish.

## When does a deleted suffix hide the priority order?

The [territorial grammar](../Panini/Whole/RegionClan.lean) gives a
preferred order to seven proposals. Keep each proposal's conditions and
the later deletion rules fixed. [Change only the order](../Panini/Whole/RegionOrder.lean).
Which changes could we detect from the sequence of marked constituents
that remains before pronunciation?

For a positive count, any eligible proposal can win in some permutation.
No permutation changes which inputs are accepted. A [pairwise test](../Panini/Whole/RegionStable.lean)
decides whether all orders agree. For each pair of eligible grants, the
two suffixes must both disappear or both survive with identical spelling.
Loss and retention always differ by one constituent, even with an
arbitrary sequence following the suffix.

For [nonfeminine territorial *Kuru*](../Panini/Whole/RegionPlural.lean)
at a positive count, all orders agree exactly when the plural counts the
head referred to by the suffix itself. In the constructed controls below,
the count is three and the same *jas* is carried along as right context.
Only the index being counted changes.

| What the count refers to | Possible marked sequences across all 5,040 orders |
| --- | --- |
| The head | *kuru + jas* |
| A different index | *kuru + añ + jas*, *kuru + aṇ + jas*, *kuru + ṇya + jas* |

This varies the grammar for comparison. It gives no license to use an
arbitrary order in Sanskrit. The controls stop before subsequent
inflection and sound changes. The fixed-order output agrees with the
previous derivation on every input.

## Which form of the stem does a later rule see?

In the [royal adjective](../Panini/Whole/RajanGrant.lean), the first
vowel of *rājan* already licenses *cha* in the supported genitive
construction. Rule 4.2.140 also changes final *n* to *k*. The same
[test for loss of the penultimate vowel](../Panini/Whole/RajanLive.lean)
would succeed on the old base. It fails on the changed base, whatever
output is proposed. Expanding the suffix yields *rājakīya*.

The [agreement proof](../Panini/Whole/RajanWord.lean) takes the case,
gender and count of the head into the ordinary masculine or neuter
declension. It checks complete histories for every count, rejecting
zero, a missing dependency or a mismatched source case. The choice to
derive and the meaning of the genitive remain input assumptions.

Run `lake env lean --run tools/RegionOrder.lean` for both examples.
The `--check-all` mode compares the pairwise answer with enumeration on
the two test inputs and checks the adjective across 42 cells.

## When can we save one sound position?

In the second row of the sound list, vocalic *ṛ* and *ḷ* sit side by
side. Every one of the [41 chosen groups](../Panini/Inventory.lean)
contains both or neither. Is there any reason to store them separately?

| What a stored position can answer | Minimum sound positions | Markers at that minimum | Minimum combined cost |
| --- | ---: | ---: | ---: |
| Only its literal sound | 43 | 14 | 57 |
| Its sound and the related sounds allowed below | 42 | 14 | 56 |

The [first check](../Panini/Whole/Recital.lean) reads sounds and markers
as separate positions in a single series. It uses the local 1.1.71
interpretation with the given start and end occurrences. For every
selected name, every proposed closing letter and every listed sound,
it agrees with the earlier decoder that removed the markers first.

The [second check](../Panini/Whole/RecitalFamily.lean) asks whether a
sound is named either directly or by the reading of 1.1.69 with the
joint treatment of vocalic *ṛ* and *ḷ*. We restrict the test to plain
citations, without an affix use, an *u* marker or a *t* boundary.
At the level of the listed sounds the only added cross-references
are between these two vowels. No query asks for a particular pitch,
duration or nasalization. This differs from the base projection in
[Readback](../Panini/Readback.lean), which keeps the vowels separate.

The [shorter table](../Panini/Whole/RecitalShort.lean) removes *ḷ* and
moves subsequent cuts back one position. Each group still has to use
one interval for **all** candidate sounds. As before, the expense is
the number of stored sound occurrences plus the number of closing
positions. This does not charge for the decoder, class keys or the
choice of interval for each key.

Why can we save only one? [Normalize](../Panini/Whole/RecitalBudget.lean)
each stored *ḷ* to *ṛ*. This keeps the length fixed. The remaining
41 distinct labels must occur, and three classes still force *h*
to repeat. The [marker argument](../Panini/Total.lean) needs at
least 15 more positions beyond the distinct labels, counting repeats
and cuts together. The same argument with all 42 labels still gives
the original bound of 57.

[An extra query](../Panini/Whole/RecitalBoundary.lean) shows the limit
of the result. Start at *ḷ* and stop at *K*. The literal interval
contains only *ḷ*. No table using the joint convention can answer that
query literally, even with unlimited space. This is a mechanical test,
outside the selected inventory. It makes no claim about attested usage
or a historical change to the recitation.

Run `lake env lean --run tools/Recital.lean` to compare the 1,722
membership answers and repeat them with an invalid closing letter.

## What does a sound-group lookup forget?

*Ṛ* and *ḷ* belong to exactly the same groups in the chosen inventory.
That makes them interchangeable as keys for asking about membership.
Can a program also forget which one was spoken? Compare these four
constructed contacts.

| First vowel | Next vowel | Result in the two-rule model |
| --- | --- | --- |
| *ṛ* | *a* | *ra* |
| *ḷ* | *a* | *la* |
| *ṛ* | *ṛ* | *ṝ* |
| *ḷ* | *ṛ* | *ṝ* |

The [glide proposal](../Panini/Whole/TimedIkPlace.lean) takes the
possible replacements from the shorter table and compares each to the
**original vowel** by place of articulation (1.1.50). It finds the
same glide as the ordered table of 6.1.77. A [timing check](../Panini/Whole/TimedIkContact.lean)
uses the two successive vowel events to establish the half-mātrā gap
(1.4.109) and the inherited condition of 6.1.72. At that gap the
[later contraction](../Panini/Whole/TimedIkChoice.lean) under 6.1.101
wins exactly when the vowels share a family. Otherwise the glide wins.
The procedure returns no edit at other gaps.

The [history](../Panini/Whole/TimedIkReplay.lean) retains the glide
proposal even after contraction. The [joined span](../Panini/Whole/TimedIkSides.lean)
puts a contracted vowel at the edge of each constituent but pronounces
it once, preserving arbitrary surrounding material (6.1.84–85).

The [comparison proof](../Panini/Whole/TimedIkCompare.lean) describes
every error caused by changing input *ḷ* to *ṛ*. At close contact the
answer changes before every vowel except *ṛ*, *ṝ* and *ḷ*. That gives
10 differences across 91 vowel pairs. Conversely, the program can
identify all seven possible first vowels by comparing outputs before
*a* at two fixed times. At a single fixed time one of the two lengths
cannot be in contact, leaving at least two inputs indistinguishable.

These are formal probes of two rules on ordinary vowels. They assume
the given segmentation and clock. They exclude other lexical and affix
exceptions, protected hiatus, extended vowels and supplementary short
liquid outcomes. They are not tests on recorded speech.

Run `lake env lean --run tools/TimedIk.lean` for the four examples or
add `--check-all` to compare all 91 pairs and 182 changes of timing.

## Does repeated vowel substitution always stop?

Take one uninterrupted block of ordinary sounds. At [each adjacent pair](../Panini/Whole/IkChainSites.lean)
apply the previous two-rule decision, including the priority of 6.1.101
over 6.1.77 at the same site. Recompute close contact after each change.
We allow any eligible site to go next. This is an experiment with the
order of sites, with no additional rule for choosing between them.
The exclusions in the preceding section still apply.

**Every order stops.** A glide can leave the number of sounds unchanged,
but [each edit removes exactly one vowel](../Panini/Whole/IkChainOrder.lean).
The [search](../Panini/Whole/IkChainSearch.lean) takes any finite input
and produces precisely the legal histories that end with no move left.
It [counts each history once](../Panini/Whole/IkChainDistinct.lean).
For a supplied history, the [checker](../Panini/Whole/IkChainReplay.lean)
inspects the claimed site at each step and checks the stopping condition.
Lean proves this gives the same answer as membership in the full search.

**The order can still matter.** For the test input *i + i + a*, merging
the first pair gives *ī + a*, then *ya*. Starting with the last pair
gives *iya* in one step. These are [all the possibilities](../Panini/Whole/IkChainExamples.lean)
in this experiment. Deciding which site Sanskrit grammar licenses first
requires information outside these two rules.

For a positive number *v* of vowels, there are [at most (v − 1)! histories](../Panini/Whole/IkChainCount.lean).
A string made of *i* and *ī* attains this bound. For length at least two,
every order gives one *ī*. Six such vowels give 120 histories and one answer.

Run `lake env lean --run tools/IkChain.lean` for the examples. Add
`--check-all` to test the counts and check a 99-step history, a wrong
output, a premature stop and a reversed history.

### Which overlaps change the answer?

Take three ordinary vowels where both pairs permit an edit. There
are seven choices for each of the first two and thirteen for the last.
The [overlap proof](../tools/CheckIkOverlap.lean) checks all 637 inputs
once each. There are two histories for each input.

| Last two vowels | Inputs | Left pair first | Right pair first | Final spellings |
| --- | ---: | ---: | ---: | --- |
| Same family | 119 | 2 edits | 2 edits | Agree |
| Different families | 518 | 2 edits | 1 edit | Differ |

The right pair contracts in the first row. In the second, the right
edit puts a consonant after the first vowel and blocks another change.
For *i + i + a*, this gives *iya* instead of *ya*. The published rule
numbers alone do not decide which pair goes first in this experiment.
The counts describe the two-rule search on triples, without the word
boundary exceptions below.

[Inspect all 637 triples](../reports/ik-overlap.csv). Each row gives both
final spellings and both edit counts. Run
`lake env lean --run tools/CheckIkOverlap.lean -- --report` to check the
classification and regenerate the table. A [second calculation](../tools/test_ik_overlap.py)
uses Romanized vowels to check all 1,274 outputs and their edit counts.
Both calculations use the same grammatical assumptions.

### Can we recover every answer without trying every order?

For this two-rule experiment, **yes**. First choose which neighboring
vowels to contract. Then choose which glides to form. Discard unfinished
outputs and remove duplicates. [IkOutputs.complete](../Panini/Whole/IkOutputs.lean)
proves that this gives exactly the finished outputs of the original search
for every finite input, including consonants and the empty string. A
result also determines its edit count. Each step consumes one vowel.

Why does the rearrangement work? [IkSwap](../Panini/Whole/IkSwap.lean)
exchanges a glide followed by a contraction. If the two steps touch
different sounds the edits commute. If they share a vowel, the
contraction leaves that vowel in the same sound family, so the earlier
glide is still available. Repeating the exchange puts all contractions
first. **We may have to leave a possible contraction unused.** In
*i + i + a*, using the first contraction would lose *iya*.

The [first scan](../Panini/Whole/IkMergeScan.lean) groups homogeneous
vowels. The [second scan](../Panini/Whole/IkSlideScan.lean) tries
subsets of eligible glide sites. For *n* positive input positions the
[combined bound](../Panini/Whole/IkBudget.lean) is **2ⁿ⁻¹ candidate
entries** before filtering. This bound concerns the size of the list.
On twelve short *i* vowels the original proof gives 39,916,800 complete
histories. The two scans produce 597 candidates and one finished answer,
*ī*. The alternative search does not retain the individual histories.

Run `lake env lean --run tools/IkChain.lean -- --check-all` to compare
the answers and edit counts on all 637 overlapping triples and all
4,459 four-vowel inputs with three initial *ik* vowels. The 12-vowel
test runs the scans and uses the proved factorial formula for the
history count.

There can also be many genuinely different answers. For *k* consecutive
copies of *i i a*, the [block proof](../Panini/Whole/IkBlocks.lean)
gives exactly **2ᵏ** outputs. Each block contributes *ya* or *iya*
independently. The final *a* blocks interaction with the next copy
under these two rules. Adding other vowel rules changes this experiment.

## When must two vowels stay separate?

The [word boundary proof](../Panini/Whole/WordContact.lean) adds a
decision before the two competing substitutions. The caller supplies
the first word after inflection, its analysis, and the next word with
its register and lexical identity. At one close contact, 1.1.11–19
decide whether to protect the last vowel (*pragṛhya*). The test for
6.1.125 uses the position of the actual next vowel. Vedic *āṅ* has
a separate nasalized reading under 6.1.126. Any ordinary junction
outside the two substitution rules passes to another rule family.
The program records this handoff and omits it from the list of
realized outputs.

For the seven ordinary *ik* endings (*i, ī, u, ū, ṛ, ṝ, ḷ*), Lean proves
that **every licensed decision yields a complete junction**. The number
of distinct outputs is three for *uñ* before non-Vedic *iti* and one
for every other input in that domain. The three possibilities are
*viti*, *u iti* and *ū̃ iti*. The last has a nasal long vowel. Vedic
*iti* leaves only *u iti*, as does replacing *uñ* by a different
one-vowel particle pronounced *u* before non-Vedic *iti*.

This uses the separate readings of 1.1.17 and 1.1.18 and the ordinary
dual reading in [Opening](../Panini/Certified/Opening.lean). It does
not infer lexical tags from spelling. The claim covers one boundary,
without pitch, extended vowels or additional metrical exceptions.

Run `lake env lean --run tools/WordContact.lean` for the contrast.
Add `--check-all` to test 546 tagged boundaries, Vedic *āṅ* against
plain *ā* before all 13 vowels and the three *uñ* readings.

## Completing an open o boundary

The [combined derivation](../Panini/Whole/ContinueO.lean) takes the
previous boundary decisions for particles ending in *o* and singular
addresses derived from short *u*. It uses the actual ending and the
identity of the following word. A protected *o* stays in place. The
open branch goes to 6.1.109 or 6.1.78 in the [specialized procedure](../Panini/Whole/ProtectedO.lean).

For every request, including rejected requests, the two procedures
agree on membership of each pair of designation and full spelling.
They can enumerate the results in opposite orders. Two distinct
spellings occur exactly for an admitted singular address before
non-Vedic *iti*. For example, *vāyo iti* and *vāyaviti* are both
available there. Only *vāyaviti* remains for Vedic *iti*.

The input domain and stopping point are those of the specialized
procedure. This covers *iti*, *idam* and *atra*, before any later
loss of *v*. Other kinds of pending boundary still need their own
continuations.

The [order check](../tools/CheckContinueO.lean) proves that one
procedure returns exactly the reverse of the other for every request.
Displaying only the first spelling changes the answer precisely in the
two-spelling case. Run `lake env lean --run tools/CheckContinueO.lean`
for 192 comparison tests including wrong addressees and disconnected
words.

## When does another rule add no new spelling?

The [shortening proof](../Panini/Whole/ShortGrant.lean) extends the
single-boundary calculation for the seven *ik* endings. It retains the
earlier choices and admits shortened hiatus only if the designation
stage offers an ordinary branch. Here *hiatus* means that the two
vowels stay separate. The first vowel takes its short form.

* Rule 6.1.127 requires dissimilar vowels. An *s* marker on the right
  or an obligatory compound blocks this option.
* Rule 6.1.128 allows a short *ṛ* or *ḷ* on the right even for a
  homogeneous pair or an obligatory compound. Long *ṝ* fails this test.

There are two ways of counting a result twice. On the test input
*ī + ṛ*, both rules can grant the same *i ṛ*. On *uñ + iti* the
unprotected branch can optionally yield *u iti*, a spelling already
present on the protected branch. The proof characterizes this latter
collision exactly. It requires *uñ*, non-Vedic *iti*, no *s* marker
and no obligatory compound. Four proposals then give three spellings.

The output keeps both grounds available for inspection. The list of
spellings contains every licensed result exactly once. This proof
uses the project's readings in [Hiatus](../Panini/Certified/Hiatus.lean)
at a single word boundary. The caller supplies markers and compound
status. The preverb exception in 6.1.91, additional Vedic readings
and extended vowels remain outside this calculation.

Run `lake env lean --run tools/ShortGrant.lean` to check 1,092 contexts
and the collision before *iti*.

## Can one edit create a new junction?

The [nominal derivation](../Panini/Whole/DivEdge.lean) starts with an
analyzed word ending in the noun *div*. Rule 6.1.131 replaces its last
*v* with *u*. This exposes *i + u* in *diu*. The program checks the
glide at those two positions and obtains *dyu*. Only then does it read
the final vowel for the next word.

Before *a*, the ordinary change gives *dyva*. The additional
shortening reading gives *dyu a* if the right side has no *s* marker
and the compound is not obligatory. Before *u*, only *dyū* remains.
Before short *ṛ* or *ḷ*, two readings remain even with those restrictions.

Lean proves which inputs reach this stage and which finished spellings
are possible, including the effect of arbitrary earlier members and
material after the next vowel. A [counting proof](../Panini/Whole/ShortGrantCount.lean)
covers all seven *ik* endings. For the *u* derived here there are either
one or two distinct answers. Substituting an already changed *diu*
at the start fails the source check.

This fixes the order of the internal change and the word boundary.
It assumes an analyzed nominal and word end, with preceding members
already settled. The scope limits for optional shortening still apply.
Run `lake env lean --run tools/DivEdge.lean` for 156 contacts, 51 with
two outputs, and 624 rejected changes to the source.

## Can several rules call for the same inserted sound?

The [insertion procedure](../Panini/Whole/SutContact.lean) combines
6.1.135–142. Given the preverb, the root, their sounds, the meanings
and a record of intervening material, it computes the position of
the *s* of *suṭ*. It keeps the reason for each insertion.

At most three rules can apply. Whenever several apply, **all give
the same position and spelling**. For example, a test input with
*upa* and *karoti* carries senses of ornamentation, gathering and
maintenance. Three clauses support a single *s* immediately before
*k*. This is a test of overlapping meanings in the model.

The history of an intervening sound matters. An *a* supplied by the
augment *aṭ* can intervene. An identical *a* classified as unrelated
blocks the procedure. A reduplicated segment can intervene too. The
proof also recovers the actor and purpose restriction used by the
[earlier verse derivation](../Panini/Whole/VerseJoin.lean).

These are licensed insertions before subsequent changes to the
sibilant or a preceding nasal. The analysis and inflected sounds
are supplied. No result means that these six clauses license no
insertion. It leaves other ways of deriving the word open.

Run `lake env lean --run tools/SutContact.lean` for 432 inputs.
Twenty-four admit insertion, with 44 grounds between them.

## Which vowel pairs can sound alike?

The [ordinary junction pass](../Panini/Whole/VowelEdge.lean) handles
all thirteen ordinary vowels on each side. It first checks whether the
word ending must remain in hiatus. It retains an existing *ik* edit
and passes an unresolved contact to the [a and ā](../Panini/Whole/PlainA.lean)
or [ec](../Panini/Whole/PlainEc.lean) procedure. It also checks
[both shortening permissions](../Panini/Whole/VowelShort.lean). Every
authorized decision reaches an output. A [separate proof](../Panini/Whole/VowelAlternatives.lean)
classifies the possible numbers of spellings and retained histories.
One spelling has at most two such histories. This counts decisions
after grouping rules that confer the same designation.

For the [inverse experiment](../Panini/Whole/VowelReader.lean), take
only the resolved sounds, with the two ends of the span known. Supply
no exceptional analysis or protection and allow ordinary shortening.
The 169 pairs yield 253 associations with **150 distinct sequences**.
For example, *e* has five explanations. Either *a* or *ā* can meet
either *i* or *ī*. The fifth possibility is *e* followed by *a*.
Only *ṝ* has nine explanations. Each original vowel could have been
any one of *ṛ*, *ṝ* and *ḷ*, treated here as one family.

| Possible input pairs for one result | Distinct results |
| ---: | ---: |
| 1 | 72 |
| 2 | 69 |
| 4 | 6 |
| 5 | 2 |
| 9 | 1 |

The [data](../reports/vowel-pairs.csv) separate individual sounds with
spaces. Thus *ai* is one diphthong and *a r* contains two sounds.
Lean checks the inverse and the maximum for arbitrary candidate spans.
A [second implementation](../tools/test_vowel_pairs.py) checks every
exported association and the distribution under the same assumptions.
Run `lake env lean --run tools/Vowels.lean` to see the largest groups.
The calculation stops before any later loss of *y* or *v*. It excludes
special roots, suffixes, lexical exceptions and verse overrides.

### What does grammatical number add?

*Phale* can be a nominative or accusative dual or a locative singular.
Before *atra*, the dual keeps the initial *a* while the singular absorbs
it. The [joined reading](../Panini/Whole/VowelDual.lean) distinguishes
the numbers for every following vowel when the stem body and the
following word are known. It cannot distinguish the two dual cases.
The proof derives the dual designation from the affix history.

### Can a new contact make the search run forever?

[VowelChain](../Panini/Whole/VowelChain.lean) takes any finite list of
sound blocks. At each step the program chooses adjacent blocks that
currently meet at vowels, resolves the two exposed sounds and joins the
blocks. It never reopens a settled boundary. A newly exposed consonant
can block a neighboring edit. In this model a run on *n* nonempty blocks
has at most *n − 1* steps for positive *n*. This argument works even
when a rule adds sounds. Every permitted partial history can finish.
These are the untagged contacts of the inverse experiment. The choice
to permit either order at different boundaries is a modeling assumption.

### Does the order of two contacts matter?

Take *i + i + a*. If we start on the left we hear *y a* or *i a*.
If we start on the right we hear *i y a* or *ī a*. The two lists have
no answer in common. In contrast, *a + i + u* gives *a y u* either
way, and starting on the right also allows *e u*. Spaces separate
individual sounds. These examples include the options from 6.1.127
and 6.1.128, which the earlier two-rule experiment leaves out.

[Lean compares the sets of final sounds](../Panini/Whole/VowelCollisions.lean)
for all 13 × 13 × 13 triples of single vowels. It treats the choice of
the first boundary separately from the choice of an edit there.

| Relation between the two sets | Triples |
| --- | ---: |
| Identical | 1,091 |
| Starting on the left gives a proper subset | 84 |
| Starting on the right gives a proper subset | 198 |
| Each has an answer the other lacks and they share an answer | 530 |
| No shared answer | 294 |

With *ai* or *au* in the middle the two sets always agree. Run
`lake env lean --run tools/ContactOrders.lean` to check the examples.
The [full table](../reports/contact-orders.csv) separates alternatives
with a vertical bar. A [Python implementation](../tools/test_contact_orders.py)
recomputes both columns. The result describes the ordinary contact
pass above. It makes no choice about which order the grammar requires.

### How many paths can lead to an answer?

For *n* blocks with *n* positive there are at most **2ⁿ⁻¹ × (n − 1)!**
complete histories. Each move chooses a boundary and one of at most two
edits. The [bound is sharp](../Panini/Whole/VowelBound.lean). Repeat
the sound block *iṣu* any number of times. Each untouched *u + i*
still has two choices after any edits elsewhere. Three such blocks
allow eight histories. Three single *ṛ* blocks allow only seven,
even though both initial contacts have two choices.

Different histories can end alike. A [stack algorithm](../Panini/Whole/VowelOrders.lean)
recovers exactly the distinct terminal block lists for any input.
[Counting sounds](../Panini/Whole/VowelSafety.lean) alone cannot
show progress. Settling *i + a* in hiatus preserves both the number
of sounds and the number of vowels.

The order matters for interpreting a noun too. Suppose we finish the
following blocks before connecting them to *phale*. The sequence
*i + a* can become *y a*. Then we hear *phale ya* for either number.
[VowelEvidence](../Panini/Whole/VowelEvidence.lean) proves an exact
test for this ambiguity for any valid stem body. A possible continuation
must lack an initial vowel, or the possibilities must include both some
sequence and that same sequence with short *a* prefixed.

## Can we tell who sees whom?

Suppose a listener hears *mitre atra paśyataḥ*. Could the two friends
be the ones seeing? Could they be the ones seen? In this constructed
example either answer works. Change just the verb to *paśyati*
(one person sees) and only the object reading survives.

| Noun and adverb after contact | Verb at pause | Possible roles of the overt noun |
| --- | --- | --- |
| *mitre atra* | *paśyati* | Object |
| *mitre atra* | *paśyataḥ* | Agent or object |
| *mitre atra* | *paśyanti* | Object |
| *mitretra* | *paśyataḥ* | Locus |

The spaces in the first column show where the two vowels remain
separate. In the last row the *a* of *atra* disappears after the
locative singular. The listener gets the phones of that entire column
with no word break, plus the verb. A successful reading identifies the
stem body, noun count, adverb, event and grammatical number of the
agent. **A second role is possible exactly when both the noun and the
verb are dual.** Neither the identities of silent participants nor the
exact number of agents in a plural can be read off the forms.

The [case selection](../Panini/Whole/VowelCase.lean) and
[finite verb](../Panini/Whole/VowelVerb.lean) use the same agent
identity and count. The [reader](../Panini/Whole/VowelTail.lean)
works back from the next word, even with an unknown stem.
[VowelClause](../Panini/Whole/VowelClause.lean) proves the exact
ambiguity criterion and constructs a scene for every proposed
reading. [VowelScene](../Panini/Whole/VowelScene.lean) also derives
and identifies the adverb from the place and time choices
[*atra* and *adhunā*](../Panini/Whole/VowelAdverb.lean).

The experiment considers only regular neuter short-*a* stems inflected
to *e*, the three roles shown, the two adverbs and the third-person
active present of seeing, drinking or crossing. It allows other
participants to be silent. These are tests of form. No dictionary,
judgment of plausibility, discourse or accent is used.

### What if even the sound boundaries are missing?

Run `lake env lean --run tools/Clause.lean`. The last two columns in
the table below illustrate two independent sources of ambiguity.

| Input without spaces | Ways to split the stem into phones | Roles per split |
| --- | ---: | ---: |
| *mitreatrapaśyati* | 1 | 1 |
| *mitreatrapaśyataḥ* | 1 | 2 |
| *phaletrapaśyanti* | 2 | 1 |
| *phaleatrapaśyataḥ* | 2 | 2 |

In the last row the stem body *phal* can be read as *ph a l* or
*p h a l*. The alphabet permits both. A lexicon could exclude one.
The two roles are a separate consequence of dual agreement. We
count **four formal analyses** here. They need not correspond to four
plausible meanings.

The [printed reader](../Panini/Whole/VowelPrint.lean) recovers the
verb boundary from the right. The adverb and number then fix the end
of the stem body. It uses precomposed IAST, without spaces, accents
or avagraha. It makes no further edit between the adverb and verb.
In the [body alphabet](../Panini/Whole/BodyCount.lean), *ai*, *au*
and the ten aspirated stop spellings can each be one phone or two.
No two such pairs overlap. If a clause has any reading and its stem
body has *d* such pairs, the exact count is **2ᵈ**, doubled when the
noun and verb are both dual.

[VowelReadings](../Panini/Whole/VowelReadings.lean) proves that
enumeration lists every licensed analysis once and that counting
without enumeration gives the same result. The command prints only
the count above 64 readings. The [test](../tools/Clause.lean)
replays each analysis through the forward grammar and checks a
synthetic input with 2¹⁰⁰¹ readings by counting only. A separate
[Python check](../tools/test_clauses.py) reconstructs all 1,134
readings of 288 test strings. Several strings are deliberately
artificial tests of the encoding.

## What changes across the full short-a paradigm?

Remove the restriction to nouns in *e*. Keep the two adverbs, now
with **all seven cases and three numbers of both regular masculine
and neuter short-*a* nouns**. Take *rāma* in the instrumental
singular. Its suffix *ena* becomes *eṇa* after scanning the stem.
Meeting *adhunā* then gives *rāmeṇādhunā*. The ablative singular
ends in *āt*. Its final consonant voices before the vowel of *atra*,
so the phrase gives *rāmādatra*. The two pause forms of *rāma*
do not license two different forms here.

The [pre-pause derivation](../Panini/Whole/DeclBefore.lean)
passes the affix number and internal spelling to three contact
procedures for [vowels](../Panini/Whole/DeclVowel.lean),
[final s](../Panini/Whole/DeclSibilant.lean) and
[other consonants](../Panini/Whole/DeclStops.lean).
The [combined program](../Panini/Whole/DeclContact.lean)
agrees with a [separate table](../Panini/Whole/DeclCode.lean)
for every admitted input. Each cell has one or two spellings at this
stage. For example, masculine nominative plural *devās* yields
*devāyatra* and *devāatra*. This comparison stops before any further
processing of the joined result.

For either adverb, all 21 cells of one known stem yield
[18 distinct masculine spellings or 16 neuter spellings](../Panini/Whole/DeclFixed.lean).
Given the stem and gender, every output identifies its grammatical
number. The possible cases are exactly those remaining after taking
the analysis at pause and removing readings with a different number.
This changes the list only for neuter *e*.

### Can a different stem hide the number?

Yes. Without a headword, *devebhyotra* can be split as *dev + ebhyo + tra*
or *devebhy + o + tra*. The first allows a dative or ablative plural.
The second allows a masculine nominative singular. The longer proposed
headword *devebhya* is a **synthetic test** of the permissive spelling
check. No lexical entry is asserted.

This [shift by *ebhy*](../Panini/Whole/DeclAmbiguity.lean) is the
only way to move the stem boundary or change number while keeping the
same observed spelling in this experiment. In fact, two readings that
share even one output agree on their full lists of alternatives.
The [inverse proof](../Panini/Whole/DeclReading.lean) supplies actual
inflection and contact derivations for every [candidate](../Panini/Whole/DeclParse.lean)
without assuming a dictionary or an upper bound on the number of people
or objects. The counts here distinguish stem spellings. They do not
count the ways to divide a spelling into phones.

Try `lake env lean --run tools/Declension.lean -- devebhyotra phaletra phaleatra`.
The [counting proof](../Panini/Whole/DeclMultiplicity.lean) finds
every possible number of readings from zero through six. **Exactly
five** means the stem boundary is ambiguous. Four readings come from
the shorter base and one from the longer. Six arise at a single cut,
where instrumental, dative and ablative dual each allow both genders.
The [independent check](../tools/test_declension.py) tries every
nonempty prefix. It compares 1,008 forward requests and 1,161 readings
of 503 strings, including 25 with two candidate stems.

### What does the surrounding grammar settle?

With a known headword and one of the fifteen grounds in
[CellEvidence](../Panini/Whole/CellEvidenceGate.lean), the ambiguity
can already be narrower at pause. For those grounds the adverb
preserves exactly the list of admitted cells. Only two pairs of cases
can remain, both in the dual. One is instrumental and ablative,
the other genitive and locative. [The proof](../Panini/Whole/DeclEvidence.lean)
exhibits derivations of both pairs.

In a separate experiment, take one of six ordinary event roles and
add the active verb used earlier. [DeclParty](../Panini/Whole/DeclParty.lean)
calculates the case from the participant and prior expression. This
plan excludes the genitive. A nominative has to agree with the verb.
Consequently *devebhyotra* admits all five readings with *paśyati*
but only the four plural readings with *paśyataḥ* or *paśyanti*.
For **any dual or plural verb** in this test, the complete unspaced
text determines the stem spelling and noun number, even without
the gender or a dictionary. [DeclClause](../Panini/Whole/DeclClause.lean)
checks the correspondence with concrete scenes and the exact condition
under which the longer spelling is possible.

For this one-argument experiment, [DeclSpectrum](../Panini/Whole/DeclSpectrum.lean)
gives all possible numbers of readings of the complete printed clause.
The list is 0, 1, 2, 3, 5 and 6 with a singular verb. It is 0, 1, 2, 4
and 6 with a dual or plural verb. Zero means the reader rejects the text.
The [comparison with the earlier reader](../Panini/Whole/DeclRefine.lean)
also isolates a difference in alphabets. The general stem checker accepts
*ṃ*. In the three shared neuter cells, the earlier phone reader can
recover a spelling precisely when the base excludes *ṃ*.

## How does a whole list of arguments fit together?

All three ending procedures can take a short *a* followed by **any
sequence of supported phones**. Each procedure proves why it can leave
that sequence intact. See [vowels](../Panini/Whole/DeclOpenVowel.lean),
[final *s*](../Panini/Whole/DeclOpenS.lean) and
[other consonants](../Panini/Whole/DeclOpenStops.lean).
The [combined proof](../Panini/Whole/DeclOpen.lean) uses an actual
count and case assignment to choose the ending.

[DeclLine](../Panini/Whole/DeclLine.lean) takes a nonempty list of
nominal mentions, one of the two adverbs and a verb at pause. Every
noun after the first must begin in short *a*. It works from right
to left. When the next junction needs phones, the program
[chooses a segmentation](../Panini/Whole/DeclPhones.lean) of the
remainder through the adverb. The verb at pause is appended separately.
All permitted ways of dividing that
material into phones give the same remaining text. The analysis of
the contact still matters.

The proof covers any finite number of mentions. Each valid partial
spelling can be extended by the next valid noun. The same agent
controls the active verb throughout. At this level the identities of
nonagents are checked against the agent separately. The grammar does
not decide discourse identity, the plausibility of an event, how many
arguments a predicate takes or which word order to prefer.

## Does joining the nouns hide the agent?

Keep *rāma* and *aśva* in that order. Assume both are masculine and
singular. In the model, *rāmośvamatrapaśyati* makes the first the
agent. Switch the roles and the text changes to *rāmamaśvotrapaśyati*.
Make both dual and *rāmāvaśvāvatrapaśyataḥ* permits both readings.
[DeclPair](../Panini/Whole/DeclPair.lean) proves exactly when this
happens for a valid pair with known stems, genders and numbers.
The two must both be dual, or both be neuter with the same grammatical
number. If one spelling works both ways, every licensed spelling does.

Even a complete account of the possible spellings can miss an error
in the input. Suppose two mentions refer to the same group. A group
of three and a group of four trigger the same plural endings.
In [DeclIdentity](../Panini/Whole/DeclIdentity.lean), both choices
produce *devānamarānatrapaśyati* before checking identity. The check
requires one population per participant throughout the line. It
accepts three and three, and points to the conflicting mentions for
three and four.

## How much can a reader recover without spaces?

In the forward direction, a valid fixed line has exactly **2ᵈ**
spellings. Count one toward *d* for each plural nominative, plural
locative or neuter plural accusative. [DeclProduct](../Panini/Whole/DeclProduct.lean)
proves that none of these combinations collapse to the same text.

Now give [the reader](../Panini/Whole/DeclListen.lean) only the
unspaced text. It recovers the verb and adverb, then tries cuts in
the remaining text without knowing the number of nouns. A reading
records stems, genders, roles and grammatical numbers. It forgets
individual identities and exact plural counts. [DeclInverse](../Panini/Whole/DeclInverse.lean)
proves both directions for a present event. Every returned reading
can be realized by a consistent assignment of participants. Every
valid input gives a reading on the list, once.

[DeclFast](../Panini/Whole/DeclFast.lean) counts the readings and
retrieves any one by its zero-based index. Both answers agree with
listing them all. For *L* remaining characters the counting table
scans *L(L + 1)/2* spans. This counts calls to the local scanner.
The cost of one call depends on the length of the span.

For **n + 2** remaining characters, there are at most **2 × 3ⁿ**
different readings. [The proof](../Panini/Whole/DeclBound.lean)
puts one digit beside each character. The first digit is fixed,
each interior digit has three choices and the last has two. Working
backwards, the text and digits uniquely recover a reading.
[A family of examples](../Panini/Whole/DeclEcho.lean) reaches this
bound at every length. Start with *t* and repeat *e* one or more
times. For example, *teeetrapaśyati* has 18 readings. This deliberately
tests the limits of a reader that accepts synthetic stems. It says
little about the frequency of ambiguity in Sanskrit texts.

Can a very different spelling tie that record?
[DeclExtremal](../Panini/Whole/DeclExtremal.lean) shows that only
the first character can vary. Any character from the stem alphabet
works there. Every subsequent character must be *e*. To see why,
attaining the bound requires using every possible digit string.
Two of those strings [force a final *e*](../Panini/Whole/DeclLast.lean).
Now take any shorter code and append a 1. Its last noun must consume
exactly that final *e*. Removing it shows that every shorter code
still works for the prefix. Repeat down to two characters.

Try the reader from the project root. The second argument is an
index starting at zero. The program checks that the selected
analysis can generate the input again.

```sh
lake env lean --run tools/Listen.lean -- rāmośvamatrapaśyati 0
lake env lean --run tools/Listen.lean -- teeetrapaśyati 17
```

The [independent count check](../tools/test_listen.py) builds
inflections and counts paths from left to right. It also checks
the endpoints of a synthetic example with 41 copies of *e*.
Its 24,315,330,918,113,857,602 readings exceed the range of an
unsigned 64-bit counter.

## What happens when the reader knows the vocabulary?

Give the reader *rāmāvaśvāvatrapaśyataḥ*. Without a dictionary,
the reader finds six analyses. Supply only masculine *rāma* and
*aśva* and four remain. The dual endings allow each word to be
either agent or object. Require one of each and there are two
readings. To see the second one, run

```sh
lake env lean --run tools/Listen.lean -- --pair rāmāvaśvāvatrapaśyataḥ 1 rāma:m aśva:m
```

Use `--book` to restrict only the vocabulary. Use `--core` to require
one agent and one object while allowing other roles. In the test
*rāmośvamambareṇātrapaśyati*, adding neuter *ambara* to the two
entries leaves a reading with an instrument. A strict pair would
exclude it. These options express evidence supplied by the caller.
The grammar does not require every speaker to mention both parties.

* [DeclLexicon](../Panini/Whole/DeclLexicon.lean) restores the
  initial and final vowels before looking up a noun and its gender.
  Duplicate entries do not create additional readings.
* [DeclQuery](../Panini/Whole/DeclQuery.lean) accepts any finite
  machine that tests each successive noun. The counting table remembers
  the state of this test. Retrieving an answer by its position gives
  exactly the same result as listing all readings, then discarding
  those that fail the test.
* [DeclReplay](../Panini/Whole/DeclReplay.lean) checks a proposed
  interpretation against a reading. Plural counts may change as long
  as the assigned number and all identity constraints still hold.
* [DeclProgram](../Panini/Whole/DeclProgram.lean) proves that a
  successful interpretation picks out exactly one position in the
  restricted list. Every returned reading has a witness that
  derives the text in **every order** of the nominal junctions.

The last statement uses [DeclAgenda](../Panini/Whole/DeclAgenda.lean).
Each step chooses one unfinished noun and reads the current material
to its right. A pending noun contributes its stored body plus the
thematic *a*. The initial short *a* needed by its left neighbour
is reserved throughout. Each step finishes exactly one position.
Any valid partial history can finish in any order of the remaining
positions. This argument relies on stable onsets. It does not resolve
the order of changes that create or destroy a later rule's input.

## Which nouns can be derived from an earlier lexical analysis?

We can replace a supplied word list with the
[28 headwords](../Panini/Whole/FordCatalog.lean) from the instrument
and locus study. Use the ordinary masculine paradigm for each,
as in that study. [DeclOrigins](../Panini/Whole/DeclOrigins.lean)
checks that every admitted headword has at least one source.
Adding the river reading of 3.3.120 leaves this vocabulary unchanged.
For each mention of *avatāra* it adds a third possible lexical origin
to the two already present. If the reading contains *k* such mentions,
they contribute **2ᵏ** or **3ᵏ** choices to the number of histories.
Other headwords contribute the same factor under both policies.
This count lets each mention have independent evidence.

## What does the 28-word vocabulary settle?

Only *adhyāya*, *avatāra* and *avastāra* can follow the first noun.
Within this inventory, two successful readings of the same unspaced
text have the **same ordered headwords and grammatical numbers**.
They even agree on the cuts and the endings after contact. The proof
allows different numbers of nouns at the outset. It uses the
[possible beginnings of the next noun](../Panini/Whole/DeclBorder.lean)
to rule out false cuts, then [repeats the argument](../Panini/Whole/DeclRecover.lean)
until the whole text is accounted for. The separate
[Python test](../tools/test_borders.py) checks 448 possible initial
spans and 48 later spans, including 127 strict prefix comparisons.

The roles can still differ. Three observed endings account for all
the alternatives in this inventory.

| Ending after contact | Possible roles |
| --- | --- |
| *ābhyāma* | Instrument, recipient or source |
| *ebhyo* | Recipient or source |
| *āva* | Agent or object with a dual verb, otherwise object |

Every other successful cut has one role. [DeclRoles](../Panini/Whole/DeclRoles.lean)
checks the local cases. [DeclGrid](../Panini/Whole/DeclGrid.lean)
shows that all combinations survive the unrestricted role test.
Consequently, requiring exactly one overt agent and one overt object
keeps **all, half or none** of the readings. If a reading survives,
at most two positions can offer a choice of agent or object. With
one such choice only one assignment works. With two, two of the
four assignments work. The other roles are unaffected.
The table counts role sequences before assigning participants.

| Constructed input | Before | After |
| --- | ---: | ---: |
| *rāmovatārotrapaśyati* | 1 | 0 |
| *rāmovatāramatrapaśyati* | 1 | 1 |
| *rāmāvavatārāvatrapaśyataḥ* | 4 | 2 |
| *rāmāvavatārāvadhyāyābhyāmatrapaśyataḥ* | 12 | 6 |

When the reader has only a supplied collection of lexical analyses,
[DeclSupply](../Panini/Whole/DeclSupply.lean) checks the evidence for
each recovered entry. This keeps the entire list or rejects it.
The river reading can change the list only when the recovered nouns
include *avatāra*, the pool supplies the river interpretation without
a conventional name for that stem, and all other mentions also have
the required support.

### A single extra entry changes the answer

The guarantee about the cuts depends on the vocabulary. Add the
synthetic masculine headword *amadhyāya*. The same text now has
two analyses even if we require an object and an agent.

| Division before the adverb tail and verb | First headword, object | Second headword, agent |
| --- | --- | --- |
| *ākhānama · dhyāyo* | *ākhāna*, singular | *adhyāya*, singular |
| *ākhāna · madhyāyo* | *ākha*, plural | *amadhyāya*, singular |

Both give *ākhānamadhyāyotrapaśyati*. Only the first works with
the original vocabulary. [DeclLimit](../Panini/Whole/DeclLimit.lean)
proves the collision under any contact order. Allowing extra locative
mentions gives infinitely many longer examples. This is a test of
the vocabulary assumption. We have no attestation for the added entry.

### Two links across three clauses

[DeclFollow](../Panini/Whole/DeclFollow.lean) extends the earlier
[journey and sighting](../Panini/Whole/TripFord.lean) by a third
unspaced clause. A participant in the journey is the observer in the
second clause. The first mention in the third must use the same name for the
singular participant seen in the second clause. The third role is
open. In the constructed test the earlier object is *avatāra*.
Both *avatārovastāramatrapaśyati* and *avastārovatāramatrapaśyati*
work in isolation. Only the first satisfies the link. The check
shares the lexical evidence and the participant across clauses.
It imposes no chronological relation between the events.

## Can the roles come from the event itself?

[DeclGround](../Panini/Whole/DeclGround.lean) starts with participants,
control relations, rankings of goals and assistance, recorded effects,
reference examples and locations. A participant can be a foremost
goal of the actor. Even an unintended participant can qualify as an
object if the effect on it matches the effect on a foremost goal in
a reference event of the same kind. That object can in turn supply
evidence for a location. The caller supplies the observations and
rankings. The procedure determines which proposals they justify.

[DeclIntent](../Panini/Whole/DeclIntent.lean) takes the active actor,
an ordered list of groups and candidate names for each. It derives
roles before asking for cases. Each returned assignment can produce
the text and every licensed assignment can be retrieved by an index.
The result covers the ordinary agent, object, instrument and locus.
It retains competing readings independently. It leaves recipient,
source, special promotions and the truth of the supplied evidence open.

Run `lake env lean --run tools/Intent.lean` to see the role choices.
For example, the object in *rāmośvamavatāretrapaśyati* qualifies
through a recorded effect on a reference goal. The same object
supplies the evidence for the location. Remove that reference
effect and this constructed input has no analysis.

## Can the reader identify the participants?

Give the program a roster of possible participants, their populations
and names, facts about the event, the time, adverb and overt role test.
Withhold the actor, which participants were mentioned, how often,
and in what order. An eligible actor is a listed participant with no
incoming control relation. The unrestricted plan permits an unmentioned
actor. [DeclRosterExact](../Panini/Whole/DeclRosterExact.lean)
proves that the indexed reader agrees with generation for every
finite list of mentions. The same controller and complete assignment
cannot occupy two indices. The program can return one assignment
without listing the others.

In the 28-word inventory, suppose no name refers to two different
participants. Require exactly one overt agent and one overt object
and allow additional instruments and locations. There are
[at most two complete assignments](../Panini/Whole/DeclTwo.lean).
Two require a dual verb and exactly two direct-case positions
contributing *āva*. The event facts can still exclude a candidate.
In particular, this reader has no recipient or source proposals.
In this four-role analysis *ebhyo* is unavailable and *ābhyāma*
retains only the instrumental.

The bound also depends on names being unshared. The dual
*rāmāvavatārāvatrapaśyataḥ* can have two different controllers when
the names are unshared. With shared names even the singular
*rāmovatāramatrapaśyati* can have arbitrarily many interpretations.
In [one family of event descriptions](../Panini/Whole/DeclShared.lean)
there are *k* possible referents for *rāma* and *l* for *avatāra*.
The case endings settle the roles, but each of the **k × l** choices
of who those words refer to gives a distinct interpretation.

## Can the text reveal which rule has priority?

Suppose one participant qualifies both as the means of an action and
as its location. In a constructed test with the name *rāma*, choosing
the instrumental gives *rāmeṇātrapaśyati*. Choosing the locative gives
*rāmetrapaśyati*. The spelling tells us which rule won this contest.
Can enough such observations tell us the whole priority order?

In [this experiment](../Panini/Whole/DeclOrders.lean), four rules can
compete for a single designation at one position. We try all 24 strict
orders. Each order uses the same event, vocabulary, morphology and
contact rules.

| Letter | Rule | Proposal in this reading |
| --- | --- | --- |
| I | 1.4.42 | Instrument |
| L | 1.4.45 | Location |
| D | 1.4.49 | Object with a positive, highest goal rank |
| U | 1.4.50 | Incidental object with rank zero and a matching effect |

**The 24 orders produce 18 distinguishable behaviors.** D and U cannot
apply to the same participant together. If they are neighbors in the
order, swapping them changes nothing. If another rule lies between
them, we can test it against D or U separately. These adjacent swaps
explain every indistinguishable pair. Twelve orders stand alone and
the other twelve form six pairs.

[DeclProfile](../Panini/Whole/DeclProfile.lean) proves that exactly 13
sets of proposals can arise at a position, including no proposal and
the agent alone. It constructs an event for each. In the branch where
a single designation must win, [DeclPriority](../Panini/Whole/DeclPriority.lean)
uses 1.4.1 and 1.4.2 under the independent-scope reading. With the
later rule preferred, the order is U, D, L, I. The actor is handled
separately by 1.4.54. We compute proposals once from the supplied facts.
For example, a potential object can support a location even if it
later loses its own contest.

[DeclResolve](../Panini/Whole/DeclResolve.lean) proves that the indexed
reader returns precisely the derivable analyses in which each chosen
role beats its competitors. It also proves that two orders give the
same **sets of strings** on every generation request if and only if
they agree on [five one-noun tests](../Panini/Whole/DeclProbe.lean).
This includes requests with arbitrarily many mentions.

### Five yes or no questions

Give the reader the event and a spelling. Ask only whether the reader
finds any analysis. In each row the two letters give the only competing
proposals for the named participant. The verb's actor is unspoken.

| Competing proposals | Does the reader accept this spelling? | What a yes means |
| --- | --- | --- |
| I and L | *rāmeṇātrapaśyati* | I wins over L |
| I and D | *rāmeṇātrapaśyati* | I wins over D |
| I and U | *rāmeṇātrapaśyati* | I wins over U |
| L and D | *rāmetrapaśyati* | L wins over D |
| L and U | *rāmetrapaśyati* | L wins over U |

[DeclQuestions](../Panini/Whole/DeclQuestions.lean) proves that these
five answers determine the output behavior, and that four binary
questions cannot always suffice. Even if each question depends on the
previous replies, four answers can distinguish at most 16 possibilities.
Counting binary questions says nothing about how many full sentences
are needed when the entire response is visible.

### One longer answer

If we can see a complete generated string, one question is enough.
[DeclOne](../Panini/Whole/DeclOne.lean) puts the five conflicts in
the same event. The first participant is named *rāma*, and four
different participants share the name *avatāra*. The same unspoken
actor controls the verb throughout. With the catalog order the result
is *rāmevatāramavatāramavatāramavatāramatrapaśyati*. Giving I priority
over L while leaving both object rules above them changes the beginning
to *rāmeṇāvatāram…*.

For each order this request has one string under every valid schedule.
Across the 24 orders the strings distinguish all 18 behaviors. The
five noun positions are necessary even across a fixed collection of
shorter requests. Omit any one of the five conflicts and there are
two orders that agree on every remaining position but differ on the
missing conflict.

[DeclPrune](../Panini/Whole/DeclPrune.lean) checks that we can resolve
roles before enumerating complete sequences of names. In the example
this reduces 32 candidate sequences to one. For arbitrary requests,
both methods retain exactly the same analyses and spellings.

Run `lake env lean --run tools/RoleOrders.lean` to see the orders
grouped by their replies. The [Python check](../tools/test_role_orders.py)
reconstructs all 24 orders and compares predictions with generated
strings and 1,248 reader decisions.

These are constructed events. The alternative orders test what can be
learned from the output. They carry no attribution to grammatical schools.
The experiment excludes co-designations, special promotions and vetoes,
and changes to the evidence while resolving conflicts.

## What if only the winning objects can support a location?

The preceding experiment used every proposed object as a possible bearer
of the action. A stricter reading allows an object to support a location
only if the object designation wins. Now two choices can depend on one
another. The actor, other principals, goal ranks and support edges stay
fixed, including facts about participants who are never mentioned.

[DeclFeedback](../Panini/Whole/DeclFeedback.lean) proves that the catalog
order gives **exactly the same readings** under both interpretations,
on every event in this model. Both object rules beat both other rules.
Every object candidate therefore stays an object, so no location loses
its evidence.

[DeclCycle](../Panini/Whole/DeclCycle.lean) gives the complete comparison
for the 24 orders. The counts below are disjoint.

| Orders | Priority condition | Result under the stricter reading |
| ---: | --- | --- |
| 4 | D and U both precede I and L | Always agrees with the candidate calculation |
| 4 | Both precede L, but at least one follows I | Always has a unique solution, which can differ |
| 16 | At least one of D and U follows L | Some graphs have no consistent assignment |

For the middle four, a participant can lose the object role to the
instrument. A second participant then loses the only evidence for a
location. One edge is enough. For the last sixteen, take three controlled
participants that all qualify for the same type of object. A supports B,
B supports C, and C supports A. Each becomes an object exactly when
its predecessor does not. Alternating yes and no around this triangle
cannot work. These are mathematical tests of the admitted event graphs.
The triangle makes no claim about attested Sanskrit.

For the eight orders that always have a solution,
[DeclSettle](../Panini/Whole/DeclSettle.lean) lets us reconsider one
participant at a time. Start from any guesses. Visit every participant
once or more, then do that again in any order. The first pass settles
the objects. The second settles every remaining role. Extra visits
cannot change the answers. Even in the catalog order a location
visited before its supporting object can need the second pass.

We can also start with no roles and repeatedly pick **any** participant
whose current label needs changing. [DeclChanges](../Panini/Whole/DeclChanges.lean)
proves that at most **2n actual changes** are possible for a roster of
*n* entries. A winning object never loses that role. A location can
therefore become available but cannot disappear. Once a role has been
written it can need at most one correction. Idle visits do not count.
The executable procedure records the participant changed at each step.

## Is it enough to check each mention separately?

No. In [this constructed event](../Panini/Whole/DeclCoupled.lean), two
possible objects support each other as locations. Give the location
rule priority over both object rules. Exactly one person can then be
the object. The other must be the location.

| First noun | Second noun | Each word possible separately | One assignment for both |
| --- | --- | --- | --- |
| Accusative | Accusative | Yes | No |
| Accusative | Locative | Yes | Yes |
| Locative | Accusative | Yes | Yes |
| Locative | Locative | Yes | No |

These four tests generate and reread unspaced strings in the model.
A fifth test mentions only the actor. Both assignments then give the
same visible reading. Replace the two-way link with the triangle above
and that same actor-only text has no reading. The graph of the
unmentioned participants is doing all the work.

[DeclEquilibria](../Panini/Whole/DeclEquilibria.lean) solves the
simultaneous equations for any of the 24 rankings. Start by treating
no one as a certain object and everyone as a possible one. Allowing
more objects adds potential support for locations, so it can only
reduce the set of winners for the object role. This gives successively
tighter bounds. The solver tries the unresolved choices and checks
each against the original equations. It returns each consistent set
exactly once, even with cycles or repeated identifiers. In the worst
case it may try exponentially many choices.

[DeclJoint](../Panini/Whole/DeclJoint.lean) keeps a proposed reading
if one solution accounts for all its mentions together. The number
of rounds spent tightening the bounds cannot change any answer or
its position. The catalog order reproduces the earlier reader exactly.

## Can the third clause tell us who was seen?

[DeclStory](../Panini/Whole/DeclStory.lean) replaces the free exchange
of identities in the earlier three-clause experiment with an explicit
event roster. It checks the actual person or group as well as the name.
[DeclInfer](../Panini/Whole/DeclInfer.lean) then removes the sighting's
patient from the input. Here is a test in which the spelling never changes.

| Observation | Text |
| --- | --- |
| Journey | *gomatīpprakṛtyabhojaṃbhojav̐vrajati* |
| Sighting | *gomattyavatārampaśyati* |
| Third clause | *avatārovastāramatrapaśyati* |

Participants 7 and 8 both carry the name *avatāra*. Either could be
the actor in the third clause. Its first mention must be the participant
seen in the second clause. The earlier journey and sighting share one
traveler, and in this reading the observer cannot also be the person seen.

| Evidence for the traveler | Possible people seen |
| --- | --- |
| 4 | 7 or 8 |
| 7 | 8 |
| 8 | 7 |

There is a general test behind these examples. Take any two successful
readings of the same input. Keep the traveler and episode count from
the first. Take the person seen and the entire third-clause reading
from the second. The combination works **exactly when the traveler
and the person seen are different**. The proof keeps the earlier journey
itself, including its schedule. It also checks that the new clause can
be generated in every permissible order of its nominal contacts, and
that every sequence of role changes run to completion gives its roles.

Run `lake env lean --run tools/Story.lean` to see how the possible
identities change. In the combined example there are three possible
travelers (4, 7 and 8) and two readings of the last line. Of the six
pairs, two would make the traveler and the person seen identical.
That leaves **four reports**.

[DeclFactor](../Panini/Whole/DeclFactor.lean) proves this counting rule
for any traveler list and any number of eligible last-line readings.
Multiply the two counts, then subtract one for each reading whose first
participant is among the possible travelers. A direct lookup can skip
whole blocks of pairs. [DeclUnique](../Panini/Whole/DeclUnique.lean)
proves that each report has a unique index. A report retains a range
of possible episode counts, which may be unbounded. The number of
reports counts neither the individual episode histories nor the possible
orders in which the role rules ran.

### When is the final actor unique?

A name can belong to more than one group. Suppose the name **together
with its grammatical number** identifies at most one group on the roster.
A singular and a dual may share *avatāra*. Populations of three and four
are both plural, so a shared name in that case fails the test.

Under this condition [DeclReferents](../Panini/Whole/DeclReferents.lean)
shows that the ordered sequence of groups is fixed by the third line.
Given the traveler and final controller there is at most one report.
What if only the traveler is known?

* With just one overt agent and one overt object,
  [at most one report](../Panini/Whole/DeclAnchored.lean) survives.
  The earlier sighting forces a singular first mention. The potential
  interchange of agent and object requires two duals.
* Allow additional instruments and locations and
  [at most two reports](../Panini/Whole/DeclLastActor.lean) survive.
  The bound is attained. In the constructed line
  *avatāreṇāvatārāvavastārāvatrapaśyataḥ*, participant 7 from the
  sighting is now an instrument. The two duals can exchange roles.
  Either group 8 sees group 9 or group 9 sees group 8. The roster,
  all three texts and the traveler are the same in both readings.

## Where can the river exception be heard?

The [two readings of 3.3.120](connected-readings.md#a-river-crossing)
differ over whether an analysis of *avatāra* as a river crossing needs
evidence that it is a conventional name. Give every clause the same
pool of lexical analyses. For the three-clause reader, changing from
the broader to the stricter reading [either preserves the complete list
of reports in order or removes all of it](../Panini/Whole/DeclRiver.lean).
If a report exists under the broader reading, the stricter one removes it
exactly when both of these conditions hold.

* The pool supplies the river exception and lacks a conventional name
  for *avatāra*.
* One of the recovered headwords of the final clause is *avatāra*.

Every successful reading agrees on the headwords of that clause. Its
first noun is also the object of the sighting. These facts make a test
of any one report sufficient, even with ambiguous roles or names.

[DeclRiverScope](../Panini/Whole/DeclRiverScope.lean) goes further.
What if we allow the exception separately in the two clauses? In the
first test the sighting and the final clause both name *avatāra*.
In the second, the sighting names *avastāra*, and *avatāra* occurs
only at the next position of the final clause.

| Allow the exception in the sighting | Allow it in the final clause | First test accepted | Second test accepted |
| --- | --- | --- | --- |
| No | No | No | No |
| Yes | No | No | No |
| No | Yes | No | Yes |
| Yes | Yes | Yes | Yes |

The first two settings agree on **every input** to this reader.
A strict check of the repeated headword in the final clause already
requires the lexical evidence that would be required in the sighting.
The two tests distinguish every other pair of settings. In a separate
control, adding a conventional name makes both readings accept the
same two reports. These switches are an experiment on the assumptions
of the model.

## Can we keep adding clauses?

[DeclChain](../Panini/Whole/DeclChain.lean) takes the journey and sighting
and any positive number of additional lines. Each new line has its own
event, time, roster and test for overt roles. All share the same pool
of lexical analyses. Here we impose one extra condition. When another
line follows, exactly one object must be mentioned. That participant or
group must be named first in the next line under the same headword.
The comparison restores the initial *a* involved in a contact.

This is a constraint on the constructed examples. It leaves other
participants and the temporal order between lines open. The terminal
line need not provide another object.

### How many readings can survive every link?

In [one family](../Panini/Whole/DeclRelay.lean), participants 7 and 8
share the name *avatāra*. Participant 9 is named *avastāra*. First,
either 7 or 8 sees 9. Then 9 sees either 7 or 8, and that person must
be the next to see 9. The last two lines can repeat any number of times.

| Total clauses including the journey and sighting | Distinct reports |
| ---: | ---: |
| 3 | 2 |
| 5 | 4 |
| 7 | 8 |
| 9 | 16 |
| 131 | 36,893,488,147,419,103,232 |

After *n* extra pairs the count is exactly **2^(n + 1)**. This identity
is proved for every natural *n*. It counts choices of referents. Each
report still carries the interval of possible episode counts.

[DeclChainIndex](../Panini/Whole/DeclChainIndex.lean) stores how many
continuations each local reading has. It uses these counts to skip
whole blocks when retrieving a report. Local alternatives for a line
and the initial three-clause reports are still enumerated. Lean proves
that the index agrees with full enumeration at every position, including
out-of-range positions.

Run `lake env lean --run tools/Linked.lean` for a short demonstration.
With `-- --check-all`, the test compares every report through nine
clauses with enumeration. For 131 clauses it checks six positions
against the binary choices of referents and tests both upper boundaries.

## Can one late noun change every reading?

[DeclChainRiver](../Panini/Whole/DeclChainRiver.lean) extends the
test for 3.3.120 to any finite sequence of these linked clauses.
Take **one** successful report from the broader reading. If the pool
licenses the river exception without supplying a conventional name
and the report contains the headword *avatāra* anywhere from the
third clause onward, the stricter reading has zero reports.
Otherwise the counts and every indexed answer agree. The object of
the second clause is covered because it also opens the third.

The reason is local to each text. Even if its participants and roles
are ambiguous, the recovered sequence of headwords is fixed. Every
report therefore faces the same lexical test on each line. This
conclusion relies on this vocabulary and these rules for reading a
clause. It need not hold with additional ambiguous headwords.

[DeclDelay](../Panini/Whole/DeclDelay.lean) gives two sequences of
the same length. They share the journey, the sighting and every later
clause except the last. In that last clause only the object name
changes. The two names are *avastāra* and *avatāra*. With *n* pairs
of intervening clauses the broader reading gives 2^(n + 1) reports for
each text. The stricter one keeps them all for the first text and
none for the second. No fixed opening sample suffices to decide which
outcome to expect, even given the total length and the broader count.
This is a limit on reading a prefix. A reader can still scan each
clause once to check for that headword.

## Does following a longer story reveal more about priority?

[DeclJointPath](../Panini/Whole/DeclJointPath.lean) uses a single
ranking in all events after the sighting. Within each event, a single
consistent solution must cover all mentions. The role of a person
can change between events. The journey, the sighting and the choice
of lexical policy are treated as before.

The observer can ask whether **any** report survives. Even with
cycles, unmentioned participants and arbitrarily many linked clauses,
the 24 candidate orders give [exactly 18 different behaviors](../Panini/Whole/DeclJointOrders.lean).
Two distinct orders agree on all these observations exactly when one
swaps the adjacent desired and incidental object provisions of the
other. If they agree, every count and indexed answer also agrees.

Five yes-or-no questions suffice, and even an adaptive strategy
cannot always use fewer. Keep the initial journey and sighting fixed.
In the third clause, give the named participant two competing roles
and ask if the form associated with the first one is accepted. Use
the five comparisons IL, ID, IU, LD and LU from the earlier experiment.
The answers select a representative that works on every future linked
input in the model. This is an identification result for the specified
set of alternative orders. It does not select a historical interpretation.

Run `lake env lean --run tools/Simultaneous.lean` for the two-way
and three-way support examples. The full check compares the solver
against an independent enumeration of all eight object sets for
three people. The test varies the nine possible directed support
edges, including self-links, and all 24 orders. Participants 1 and 3
have a desired object proposal. Participant 2 has an incidental one.
Participant 3 also has an instrument proposal.

| Consistent object sets | Cases out of 12,288 |
| ---: | ---: |
| 0 | 3,022 |
| 1 | 8,996 |
| 2 | 267 |
| 3 | 3 |

The three cases with three solutions share one graph. Every pair
supports each other, and nobody supports themselves. The orders
are LUDI, LDUI and LDIU, highest priority first. Each of the three
people can be the sole object. These are exhaustive test counts for
this particular assignment of proposals and three people.

## Can an earlier answer save a question?

Suppose we can give the reader an event description and linked
unspaced texts. It tells us only whether **any** complete report
survives. We want to predict its answers on every future input.
Three choices are hidden.

* One of 24 rankings of the instrument, location and two object rules.
* Whether to allow the river exception at the sighting.
* Whether to allow it in all later events.

The [combined reader](../Panini/Whole/DeclIntervention.lean) has
96 settings. They give exactly **54 distinguishable behaviors**.
The 24 rankings reduce to 18. The four lexical settings reduce to three
because the sighted object must be mentioned again. If the repeated
name needs conventional evidence at that later mention, permitting
the exception only at the sighting cannot help.

| How the tests are chosen | Fewest yes-or-no questions in the worst case |
| --- | ---: |
| Fix every test before seeing any response | 7 |
| Choose the next test after seeing each response | 6 |

**Why seven fixed tests?** Consider every possible test, including
arbitrarily long texts. If some ranking passes it under the strict
policy, [the headwords of that reading](../Panini/Whole/DeclScopeChoice.lean)
make this test insensitive to both lexical switches for every ranking.
All other tests fail under the strict policy regardless of ranking.
The first group needs at least five questions to distinguish 18 ranking
behaviors under the strict policy. The second needs at least two to
separate three lexical behaviors with the order fixed. The groups are
disjoint. [Seven actual tests](../Panini/Whole/DeclFixedTests.lean)
attain this bound.

The [same lower bound](../Panini/Whole/DeclReportTests.lean) holds
even if a question can ask **any yes-or-no property of the whole set
of readings for one input**. For example, it can ask whether a particular
sequence of actors fits the pitch evidence. In the first group of tests
the entire set of reports stays unchanged when we vary lexical policy
at a fixed ranking. In the second group every ranking gives the empty
set under the strict policy. Changing the property we ask about cannot
remove that split. Each question still concerns one linked input and
the order in which readings are listed carries no information.

**Why six adaptively?** Five binary answers can distinguish at most
32 behaviors. The [six-level tree](../Panini/Whole/DeclAdaptive.lean)
first asks whether the desired object beats the instrument. Depending
on that answer, the second test uses a locative or instrumental form
of the disputed river name. A positive answer simultaneously tells us
that the later lexical exception is allowed and which role wins that
contest. A negative answer takes us to a different set of tests.
The proof checks every setting against the [actual linked inputs](../Panini/Whole/DeclSurvey.lean).
Repeated spellings in the tests can have different event facts.

With **equal weight on the 54 behaviors**, the same strategy
[minimizes the average](../Panini/Whole/DeclMean.lean). Ten behaviors
take five answers and 44 take six, a total of 314. No binary decision
tree can use fewer in total, even if it can ask other questions or run
longer than six steps on some inputs.

With **equal weight on the 96 settings**, the 54 behaviors are no
longer equally likely. Twenty-four occur once, 24 occur twice and
six occur four times. The six-step tree uses 560 answers. A
[different tree](../Panini/Whole/DeclUniform.lean) uses **544**,
an average of 5⅔ per setting. It identifies the ranking behavior
first. Then it tests the later river exception. Only a positive reply
makes the sighting worth testing. This tree can take seven questions.

To see why 544 is optimal, assign each setting a starting charge of
eight, seven or six according to whether its behavior occurs once,
twice or four times. The charges sum to 672. At depth *d*, a leaf
can hold only settings of one behavior. For *d* from zero through
seven, the total savings at that leaf cannot exceed 2^(7−d).
Deeper leaves save nothing. Each branch splits this allowance in
half, so the total saving is at most 128. That leaves at least
672 − 128 = 544 answers. The proof allows any binary decision tree.
The [independent count](../tools/test_interview.py) also compares
the actual transcripts with a minimum-cost binary prefix code.
Run `lake env lean --run tools/Interview.lean -- --uniform LUDI 01`
to use the second strategy.

Try `lake env lean --run tools/Interview.lean -- LUDI 01`.
The order is highest first. The two bits refer to the sighting and
the later clauses respectively. The answers are `110010`, leaving
LUDI and LDUI with the same lexical choices. The [decoder](../Panini/Whole/DeclInterview.lean)
receives only the answers. Either remaining setting gives the same
count and the same report at every index on every future input in this
model. Nothing in this experiment establishes which settings historical
grammarians intended.

## How many times must the reader reconsider a role?

A location can depend on which other participants won the object
role. Draw an edge from a possible bearer to the location that it can
support. Ignore edges starting at an independent principal. Such a
person provides support regardless of the winning object labels.

When the remaining graph has no directed cycle, all 24 rankings have
a unique simultaneous solution for each fixed actor. With *N* entries
on the participant list, including the actor, we get three guarantees.

* After *N* rounds of [tightening the bounds](../Panini/Whole/DeclDependency.lean),
  only one possible object set remains. This part of the solver needs
  no branching.
* Starting with any labels, [*N* complete passes](../Panini/Whole/DeclRevisit.lean)
  suffice. Each pass must visit everyone. Order and repetitions are free.
* Even if we have no planned passes, [fewer than 2^N actual changes](../Panini/Whole/DeclFiniteChanges.lean)
  can occur. Among the people whose labels change, someone has no
  changing predecessor and can change only once. Splitting there
  leaves two shorter sequences on fewer people. This bound excludes
  visits that leave the label unchanged.

[The linked reader](../Panini/Whole/DeclStablePath.lean) agrees with
the terminal labels of **every** such sequence when all the events
after the sighting are acyclic. The proof includes existence of a
terminating schedule for each event.

There is no fixed number of passes that works on all acyclic inputs.
Put location first and consider one actor and five controlled people
who are all potential objects. Each can support the next person as a
location. Start with no labels and visit from right to left. Read O
as object and L as location.

| Pass | Roles of the five people |
| ---: | --- |
| 1 | O O O O O |
| 2 | O L L L L |
| 3 | O L O O O |
| 4 | O L O L L |
| 5 | O L O L O |

For *n* controlled people, [exactly *n* passes](../Panini/Whole/DeclWave.lean)
are needed in this example, for every positive *n*. Run
`lake env lean --run tools/Passes.lean` to see the five-person case.
The [implementation](../Panini/Whole/DeclSaved.lean) stores each label
at the time of the visit and agrees with the reference calculation
for any visit sequence. These results concern the modeled role changes
within one event. They leave termination for arbitrary grammatical
rules open.

## Can a pitch tell us who was seen?

Return to the two people called *avatāra*. The unaccented text allows
either person 7 or person 8 to be seen and then to act. In this example
a later verb has agent 7. The context supplies emphatic *eva* separated
from the current verb by one intervening word. The omitted particle and
the incoming pitches are also supplied. With one initial high followed
by two lows in the input, the [reader](../Panini/Whole/DeclPitchActor.lean)
returns these possibilities.

| Understood particle | All three pitches heard low | Initial high preserved |
| --- | --- | --- |
| *ca* | 8 | 7 or 8 |
| *aha* | 7 | 7 or 8 |
| *vā* | 7 or 8 | 7 or 8 |

In the adopted readings of 8.1.62–63, retention is obligatory with
restrictive *eva* and understood *ca* for the same agent, or *aha*
for different agents. The other branch permits lowering. Move *eva*
next to the verb and 8.1.58 requires retention in both cases. A fully
low output then rejects both readings. If the input was already low,
retention and lowering sound alike. These are constructed contrasts
under stated discourse assumptions.

[DeclPitch](../Panini/Whole/DeclPitch.lean) takes the actual finite
word at the right edge of the unspaced text, checks its number against
the actor, and supplies the recovered nominal words and adverb to the
sentence accent rules. It uses the current actor for the first agent
of the ellipsis test. Other discourse context, the comparison agent
and three incoming vowel pitches are inputs. Only the finite verbs
after the sighting receive pitch contours, before phonetic sandhi.
The written vowels and consonants are unchanged.

The [combined report](../Panini/Whole/DeclPitchReport.lean) has a
grammar index and a separate index of retention and lowering histories.
For a given grammatical report with *k* optional decisions, there are
exactly **2^k histories**. The [listener](../Panini/Whole/DeclHeard.lean)
tests for at least one history matching each observed contour and keeps
each grammatical report once. Lean checks that testing pitch before
joining the clauses gives the same ordered reports as filtering afterward.

In [the linked example](../Panini/Whole/DeclHeardRelay.lean), keep the
same *ca* context and comparison agent 7 for every event. On the lines
where either namesake can act, low selects person 8. If *m* of those
lines retain their initial high and the other such lines are low, the
count is exactly **2^m grammatical reports**. Intervening verbs retain
the high. Run `lake env lean --run tools/Pitch.lean` to compare the
eight and one readings of a seven-clause example.

### What if neither actor is known?

Suppose people 7 and 8 have the same name. Either can see person 9.
In each new clause, the name of the person seen comes first. This
keeps the link to 9 intact whichever namesake does the seeing. The
[pairwise reader](../Panini/Whole/DeclAdjacent.lean) fills both actor
slots from the two candidate readings. Each pair has its own local
accent context. The example supplies the incoming pitch, the
understood particle and a separated, emphatic *eva* for each pair.
It assumes no single accent frame for the entire sequence.

For a high-initial verb, a low output with understood *ca* requires
a change of actor in this example. Low with *aha* requires the same
actor. Preserving the high with *ca* leaves the choice open. So a
change followed by a match allows **7, 8, 8** and **8, 7, 7**.
Identifying 7 as the earlier traveller excludes 7 from the first
actor position and leaves **8, 7, 7**.

Lean checks the [transitions](../Panini/Whole/DeclTwinChain.lean)
on the actual unspaced strings and proves the following
[counts](../Panini/Whole/DeclTwinCount.lean) for any finite sequence
of those three comparisons. Write *m* for the number left open.

| Known evidence | Number of grammatical readings |
| --- | ---: |
| Neither endpoint identified | 2^(m+1) |
| Only the last actor identified | 2^m |
| Both identified, at least one comparison open | 2^(m−1) |
| Both identified, no open comparisons | 1 if the endpoints agree with the changes, 0 otherwise |

When every comparison is decisive, the two endpoints must be the
same for an even number of changes and different for an odd number.
The counts distinguish grammatical readings. Multiple histories of
pitch that give the same evidence count once. Run
`lake env lean --run tools/Adjacent.lean` for the three-clause example.

## Open obligations

* Give independent conditions on lexical entries, meaning, inherited
  scope and evidence. Make the boundary between input and inference visible.
* Connect additional rule families and prove that every rule interaction
  is covered, including exceptions, optional rules, blocking and visibility.
* Prove termination for interacting and repeating rules. A bound for a
  fixed chain gives no such guarantee for the unrestricted grammar.
* Check the resulting language against competing scholarly readings and
  independently annotated positive and negative examples. Record where
  those readings disagree.

Run `./verify.sh` from the repository root to check the library and its
dependency audit. For just the noun proofs use `lake build Panini.Whole.Nominal`.
