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
