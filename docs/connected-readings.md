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
