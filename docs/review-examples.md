# What changed after review?

These examples show why a successful Lean build and an accepted
interpretation are separate decisions. Each initial version had a
proof. The reviewer could still point to a grammatical distinction
that was missing from the specification. The linked files contain
the revised implementations and proofs. See the
[register](../reports/certificates.md) for the current decisions.

## What a first pass can establish

In the [initial treatment of 8.1.1](../Panini/Batch/B181.lean),
`wholeExpression` proves a property of every result of doubling in that
model. The two copies each preserve the original order of syllables.
The statement alone does not say which expressions should be doubled.
A first pass can be a general proof with a limited conclusion.

## When one spelling has two analyses

The [commentaries on 1.1.11](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm)
disagree about *maṇīva*. The Kāśikā discusses exceptions to the
protection of dual vowels. The Tattvabodhinī reports an analysis that
uses *va* in the sense of *iva*, dispensing with that extra prohibition.
The revised [proof](../Panini/Certified/Opening.lean) names the second
interpretation. Search for `disputed_pairs` to see what changes at four
example boundaries. One interpretation receives one count. The
disagreement remains visible.

## When two stems look the same

In [1.2.64](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.64.htm),
an earlier comparison used the bare stem *mātṛ*. That merged the
readings “mother” and “measurer” even when the intended dual forms
*mātarau* and *mātārau* differ. [The correction](../Panini/Certified/Retention.lean)
compares the prospective forms in the same grammatical slot while
retaining the original stems. The input still has to provide those forms.

## When a letter is only part of a vowel

The old character test treated *nau* like *guru*, since both spellings
end in the letter u. In [1.4.6](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.6.htm)
and [1.4.7](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.7.htm),
*au* and *ai* must stay intact. The [revised classifier](../Panini/Certified/Bases.lean)
retains short u in *guru* while excluding *nau* and *rai*. Search for
`diphthongs`. The earlier [study](../Panini/Batch/B013.lean) remains a
record of the limited character test.

## When a shared meaning is insufficient

The [reading of 1.4.31](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.31.htm)
uses the first place of manifestation with the root *bhū*. A test
for manifestation alone could include a different verb. The
[revision](../Panini/Certified/Relations.lean) checks root identity
as well as the sense and the order of observations.

## When a proper name resembles an invocation

In [2.3.16](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.16.htm),
the offering cry *svāhā* can govern a dative. The spelling also occurs
as a name. Search the [revised classifier](../Panini/Certified/CaseAssignment.lean)
for `svaha_contrast`. A ritual utterance and an ordinary nominal now
lead to different decisions. An upstream analysis supplies the word
category and sense.
