# What have we learned about Pāṇini’s grammar?

This review compares the [proofs as of 31 December 2026](https://github.com/joshi-rajat/panini-lean/tree/24675a26325c22bd5c81ff352b2f4b183e420733)
with earlier research. The [earlier snapshot](https://github.com/joshi-rajat/panini-lean/tree/e8b91a571e9f32e64bd0acbf75ff56056789f196)
already included the marker results, local index, three-form experiment and
text lookup. The newer proofs examine how rules interact.

## 1. What does it cost to remove a marker?

**Strongest candidate for a new mathematical result.** For the
[41 chosen sets](../Panini/Inventory.lean), the shortest sound list under
each marker allowance is known exactly.

| Markers available | Fewest sound positions | Smallest combined length within that allowance |
| ---: | ---: | ---: |
| 14 or more | 43 | 57 |
| 13 | 45 | 58 |
| 12 | 49 | 61 |
| 11 | 58 | 69 |
| 10 or fewer | Impossible | Impossible |

There are 42 distinct sound labels. Each set must be exactly the sounds in
one continuous stretch ending at a marked position. Sets can share an end.
Sounds can be reordered and repeated arbitrarily, and the start and end for
each set can change. The cost counts stored sound occurrences and marked
positions. The choice of stretch, the names of the sets and the instructions
for reading them carry no cost. Preserving the traditional abbreviations is
a different problem.

[Petersen (2004), Definition 2.5, pp. 475–476](https://user.phil.hhu.de/~petersen/paper/petersen_jolli_proof.pdf#page=6)
minimizes sound repetitions first and then markers. She shows with another
set system that this can give a longer overall list. Her
[dissertation, §3.2](https://docserv.uni-duesseldorf.de/servlets/DerivateServlet/Derivate-16535/petersen_dissertation.pdf#page=59)
distinguishes five objectives. [Petersen and Hamann](https://user.phil.hhu.de/~petersen/paper/Petersen_Hamann_SanskritSymp2010.pdf#page=4)
restate the priority given to minimizing repetitions.
[Chandru’s Lean specification](https://github.com/arun-chandru/lean_panini_sivasutras/blob/f968c7d0416f376dddba84da187cd14d88b12e8d/lean/Spec.lean#L118-L141)
already includes the 43-position bound and studies the boundaries in
the historical ordering.

The strongest addition is the proof of exactly **45, 49 and 58** positions
under tighter allowances. No amount of rearrangement or repetition can
beat these numbers. The [four lists](../reports/layouts.md) attain them
and the traditional bound. The [classification](../Panini/Design.lean)
rules out every cheaper pair of budgets. The [ten-marker obstruction](../Panini/Width.lean)
uses eleven sets, no one of which contains another. Two stretches sharing
an end would have to be nested. The argument is elementary. The complete
set of minima is the result worth emphasizing.

## 2. What can correct examples tell us about priority?

The most interesting result about grammar concerns words ending in *-as*
and changes to their final sound before the next word. For example, the
[Kāśikā on 8.3.36](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm)
gives both *vṛkṣaḥ śete* and *vṛkṣaś śete*. Hearing the first form alone
cannot settle whether the second is allowed.

In our two-stage model, rankings that give the same alternatives for
every input count as one behavior. Of **40 behaviors**, exactly **16**
can be singled out by showing permitted examples alone. For each of the
remaining 24, another behavior accepts everything it accepts and more.
Given all permitted alternatives at each test, **six** carefully chosen
contexts distinguish all 40. No fixed set of five does.
See [the count](../Panini/Whole/KharFive.lean) and
[the minimum and the competing behaviors](../Panini/Whole/KharSix.lean).

[Prince and Tesar](https://ruccs.rutgers.edu/images/personal-alan-prince/papers/ap-bt-LPhDist-3-2002.pdf#page=1)
describe the general problem for phonology. [Aggarwal and Kulkarni](https://aclanthology.org/2020.icon-main.3/)
model optionality in Pāṇini. The candidate contribution is the exact boundary
between what can and cannot be identified in this fragment. Some rankings
are hypothetical and some test contexts may lack attested words.

Our [three-form experiment](../reports/experiments.md) is a weaker illustration.
Six of 24 settings produce *bhavanti*, *ajābhiḥ* and *bhavya* together.
The settings vary more than priority. Matching those forms cannot settle
the historical interpretation of [rule conflict](https://edizionicafoscari.unive.it/media/pdf/article/bhasha/2023/1/art-10.30687-bhasha-2785-5953-2023-01-002_IGAwo6K.pdf).

## 3. What does the collection of 3,983 proofs add?

**Strongest contribution as a reusable resource.** The
[index](../reports/CertifiedIndex.lean) gives each numbered entry in the
chosen edition an executable test and a [local proof](../Panini/RuleExact.lean).
For every input admitted by that reading, the test succeeds exactly when the
specification permits it. Each test must accept one example and reject another.
The specification can share assumptions or definitions with its test.

[Māheśvara](https://github.com/akulasairohit/mahesvara/blob/854e91dd0f3de9b13b9886802ca44ad27b7e4d37/lean/PaniniProofs/RuleGraph.lean#L33-L50)
already combines a large index with Lean proofs about rule interaction.
[Prasad (2024)](https://aclanthology.org/2024.iscls-1.7/) reports over
2,000 implemented rules in a working generator. [Ayachit and Satuluri](https://aclanthology.org/2026.iscls-1.16/)
evaluate derivations in a narrower section with expert input. I did not find
another public collection combining coverage of this entire edition with
a separate bidirectional Lean proof at every address. A Sanskrit specialist
could still reject an interpretation whose code implements it perfectly.

The [dependency report](../reports/whole-support.md) connects 901 selected
theorems to 2,686 distinct local proofs. It measures reuse. There is no
percentage here for correctness of all eight chapters working together.

## 4. Other results worth investigating

* **Two tests for 26 compound-ending prescriptions.** For a given analyzed
  compound, try mandatory rules first, then optional rules first. Check
  whether the bare compound becomes available only in the second run.
  [The proof](../Panini/Whole/EndingOverlap.lean) shows this detects exactly
  when any change of ranking, including ties, can affect the set of outputs.
  The result relies on how [these 26 sources](../Panini/Whole/EndingSources.lean)
  agree and how prohibitions apply. It does not establish which ranking is
  historically correct.
* **Which vowel pair goes first?** With only 6.1.77 and 6.1.101 and a fixed
  winner at each pair, [all 637 eligible triples](../tools/CheckIkOverlap.lean)
  have two possible orders of starting. They agree on 119 exactly when the
  last two vowels belong to the same family, and differ on 518. For example,
  *i + i + a* yields *ya* or *iya*. These are constructed inputs.
  [Lean Scripture](https://github.com/docxology/Lean_Scripture/blob/5a084be32dc8e490a4e269e02b4db33aa7097c04/lean/Scripture/Vedic/Panini.lean#L126-L218)
  already studies termination of an ordered vowel procedure. Here the
  interesting question is agreement across orders. The [history bound](../Panini/Whole/IkChainCount.lean)
  is also tight. Six *i* vowels allow 120 histories and yield a single *ī*.
* **A shorter lookup table loses information needed for pronunciation.**
  The [traditional commentary on 1.1.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.9.htm)
  already connects vocalic *ṛ* and *ḷ*. If a stored representative can stand
  for both, the [minimum drops to 56](../Panini/Whole/RecitalShort.lean)
  because all 41 sets contain both or neither. This changes the decoding
  rule and charges nothing for it. Replacing actual input *ḷ* with *ṛ*
  changes [10 of 91 modeled vowel pairs](../Panini/Whole/TimedIkCompare.lean).
  For instance, *ḷ + a* gives *la* while *ṛ + a* gives *ra*.
* **Perfect retrieval can be misleading.** [Petersen and Soubusta](https://user.phil-fak.uni-duesseldorf.de/~petersen/paper/2013Sanskrit.pdf)
  describe inherited wording in a digital edition. Our edition has
  [3,914 distinct wordings for 3,983 entries](../Panini/TextLookup.lean).
  Adding the nearest recorded source text identifies every citation. So
  does adding the following text. Even after shuffling source labels among
  the 116 repeated occurrences, **76.42% of assignments still identify every
  entry**. The [exact shuffle calculation](../reports/context-controls.md)
  uses Python. This is a control for the lookup experiment, with no bearing
  on whether inherited conditions are necessary to understand a rule.

## Scope of the search

I compared the main claims with papers, dissertations, traditional commentary,
ACL Anthology proceedings, arXiv results and public GitHub sources. Search
terms included spelling variants of Pāṇini, Śivasūtras and Aṣṭādhyāyī,
marker counts and duplication, rule conflict, learnability from positive
evidence, optionality, vowel overlaps, inherited text and proof assistants.
The sound-list comparison has the clearest match between an earlier question
and our extension. The smaller results use assumptions chosen in this project
and have weaker claims to broad significance. This is a review of selected
results. It cannot exclude unpublished, unindexed or differently formulated
prior work, and it is not an audit of every theorem.
