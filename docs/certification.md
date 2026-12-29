# What does a checked sūtra mean?

A sūtra can have dozens of useful proofs and still lack an account of
what it does in every case. Our unit of local certification is **one
number in the working edition, under one documented reading**. We count
each number once.

| Level | What you can conclude |
|---|---|
| First pass only | Lean proves at least one limited claim. No additional study is linked yet. |
| Additional checks | Another proof treats the same rule, sometimes in a larger derivation. Its own statement sets the limits. |
| Certified local reading | The program gives exactly the answers in the stated interpretation over the entire specified input domain, and that interpretation has passed a separate AI review against the text. |

The first two levels can include examples, small inventories, or general
lemmas about just one aspect of a rule. Both appear as **partial** in
the index until a certificate passes. A **hold** records a specific
reason for withholding certification. **Pending** means that review has
yet to be recorded. The [register](../reports/certificates.md) includes
the decisions and their reasons so that a reader can dispute any one of them.

See [five corrections after review](review-examples.md) for examples where a
proof passed but the interpretation needed work.

## One example

Consider [1.1.11](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm).
A proof about the word *phale* alone can establish a useful example.
The [local rule](../Panini/Certified/Opening.lean) asks a broader
question. Given an analyzed form, does this rule mark the last vowel
as *pragṛhya*, protecting it from ordinary vowel combination?

The proposed reading requires a nominal or verbal dual ending whose
final sound is ī, ū or e. The proof covers arbitrary preceding segments
and checks both directions. A matching ending must be marked. A form
that just happens to end in e without such an ending cannot get this
mark **from 1.1.11**. Another rule might still authorize it. The
[underlying model](../Panini/Pragrhya.lean) takes the identity of the
ending as an input. A complete account of the grammar must also explain
where that analysis came from, how all applicable rules interact and
how the resulting form is pronounced.

The same commentary page illustrates a difficulty with *maṇīva*.
The Kāśikā calls for an exception. The Tattvabodhinī reports a view
that rejects this addition and understands *va* in the sense of *iva*.
A theorem stated without identifying the reading can hide this difference.
The register records the verdict for the version that was actually checked.

## How a rule enters the count

1. Identify the sūtra in our [numbered edition](../tools/sutras.tsv).
   State the interpretation, its textual source, and the required inputs.
   Match the text when a commentary uses different numbering.
2. Implement the rule and give a separate logical condition for the
   answers it licenses. For a choice, ask about each proposed output
   so that missing and extra alternatives can both be detected.
3. Prove [RuleExact](../Panini/RuleExact.lean) in Lean. For **every**
   query, the program accepts it if and only if the stated condition
   holds. Supply an accepted query and a rejected query to exclude
   constant answers. The two examples alone cannot discharge the
   universal proof.
4. Have a different AI agent examine the model, its inputs and the
   stated reading. Check inherited qualifications, register, exceptions,
   optionality and the actual effect. Withhold approval for an incomplete
   inventory, a hidden premise that assumes the answer, a circular
   specification, a missing effect or another unresolved doubt.
5. Run [the audit](../verify.sh). It checks that Lean imported and
   checked the closed theorem for this exact number, traces its axioms,
   and links its actual name to the indexed claim and the review.
   The [review files](../tools/reviews) record the reason for each
   decision and a fingerprint of the module and its local Lean imports.
   Changing those files requires a fresh review. The fingerprint detects
   a stale review. It cannot authenticate the reviewer.

### Who reviewed the specification?

The [review roster](../tools/reviewers.csv) assigns a stable local
identifier to each AI agent in this run. It lists the authors and
reviewers of the certificate modules, including the latest revision
when one was needed. The audit checks that an author did not approve
their own work. A reviewer may recheck a correction made by an author.
These are separate AI sessions within one project. They can share
model limitations. The roster is a project record, not proof of
identity, peer review by Sanskrit scholars or a list of human authors.

## How the count is checked

The [generated Lean index](../reports/CertifiedIndex.lean) passes each
approved theorem to a [constructor](../Panini/CertificateIndex.lean) that
requires its sūtra number to match the citation. Each entry carries the
actual program, specification and proof. Lean checks the number is valid
in this edition and verifies its ordinal. It then joins groups of entries
only when their intervals are disjoint, proving that the final list has
the reported length and contains no repeated numbers.

Lean checks milestones using exact counts. Rounding the displayed
percentage never moves a rule into a milestone.

| Share of the edition | First qualifying count | Lean theorem |
|---|---:|---|
| One fifth | 797 | `atLeastOneFifth` |
| One half | 1,992 | `atLeastHalf` |
| Three quarters | 2,988 | `atLeastThreeQuarters` |
| Nine tenths | 3,585 | `atLeastNineTenths` |
| 99% | 3,944 | `atLeast99Percent` |
| Every number | 3,983 | `everyLocalReading` |

For example, 1,991 entries would cover only 3,982 numbers if counted
twice. At 1,992, twice the count reaches 3,984 and passes the test
against the edition's 3,983 entries. The generator submits each theorem
once its threshold is reached. Only reviewed entries go into the list.
At 3,943 the displayed percentage rounds to 99% at whole-number
precision, but the exact fraction is still below 99%. The theorem
requires at least 3,944 entries. Deciding which interpretations pass
review remains outside the theorem.

For each fully covered section (*pāda*) the generator also asks Lean
to find an entry for **every valid number** in it. For example,
`pada_1_1` applies to any number from 1.1.1 through 1.1.75. Lean checks
the sequence of references and proves that each corresponding entry
belongs to the same list used for the overall count. A missing number
removes that section from the [report](../reports/README.md).
When all four sections qualify, a further theorem covers an arbitrary
valid citation in the chapter. For Chapter 1 this theorem is
`chapter_1`. The proof verifies the presence of individual readings
without assuming that one program composes them all.

### Checking how many remain

The [coverage proof](../Panini/LocalCoverage.lean) filters the edition
to find numbers with no approved entry. Its `partition` theorem proves
that appending these numbers to the approved references gives a
reordering of the entire catalog. Each number occurs exactly once.
The generated `remainingTotal` theorem checks the length of this list.
A second theorem, `every_number_iff`, proves that a block has an entry
for every valid sūtra exactly when its length is 3,983. The generator
only emits `everyLocalReading` at that count.

At full coverage, `lookupExact` proves that asking for a valid
number returns a matching entry carrying the proof for that number.
`invalidNotFound` rules out invalid citations. The separate
[text lookup](../Panini/TextLookup.lean) proves what happens when the
caller supplies Sanskrit wording in place of a number. See the
[research comparison](research-contribution.md) for the 3,914 limit
on single answers and how the edition's context restores full retrieval.

The [interpretation guide](interpretations.md) compares a certified
reading of 3.3.120 with a program that admits a further example.
Both programs are available for inspection. The comparison does
not add a second entry to the count.

### A separate check of several rules together

The [two plural forms](../reports/plurals.md) illustrate a different
question. Starting with a case and count for an ordinary stem such as
*mantra*, which spelling can this sequence of rules produce? The
[combined proof](../Panini/PluralTrace.lean) checks the result in both
directions, including the two possible cases for *mantrebhyaḥ*. The
choice to prefer the narrower rule before applying the later-rule
test is explicit. An additional proof of an interaction does not
increase the count of certified rule numbers.

## What remains open

A formal proof is relative to its types and specification. A second AI
review can miss errors that the author also missed. A Sanskrit scholar
should scrutinize the choice of reading, its input domain and its
exceptions. No human endorsement is implied. Competing traditions may
require separate models.

Local certification by itself leaves open the derivation of input
features, the resolution of competing prescriptions across the book,
and end-to-end coverage of Sanskrit forms. The fraction of numbered
rules with a local certificate does not measure the fraction of work
remaining on those questions.
