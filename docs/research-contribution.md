# Which claims could support a paper?

The most defensible contribution is a **collection of executable
interpretations with machine-checked local proofs across a fixed
edition of the Aṣṭādhyāyī**. Each of 3,983 numbered entries has a
question a program can answer, a statement of which answers are
permitted and a Lean proof that the two agree on every input in
that model. A reader can inspect the assumptions and the source
cited for the interpretation.

The contribution is strongest as a resource for testing readings.
Many individual proofs are routine once the interpretation is written
down. The difficult step is choosing what to express and exposing
exactly what a proof leaves to other rules or external evidence.

## What prior work already does

| Prior work | What it establishes or implements | How to compare it with this project |
|---|---|---|
| [Petersen and Soubusta, Structure and Implementation of a Digital Edition of the Aṣṭādhyāyī](https://user.phil-fak.uni-duesseldorf.de/~petersen/paper/2013Sanskrit.pdf) | Models links between sūtras, including inherited material. | We use a particular edition's recorded links to test identification. |
| [Māheśvara, project summary](https://github.com/akulasairohit/mahesvara/blob/854e91dd0f3de9b13b9886802ca44ad27b7e4d37/PROJECT_SUMMARY.md) and [Lean rule graph](https://github.com/akulasairohit/mahesvara/blob/854e91dd0f3de9b13b9886802ca44ad27b7e4d37/lean/PaniniProofs/RuleGraph.lean#L33-L50) | Indexes 3,983 sūtras. Its unique-winner theorem assumes a blocking relation for every pair of distinct rules that can fire together. | The catalog size and use of Lean both have precedents. Our index requires a separate local equivalence theorem for each citation. |
| [Chandru, Lean study of the Śivasūtras](https://github.com/arun-chandru/lean_panini_sivasutras/tree/f968c7d0416f376dddba84da187cd14d88b12e8d) and [Lean Scripture, vowel sandhi](https://github.com/docxology/Lean_Scripture/blob/eb754587312f02059b3232617017e0b316309c78/lean/Scripture/Vedic/Panini.lean) | Existing Lean treatments cover sound classes and a fragment of Sanskrit vowel combination. | We do not claim priority for using Lean on Sanskrit or for the repeated sound *h*. |
| [Sohoni and Kulkarni, A Functional Core for the Computational Aṣṭādhyāyī](https://gallium.inria.fr/~huet/PUBLIC/WSC2018.pdf#page=19) | A working fragment with rule selection, visibility, priority and verb derivation. | Programming sūtras and resolving conflicts have precedents. Our index attaches a local correctness proof to each chosen interpretation. |
| [Aggarwal and Kulkarni, Treatment of optional forms in Mathematical modelling of Pāṇini](https://aclanthology.org/2020.icon-main.3/) | Multivalued functions represent optional outputs. | Optionality has been modeled mathematically. Our proof asks about each proposed result so that missing and extra alternatives both matter. |
| [Prasad, A fast prakriyā generator](https://aclanthology.org/2024.iscls-1.7/) and [Vidyut](https://github.com/ambuda-org/vidyut/blob/main/vidyut-prakriya/README.md) | An extensive implementation generating words and derivations, with integration tests. | A rule implemented inside a generator and a local certificate measure different things. Their totals cannot rank the coverage of a working grammar. |
| [Ayachit and Satuluri, Computational Modelling of the Apatyādhikāra](https://aclanthology.org/2026.iscls-1.16.pdf#page=1) | A model for 4.1.92–178, including priority and derivation traces evaluated on examples with expert input. | This gives a concrete overlapping section for future comparison. Expert checking of our interpretations remains outstanding. |
| [Huet, soundness and completeness of segmentation](https://gallium.inria.fr/~huet/ZEN/Trento.pdf#page=67) | A theorem about segmentation under stated conditions on a lexical system. | Correctness theorems about Sanskrit processing have precedents. The unit in our index is a local sūtra reading. |

A search of the ACL Anthology, conference proceedings, public code
and web-indexed work on formal grammars and proof assistants found no
direct counterpart combining this edition-wide citation index and
per-reading bidirectional Lean proofs. This is a focused comparison.
Unindexed work, unpublished projects and other editions may change the
assessment. A claim of historical priority would require a wider review.

## Results readers can challenge

### When do two readings give different predictions?

The Kāśikā already discusses the use of a river crossing in
[3.3.120](https://avg-sanskrit.org/sutras/3-3-120.html). Our
[comparison](interpretations.md) proves the exact condition under
which two programs disagree about a suffix. The result distinguishes
a consequence of the models from the historical question of what
Pāṇini intended. A further attested exception would motivate another
model and a new comparison.

### How much context does a lookup need?

Ask for one citation at a time, once for every number in the
[edition](../tools/sutras.tsv). A deterministic lookup that sees only
the literal text and returns at most one citation has an exact best
score of **3,914 out of 3,983**. It must miss at least 69 entries.
The upper bound follows because each distinct wording can identify
only one number. Choosing the first occurrence of each wording reaches
the bound. This calculation includes spaces and written signs and
does not apply to searches that return a list of candidates.

For example, *bahulaṃ chandasi* occurs [eleven times](../reports/repeated.md).
At [7.3.97](../reports/explorer.html#7.3.97) the question concerns
inserting a long vowel before an ending. At
[7.4.78](../reports/explorer.html#7.4.78) it concerns the vowel
inside a repeated part of a verb. The two positions have different
sources of carried wording, 7.3.96 and 7.4.76.

Our [earlier result](../Panini/Identification.lean) shows that the
text of the nearest earlier rule marked as supplying carried wording,
or a record of its absence, distinguishes every citation when paired
with the current wording. The [new proof](../Panini/TextLookup.lean)
establishes the optimal score above and retrieves the very same entry
as lookup by number, including its executable test, specification and
proof. The [index](../reports/CertifiedIndex.lean) applies these results
to the complete collection in `bestTextOnly` and `lookupByWording`.

That extra text comes from editorial annotations. Finding the right
entry does not show that a single earlier rule supplies every
condition needed to interpret it. The bound itself is an elementary
counting argument. Its value is a reproducible result for this edition.

### Would other context work just as well?

Yes. Pairing the current text with the preceding or following text
also distinguishes all entries. Among the 116 occurrences whose
wordings repeat, even a uniform shuffle of the nearest-source texts
gives perfect identification in 76.42% of assignments. The
[exact control calculations](../reports/context-controls.md) show
why retrieval by itself is weak evidence about grammatical inheritance.
These are separate integer computations in Python.

## What would strengthen the claim?

The same author can make the same mistake in a program and its
specification. Separate AI reviewers can share that mistake.
The [review corrections](2026-12-29-local-coverage.md) demonstrate
why passing a proof checker cannot settle textual interpretation.

For an external test, select examples across all eight chapters,
including repeated wording, optionality, exceptions, evidence-dependent
uses and ordinary controls. Have specialists independently record the
required inputs, permitted outputs and exclusions before seeing the
programs. Publish the sampling method, disagreements and corrections.
Report missing evidence separately from wrong predictions. A focused
comparison with the published work on 4.1.92–178 could then test how
much of an independently documented derivation our local proofs
actually support.
